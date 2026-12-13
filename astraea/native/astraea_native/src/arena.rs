use rustler::types::map::MapIterator;
use rustler::types::tuple::{get_tuple, make_tuple};
use rustler::{Atom, Binary, Encoder, Env, NifResult, OwnedBinary, ResourceArc, Term};
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::Mutex;

mod atoms {
    rustler::atoms! {
        ok,
        sync,
        error,
        fail,
        fallback,
        o,
        i,
        base,
        arrow,
        pos,
        neg,
        gt,
        lt,
        eq,
        inc,
        err_lock_poisoned,
        err_invalid_arena,
        err_invalid_type,
        err_type_mismatch,
        err_invalid_node,
    }
}

// Fast non-cryptographic FxHasher (zero external crate dependencies).
#[derive(Default)]
pub struct FxHasher {
    hash: u64,
}

const FX_K: u64 = 0x517cc1b727220a95;

impl FxHasher {
    #[inline]
    fn add_to_hash(&mut self, i: u64) {
        self.hash = (self.hash.rotate_left(5) ^ i).wrapping_mul(FX_K);
    }
}

impl Hasher for FxHasher {
    #[inline]
    fn write(&mut self, mut bytes: &[u8]) {
        while bytes.len() >= 8 {
            let v = u64::from_ne_bytes(bytes[..8].try_into().unwrap());
            self.add_to_hash(v);
            bytes = &bytes[8..];
        }
        if bytes.len() >= 4 {
            let v = u32::from_ne_bytes(bytes[..4].try_into().unwrap()) as u64;
            self.add_to_hash(v);
            bytes = &bytes[4..];
        }
        if bytes.len() >= 2 {
            let v = u16::from_ne_bytes(bytes[..2].try_into().unwrap()) as u64;
            self.add_to_hash(v);
            bytes = &bytes[2..];
        }
        if let Some(&b) = bytes.first() {
            self.add_to_hash(b as u64);
        }
    }

    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.add_to_hash(i as u64);
    }

    #[inline]
    fn write_u16(&mut self, i: u16) {
        self.add_to_hash(i as u64);
    }

    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.add_to_hash(i as u64);
    }

    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.add_to_hash(i);
    }

    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.add_to_hash(i as u64);
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.hash
    }
}

pub(crate) type FxHashMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;
pub(crate) type FxHashSet<K> = HashSet<K, BuildHasherDefault<FxHasher>>;

const NODE_BYTES: usize = 12;

pub(crate) const TY_O: u16 = 0;
pub(crate) const TY_I: u16 = 1;

pub(crate) const TAG_CONST: u8 = 1;
pub(crate) const TAG_BVAR: u8 = 2;
pub(crate) const TAG_FVAR: u8 = 3;
pub(crate) const TAG_APP: u8 = 4;
pub(crate) const TAG_LAM: u8 = 5;
pub(crate) const TAG_EQ: u8 = 6;
pub(crate) const TAG_NOT: u8 = 7;
pub(crate) const TAG_OR: u8 = 8;
pub(crate) const TAG_FORALL: u8 = 9;
pub(crate) const TAG_SKOLEM: u8 = 10;
pub(crate) const TAG_COMB: u8 = 11;

pub(crate) const FLAG_HAS_BVAR: u8 = 0x01;
pub(crate) const FLAG_HAS_FVAR: u8 = 0x02;
#[allow(dead_code)]
const FLAG_HAS_SKOLEM: u8 = 0x04;
const FLAG_LOW_MASK: u8 = 0x07;
const LOOSE_DEPTH_MASK: u8 = 0xF8;
const LOOSE_DEPTH_CAP: u8 = 31;
const LOOSE_DEPTH_CAP_SHIFTED: u8 = 248;

const MATCH_EQ_FLIP_DEPTH: u8 = 8;

const UNCOMPUTED_NORM: u32 = u32::MAX;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct ArenaNode {
    pub tag: u8,
    pub flags: u8,
    pub type_id: u16,
    pub left: u32,
    pub right: u32,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TypeDef {
    O,
    I,
    Base(String),
    Arrow(u16, u16),
}

#[derive(Clone, Debug)]
pub struct KboMeta {
    pub weight: u64,
    pub vars: Vec<(u32, u64)>, // sorted ascending by var_id
}

#[derive(Copy, Clone, PartialEq, Eq)]
enum KboOrd {
    Gt,
    Lt,
    Eq,
    Inc,
}

#[inline(always)]
fn merge_flags(f1: u8, f2: u8) -> u8 {
    let l1 = f1 & LOOSE_DEPTH_MASK;
    let l2 = f2 & LOOSE_DEPTH_MASK;
    let loose = if l1 >= l2 { l1 } else { l2 };
    ((f1 & FLAG_LOW_MASK) | (f2 & FLAG_LOW_MASK)) | loose
}

#[inline(always)]
fn bind_flags(b_flags: u8) -> u8 {
    let b_loose = b_flags & LOOSE_DEPTH_MASK;
    if b_loose == 0 || b_loose == LOOSE_DEPTH_CAP_SHIFTED {
        b_flags
    } else {
        b_flags - 8
    }
}

fn merge_vars_sorted(vl: &[(u32, u64)], vr: &[(u32, u64)]) -> Vec<(u32, u64)> {
    if vl.is_empty() {
        return vr.to_vec();
    }
    if vr.is_empty() {
        return vl.to_vec();
    }
    let mut out = Vec::with_capacity(vl.len() + vr.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < vl.len() && j < vr.len() {
        let (kl, cl) = vl[i];
        let (kr, cr) = vr[j];
        if kl < kr {
            out.push((kl, cl));
            i += 1;
        } else if kr < kl {
            out.push((kr, cr));
            j += 1;
        } else {
            out.push((kl, cl.saturating_add(cr)));
            i += 1;
            j += 1;
        }
    }
    out.extend_from_slice(&vl[i..]);
    out.extend_from_slice(&vr[j..]);
    out
}

fn vars_dominate_sorted(big: &[(u32, u64)], small: &[(u32, u64)]) -> bool {
    if small.is_empty() {
        return true;
    }
    if big.len() < small.len() {
        return false;
    }
    let (mut i, mut j) = (0usize, 0usize);
    while j < small.len() {
        let (ks, cs) = small[j];
        while i < big.len() && big[i].0 < ks {
            i += 1;
        }
        if i >= big.len() || big[i].0 != ks || big[i].1 < cs {
            return false;
        }
        i += 1;
        j += 1;
    }
    true
}

fn vars_contains(vars: &[(u32, u64)], var_id: u32) -> bool {
    vars.binary_search_by_key(&var_id, |&(k, _)| k).is_ok()
}

pub struct NativeArena {
    pub nodes: Vec<ArenaNode>,
    pub node_index: FxHashMap<ArenaNode, u32>,
    pub types: Vec<TypeDef>,
    pub type_index: FxHashMap<TypeDef, u16>,
    pub symbols: Vec<String>, // index 0 = "" unused, real symbols start at 1
    pub symbol_index: FxHashMap<String, u32>,
    pub norm_memo: Vec<u32>,
    pub kbo_meta: Vec<Option<KboMeta>>,
    pub conj_syms: FxHashSet<u32>,
    pub non_conj_weight: u32,
    pub conj_weight_memo: Vec<u32>,
    pub true_sym_id: Option<u32>,
    pub false_sym_id: Option<u32>,
}

pub struct NativeArenaResource {
    pub inner: Mutex<NativeArena>,
}

#[rustler::resource_impl]
impl rustler::Resource for NativeArenaResource {}

impl NativeArena {
    pub fn from_parts(
        nodes_bin: &[u8],
        types: Vec<TypeDef>,
        symbols: Vec<String>,
    ) -> Result<Self, ()> {
        if nodes_bin.len() % NODE_BYTES != 0 {
            return Err(());
        }
        let n_nodes = nodes_bin.len() / NODE_BYTES;
        let mut nodes = Vec::with_capacity(n_nodes + 1024);
        let mut node_index: FxHashMap<ArenaNode, u32> =
            FxHashMap::with_capacity_and_hasher(n_nodes + 1024, Default::default());

        for (idx, chunk) in nodes_bin.chunks_exact(NODE_BYTES).enumerate() {
            let node = ArenaNode {
                tag: chunk[0],
                flags: chunk[1],
                type_id: u16::from_be_bytes([chunk[2], chunk[3]]),
                left: u32::from_be_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]),
                right: u32::from_be_bytes([chunk[8], chunk[9], chunk[10], chunk[11]]),
            };
            nodes.push(node);
            node_index.insert(node, idx as u32);
        }

        let mut type_index: FxHashMap<TypeDef, u16> =
            FxHashMap::with_capacity_and_hasher(types.len() + 32, Default::default());
        for (idx, td) in types.iter().enumerate() {
            type_index.insert(td.clone(), idx as u16);
        }

        let mut syms = Vec::with_capacity(symbols.len() + 65);
        syms.push(String::new()); // 0 placeholder
        let mut symbol_index: FxHashMap<String, u32> =
            FxHashMap::with_capacity_and_hasher(symbols.len() + 64, Default::default());
        let mut true_sym_id = None;
        let mut false_sym_id = None;
        for (idx, name) in symbols.into_iter().enumerate() {
            let id = (idx + 1) as u32;
            if name == "$true" {
                true_sym_id = Some(id);
            } else if name == "$false" {
                false_sym_id = Some(id);
            }
            symbol_index.insert(name.clone(), id);
            syms.push(name);
        }

        let norm_memo = vec![UNCOMPUTED_NORM; n_nodes];
        let kbo_meta = vec![None; n_nodes];
        let conj_weight_memo = vec![0u32; n_nodes];

        Ok(Self {
            nodes,
            node_index,
            types,
            type_index,
            symbols: syms,
            symbol_index,
            norm_memo,
            kbo_meta,
            conj_syms: FxHashSet::default(),
            non_conj_weight: 4,
            conj_weight_memo,
            true_sym_id,
            false_sym_id,
        })
    }

    #[inline(always)]
    pub fn get(&self, id: u32) -> ArenaNode {
        self.nodes[id as usize]
    }

    pub fn intern_type_def(&mut self, td: TypeDef) -> u16 {
        if let Some(&id) = self.type_index.get(&td) {
            return id;
        }
        let id = self.types.len() as u16;
        self.types.push(td.clone());
        self.type_index.insert(td, id);
        id
    }

    pub fn intern_symbol(&mut self, name: &str) -> u32 {
        if let Some(&id) = self.symbol_index.get(name) {
            return id;
        }
        let id = self.symbols.len() as u32;
        if name == "$true" {
            self.true_sym_id = Some(id);
        } else if name == "$false" {
            self.false_sym_id = Some(id);
        }
        let s = name.to_string();
        self.symbols.push(s.clone());
        self.symbol_index.insert(s, id);
        id
    }

    #[inline]
    pub fn intern_node(&mut self, node: ArenaNode) -> u32 {
        if let Some(&id) = self.node_index.get(&node) {
            return id;
        }
        let id = self.nodes.len() as u32;
        self.nodes.push(node);
        self.node_index.insert(node, id);
        self.norm_memo.push(UNCOMPUTED_NORM);
        self.kbo_meta.push(None);
        self.conj_weight_memo.push(0);
        id
    }

    pub fn mk_const(&mut self, name: &str, ty_id: u16) -> u32 {
        let sym_id = self.intern_symbol(name);
        self.intern_node(ArenaNode {
            tag: TAG_CONST,
            flags: 0,
            type_id: ty_id,
            left: sym_id,
            right: 0,
        })
    }

    pub fn mk_bvar(&mut self, idx: u32, ty_id: u16) -> u32 {
        let ld: u8 = if idx < 30 {
            (idx + 1) as u8
        } else {
            LOOSE_DEPTH_CAP
        };
        self.intern_node(ArenaNode {
            tag: TAG_BVAR,
            flags: FLAG_HAS_BVAR | (ld << 3),
            type_id: ty_id,
            left: idx,
            right: 0,
        })
    }

    pub fn mk_fvar(&mut self, var_id: u32, ty_id: u16) -> u32 {
        self.intern_node(ArenaNode {
            tag: TAG_FVAR,
            flags: FLAG_HAS_FVAR,
            type_id: ty_id,
            left: var_id,
            right: 0,
        })
    }

    pub fn mk_app(&mut self, fun_id: u32, arg_id: u32) -> Result<u32, ()> {
        let f = self.get(fun_id);
        let a = self.get(arg_id);
        match self.types.get(f.type_id as usize) {
            Some(&TypeDef::Arrow(dom, ret_ty)) if dom == a.type_id => Ok(self.intern_node(
                ArenaNode {
                    tag: TAG_APP,
                    flags: merge_flags(f.flags, a.flags),
                    type_id: ret_ty,
                    left: fun_id,
                    right: arg_id,
                },
            )),
            _ => Err(()),
        }
    }

    pub fn mk_lam(&mut self, dom_id: u16, body_id: u32) -> u32 {
        let b = self.get(body_id);
        let arrow_id = self.intern_type_def(TypeDef::Arrow(dom_id, b.type_id));
        self.intern_node(ArenaNode {
            tag: TAG_LAM,
            flags: bind_flags(b.flags),
            type_id: arrow_id,
            left: dom_id as u32,
            right: body_id,
        })
    }

    pub fn mk_eq(&mut self, lhs_id: u32, rhs_id: u32) -> Result<u32, ()> {
        let l = self.get(lhs_id);
        let r = self.get(rhs_id);
        if l.type_id != r.type_id {
            return Err(());
        }
        Ok(self.intern_node(ArenaNode {
            tag: TAG_EQ,
            flags: merge_flags(l.flags, r.flags),
            type_id: TY_O,
            left: lhs_id,
            right: rhs_id,
        }))
    }

    pub fn mk_not(&mut self, arg_id: u32) -> Result<u32, ()> {
        let a = self.get(arg_id);
        if a.type_id != TY_O {
            return Err(());
        }
        Ok(self.intern_node(ArenaNode {
            tag: TAG_NOT,
            flags: a.flags,
            type_id: TY_O,
            left: arg_id,
            right: 0,
        }))
    }

    pub fn mk_or(&mut self, lhs_id: u32, rhs_id: u32) -> Result<u32, ()> {
        let l = self.get(lhs_id);
        let r = self.get(rhs_id);
        if l.type_id != TY_O || r.type_id != TY_O {
            return Err(());
        }
        Ok(self.intern_node(ArenaNode {
            tag: TAG_OR,
            flags: merge_flags(l.flags, r.flags),
            type_id: TY_O,
            left: lhs_id,
            right: rhs_id,
        }))
    }

    pub fn mk_forall(&mut self, dom_id: u16, body_id: u32) -> Result<u32, ()> {
        let b = self.get(body_id);
        if b.type_id != TY_O {
            return Err(());
        }
        Ok(self.intern_node(ArenaNode {
            tag: TAG_FORALL,
            flags: bind_flags(b.flags),
            type_id: TY_O,
            left: dom_id as u32,
            right: body_id,
        }))
    }

    pub fn mk_comb(&mut self, comb_id: u32, ty_id: u16) -> u32 {
        self.intern_node(ArenaNode {
            tag: TAG_COMB,
            flags: 0,
            type_id: ty_id,
            left: comb_id,
            right: 0,
        })
    }

    #[inline]
    fn rebuild2(&mut self, tag: u8, l: u32, r: u32) -> u32 {
        match tag {
            TAG_APP => self.mk_app(l, r).unwrap(),
            TAG_EQ => self.mk_eq(l, r).unwrap(),
            TAG_OR => self.mk_or(l, r).unwrap(),
            _ => unreachable!(),
        }
    }

    #[inline]
    fn rebuild1(&mut self, tag: u8, aux: u16, child: u32) -> u32 {
        match tag {
            TAG_NOT => self.mk_not(child).unwrap(),
            TAG_LAM => self.mk_lam(aux, child),
            TAG_FORALL => self.mk_forall(aux, child).unwrap(),
            _ => unreachable!(),
        }
    }

    // -----------------------------------------------------------------------
    // De Bruijn helpers (100% iterative heap stacks — stack-overflow proof)
    // -----------------------------------------------------------------------

    #[inline]
    pub fn has_loose_bvar(&self, term_id: u32, depth: u32) -> bool {
        let node = self.get(term_id);
        let ld = (node.flags >> 3) as u32;
        if ld == 0 {
            false
        } else if ld < LOOSE_DEPTH_CAP as u32 {
            ld > depth
        } else {
            self.do_has_loose_bvar(term_id, depth)
        }
    }

    fn do_has_loose_bvar(&self, root: u32, depth: u32) -> bool {
        let mut memo: FxHashMap<u32, i32> = FxHashMap::default();
        let mut stack: Vec<(u32, bool)> = vec![(root, false)];
        while let Some((id, post)) = stack.pop() {
            if memo.contains_key(&id) {
                continue;
            }
            let n = self.get(id);
            if (n.flags & FLAG_HAS_BVAR) == 0 {
                memo.insert(id, -1);
                continue;
            }
            if !post {
                match n.tag {
                    TAG_BVAR => {
                        memo.insert(id, n.left as i32);
                    }
                    TAG_NOT => {
                        stack.push((id, true));
                        stack.push((n.left, false));
                    }
                    TAG_LAM | TAG_FORALL => {
                        stack.push((id, true));
                        stack.push((n.right, false));
                    }
                    TAG_APP | TAG_EQ | TAG_OR => {
                        stack.push((id, true));
                        stack.push((n.right, false));
                        if n.left != n.right {
                            stack.push((n.left, false));
                        }
                    }
                    _ => {
                        memo.insert(id, -1);
                    }
                }
            } else {
                let m = match n.tag {
                    TAG_NOT => memo[&n.left],
                    TAG_LAM | TAG_FORALL => {
                        let rm = memo[&n.right];
                        if rm > 0 { rm - 1 } else { -1 }
                    }
                    TAG_APP | TAG_EQ | TAG_OR => memo[&n.left].max(memo[&n.right]),
                    _ => -1,
                };
                memo.insert(id, m);
            }
        }
        memo.get(&root).copied().unwrap_or(-1) >= depth as i32
    }

    pub fn occurs_bvar(&self, root: u32, target_idx: u32) -> bool {
        let mut stack = vec![(root, target_idx)];
        let mut seen: FxHashSet<(u32, u32)> = FxHashSet::default();
        while let Some((term_id, idx)) = stack.pop() {
            let node = self.get(term_id);
            let ld = (node.flags >> 3) as u32;
            if ld < LOOSE_DEPTH_CAP as u32 {
                if ld <= idx {
                    continue;
                }
                if ld == idx + 1 {
                    return true;
                }
            }
            if (node.flags & FLAG_HAS_BVAR) == 0 {
                continue;
            }
            if !seen.insert((term_id, idx)) {
                continue;
            }
            match node.tag {
                TAG_BVAR => {
                    if node.left == idx {
                        return true;
                    }
                }
                TAG_APP | TAG_EQ | TAG_OR => {
                    stack.push((node.right, idx));
                    stack.push((node.left, idx));
                }
                TAG_LAM | TAG_FORALL => stack.push((node.right, idx + 1)),
                TAG_NOT => stack.push((node.left, idx)),
                _ => {}
            }
        }
        false
    }

    pub fn shift(&mut self, root: u32, delta: i32, root_cutoff: u32) -> u32 {
        if delta == 0 {
            return root;
        }
        let rn = self.get(root);
        let rld = (rn.flags >> 3) as u32;
        if rld < LOOSE_DEPTH_CAP as u32 && rld <= root_cutoff {
            return root;
        }
        enum Frame {
            Eval(u32, u32),
            Finish1(u32, u8, u16, u32, u32),
            Finish2(u32, u8, u32, u32, u32),
        }
        let mut memo: FxHashMap<(u32, u32), u32> = FxHashMap::default();
        let mut stack: Vec<Frame> = vec![Frame::Eval(root, root_cutoff)];
        let mut vals: Vec<u32> = Vec::with_capacity(64);

        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Eval(term_id, cutoff) => {
                    let n = self.get(term_id);
                    let ld = (n.flags >> 3) as u32;
                    if ld < LOOSE_DEPTH_CAP as u32 && ld <= cutoff {
                        vals.push(term_id);
                        continue;
                    }
                    if let Some(&cached) = memo.get(&(term_id, cutoff)) {
                        vals.push(cached);
                        continue;
                    }
                    match n.tag {
                        TAG_BVAR => {
                            let res = if n.left >= cutoff {
                                let new_idx = (n.left as i64 + delta as i64) as u32;
                                self.mk_bvar(new_idx, n.type_id)
                            } else {
                                term_id
                            };
                            memo.insert((term_id, cutoff), res);
                            vals.push(res);
                        }
                        TAG_APP | TAG_EQ | TAG_OR => {
                            stack.push(Frame::Finish2(term_id, n.tag, n.left, n.right, cutoff));
                            stack.push(Frame::Eval(n.right, cutoff));
                            stack.push(Frame::Eval(n.left, cutoff));
                        }
                        TAG_LAM | TAG_FORALL => {
                            stack.push(Frame::Finish1(
                                term_id,
                                n.tag,
                                n.left as u16,
                                n.right,
                                cutoff,
                            ));
                            stack.push(Frame::Eval(n.right, cutoff + 1));
                        }
                        TAG_NOT => {
                            stack.push(Frame::Finish1(term_id, TAG_NOT, 0, n.left, cutoff));
                            stack.push(Frame::Eval(n.left, cutoff));
                        }
                        _ => {
                            vals.push(term_id);
                        }
                    }
                }
                Frame::Finish1(orig, tag, aux, orig_child, cutoff) => {
                    let c2 = vals.pop().unwrap();
                    let res = if c2 == orig_child {
                        orig
                    } else {
                        self.rebuild1(tag, aux, c2)
                    };
                    memo.insert((orig, cutoff), res);
                    vals.push(res);
                }
                Frame::Finish2(orig, tag, orig_l, orig_r, cutoff) => {
                    let r2 = vals.pop().unwrap();
                    let l2 = vals.pop().unwrap();
                    let res = if l2 == orig_l && r2 == orig_r {
                        orig
                    } else {
                        self.rebuild2(tag, l2, r2)
                    };
                    memo.insert((orig, cutoff), res);
                    vals.push(res);
                }
            }
        }
        vals.pop().unwrap()
    }

    pub fn subst_bvar(&mut self, root_body: u32, root_idx: u32, root_rep: u32) -> u32 {
        let rn = self.get(root_body);
        let rld = (rn.flags >> 3) as u32;
        if rld < LOOSE_DEPTH_CAP as u32 && rld <= root_idx {
            return root_body;
        }
        enum Frame {
            Eval(u32, u32, u32),
            Finish1(u32, u8, u16, u32, u32, u32),
            Finish2(u32, u8, u32, u32, u32, u32),
        }
        let mut memo: FxHashMap<(u32, u32, u32), u32> = FxHashMap::default();
        let mut stack: Vec<Frame> = vec![Frame::Eval(root_body, root_idx, root_rep)];
        let mut vals: Vec<u32> = Vec::with_capacity(64);

        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Eval(body_id, bvar_idx, rep_id) => {
                    let n = self.get(body_id);
                    let ld = (n.flags >> 3) as u32;
                    if ld < LOOSE_DEPTH_CAP as u32 && ld <= bvar_idx {
                        vals.push(body_id);
                        continue;
                    }
                    if let Some(&cached) = memo.get(&(body_id, bvar_idx, rep_id)) {
                        vals.push(cached);
                        continue;
                    }
                    match n.tag {
                        TAG_BVAR => {
                            let res = if n.left == bvar_idx {
                                rep_id
                            } else if n.left > bvar_idx {
                                self.mk_bvar(n.left - 1, n.type_id)
                            } else {
                                body_id
                            };
                            memo.insert((body_id, bvar_idx, rep_id), res);
                            vals.push(res);
                        }
                        TAG_APP | TAG_EQ | TAG_OR => {
                            stack.push(Frame::Finish2(
                                body_id, n.tag, n.left, n.right, bvar_idx, rep_id,
                            ));
                            stack.push(Frame::Eval(n.right, bvar_idx, rep_id));
                            stack.push(Frame::Eval(n.left, bvar_idx, rep_id));
                        }
                        TAG_LAM | TAG_FORALL => {
                            let rep_shifted = self.shift(rep_id, 1, 0);
                            stack.push(Frame::Finish1(
                                body_id,
                                n.tag,
                                n.left as u16,
                                n.right,
                                bvar_idx,
                                rep_id,
                            ));
                            stack.push(Frame::Eval(n.right, bvar_idx + 1, rep_shifted));
                        }
                        TAG_NOT => {
                            stack.push(Frame::Finish1(
                                body_id, TAG_NOT, 0, n.left, bvar_idx, rep_id,
                            ));
                            stack.push(Frame::Eval(n.left, bvar_idx, rep_id));
                        }
                        _ => vals.push(body_id),
                    }
                }
                Frame::Finish1(orig, tag, aux, orig_child, bvar_idx, rep_id) => {
                    let c2 = vals.pop().unwrap();
                    let res = if c2 == orig_child {
                        orig
                    } else {
                        self.rebuild1(tag, aux, c2)
                    };
                    memo.insert((orig, bvar_idx, rep_id), res);
                    vals.push(res);
                }
                Frame::Finish2(orig, tag, orig_l, orig_r, bvar_idx, rep_id) => {
                    let r2 = vals.pop().unwrap();
                    let l2 = vals.pop().unwrap();
                    let res = if l2 == orig_l && r2 == orig_r {
                        orig
                    } else {
                        self.rebuild2(tag, l2, r2)
                    };
                    memo.insert((orig, bvar_idx, rep_id), res);
                    vals.push(res);
                }
            }
        }
        vals.pop().unwrap()
    }

    // -----------------------------------------------------------------------
    // Beta-eta normalization (100% iterative + array-indexed `norm_memo`)
    // -----------------------------------------------------------------------

    #[inline]
    fn truth_value(&self, term_id: u32) -> i8 {
        let n = self.get(term_id);
        if n.tag == TAG_CONST {
            if Some(n.left) == self.true_sym_id {
                return 1;
            }
            if Some(n.left) == self.false_sym_id {
                return -1;
            }
        }
        0
    }

    pub fn beta_eta_norm(&mut self, root: u32) -> u32 {
        let cached = self.norm_memo[root as usize];
        if cached != UNCOMPUTED_NORM {
            return cached;
        }
        enum Frame {
            Eval(u32),
            FinishApp(u32, u32, u32),
            FinishBeta(u32),
            FinishLam(u32, u16, u32),
            FinishForall(u32, u16, u32),
            FinishEq(u32, u32, u32),
            FinishOr(u32, u32, u32),
            FinishNot(u32, u32),
        }
        let mut stack: Vec<Frame> = vec![Frame::Eval(root)];
        let mut vals: Vec<u32> = Vec::with_capacity(64);

        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Eval(term_id) => {
                    let c = self.norm_memo[term_id as usize];
                    if c != UNCOMPUTED_NORM {
                        vals.push(c);
                        continue;
                    }
                    let n = self.get(term_id);
                    match n.tag {
                        TAG_APP => {
                            stack.push(Frame::FinishApp(term_id, n.left, n.right));
                            stack.push(Frame::Eval(n.right));
                            stack.push(Frame::Eval(n.left));
                        }
                        TAG_LAM => {
                            stack.push(Frame::FinishLam(term_id, n.left as u16, n.right));
                            stack.push(Frame::Eval(n.right));
                        }
                        TAG_FORALL => {
                            stack.push(Frame::FinishForall(term_id, n.left as u16, n.right));
                            stack.push(Frame::Eval(n.right));
                        }
                        TAG_EQ => {
                            stack.push(Frame::FinishEq(term_id, n.left, n.right));
                            stack.push(Frame::Eval(n.right));
                            stack.push(Frame::Eval(n.left));
                        }
                        TAG_OR => {
                            stack.push(Frame::FinishOr(term_id, n.left, n.right));
                            stack.push(Frame::Eval(n.right));
                            stack.push(Frame::Eval(n.left));
                        }
                        TAG_NOT => {
                            stack.push(Frame::FinishNot(term_id, n.left));
                            stack.push(Frame::Eval(n.left));
                        }
                        _ => vals.push(term_id),
                    }
                }
                Frame::FinishApp(orig, left, right) => {
                    let a_norm = vals.pop().unwrap();
                    let f_norm = vals.pop().unwrap();
                    let fn_node = self.get(f_norm);
                    if fn_node.tag == TAG_LAM {
                        let subbed = self.subst_bvar(fn_node.right, 0, a_norm);
                        stack.push(Frame::FinishBeta(orig));
                        stack.push(Frame::Eval(subbed));
                    } else {
                        let res = if f_norm == left && a_norm == right {
                            orig
                        } else {
                            self.mk_app(f_norm, a_norm).unwrap()
                        };
                        self.norm_memo[orig as usize] = res;
                        self.norm_memo[res as usize] = res;
                        vals.push(res);
                    }
                }
                Frame::FinishBeta(orig) => {
                    let res = *vals.last().unwrap();
                    self.norm_memo[orig as usize] = res;
                    self.norm_memo[res as usize] = res;
                }
                Frame::FinishLam(orig, dom, right) => {
                    let b_norm = vals.pop().unwrap();
                    let bn = self.get(b_norm);
                    let res = if bn.tag == TAG_APP {
                        let arg = self.get(bn.right);
                        if arg.tag == TAG_BVAR && arg.left == 0 && !self.occurs_bvar(bn.left, 0) {
                            self.shift(bn.left, -1, 1)
                        } else if b_norm == right {
                            orig
                        } else {
                            self.mk_lam(dom, b_norm)
                        }
                    } else if b_norm == right {
                        orig
                    } else {
                        self.mk_lam(dom, b_norm)
                    };
                    self.norm_memo[orig as usize] = res;
                    self.norm_memo[res as usize] = res;
                    vals.push(res);
                }
                Frame::FinishForall(orig, dom, right) => {
                    let b_norm = vals.pop().unwrap();
                    let res = if b_norm == right {
                        orig
                    } else {
                        self.mk_forall(dom, b_norm).unwrap()
                    };
                    self.norm_memo[orig as usize] = res;
                    self.norm_memo[res as usize] = res;
                    vals.push(res);
                }
                Frame::FinishEq(orig, left, right) => {
                    let r_norm = vals.pop().unwrap();
                    let l_norm = vals.pop().unwrap();
                    let res = if l_norm == left && r_norm == right {
                        orig
                    } else {
                        self.mk_eq(l_norm, r_norm).unwrap()
                    };
                    self.norm_memo[orig as usize] = res;
                    self.norm_memo[res as usize] = res;
                    vals.push(res);
                }
                Frame::FinishOr(orig, left, right) => {
                    let r_norm = vals.pop().unwrap();
                    let l_norm = vals.pop().unwrap();
                    let res = match self.truth_value(l_norm) {
                        1 => self.mk_const("$true", TY_O),
                        -1 => {
                            if self.truth_value(r_norm) == 1 {
                                self.mk_const("$true", TY_O)
                            } else {
                                r_norm
                            }
                        }
                        _ => match self.truth_value(r_norm) {
                            1 => self.mk_const("$true", TY_O),
                            -1 => l_norm,
                            _ => {
                                if l_norm == left && r_norm == right {
                                    orig
                                } else {
                                    self.mk_or(l_norm, r_norm).unwrap()
                                }
                            }
                        },
                    };
                    self.norm_memo[orig as usize] = res;
                    self.norm_memo[res as usize] = res;
                    vals.push(res);
                }
                Frame::FinishNot(orig, left) => {
                    let l_norm = vals.pop().unwrap();
                    let ln = self.get(l_norm);
                    let res = if ln.tag == TAG_NOT {
                        ln.left
                    } else if ln.tag == TAG_CONST {
                        if Some(ln.left) == self.true_sym_id {
                            self.mk_const("$false", TY_O)
                        } else if Some(ln.left) == self.false_sym_id {
                            self.mk_const("$true", TY_O)
                        } else if l_norm == left {
                            orig
                        } else {
                            self.mk_not(l_norm).unwrap()
                        }
                    } else if l_norm == left {
                        orig
                    } else {
                        self.mk_not(l_norm).unwrap()
                    };
                    self.norm_memo[orig as usize] = res;
                    self.norm_memo[res as usize] = res;
                    vals.push(res);
                }
            }
        }
        vals.pop().unwrap()
    }

    // -----------------------------------------------------------------------
    // Lazy array-indexed KBO metadata & comparison (100% iterative)
    // -----------------------------------------------------------------------

    pub fn ensure_kbo_meta(&mut self, root: u32) -> &KboMeta {
        if self.kbo_meta[root as usize].is_none() {
            let mut stack: Vec<(u32, bool)> = vec![(root, false)];
            while let Some((id, post)) = stack.pop() {
                if self.kbo_meta[id as usize].is_some() {
                    continue;
                }
                let n = self.get(id);
                if !post {
                    match n.tag {
                        TAG_FVAR => {
                            self.kbo_meta[id as usize] = Some(KboMeta {
                                weight: 1,
                                vars: vec![(n.left, 1)],
                            });
                        }
                        TAG_BVAR | TAG_CONST | TAG_COMB | TAG_SKOLEM => {
                            self.kbo_meta[id as usize] = Some(KboMeta {
                                weight: 1,
                                vars: Vec::new(),
                            });
                        }
                        TAG_NOT => {
                            if self.kbo_meta[n.left as usize].is_some() {
                                let m = self.kbo_meta[n.left as usize].as_ref().unwrap();
                                self.kbo_meta[id as usize] = Some(KboMeta {
                                    weight: 1u64.saturating_add(m.weight),
                                    vars: m.vars.clone(),
                                });
                            } else {
                                stack.push((id, true));
                                stack.push((n.left, false));
                            }
                        }
                        TAG_LAM | TAG_FORALL => {
                            if self.kbo_meta[n.right as usize].is_some() {
                                let m = self.kbo_meta[n.right as usize].as_ref().unwrap();
                                self.kbo_meta[id as usize] = Some(KboMeta {
                                    weight: 1u64.saturating_add(m.weight),
                                    vars: m.vars.clone(),
                                });
                            } else {
                                stack.push((id, true));
                                stack.push((n.right, false));
                            }
                        }
                        TAG_APP | TAG_EQ | TAG_OR => {
                            let l_ready = self.kbo_meta[n.left as usize].is_some();
                            let r_ready = self.kbo_meta[n.right as usize].is_some();
                            if l_ready && r_ready {
                                let ml = self.kbo_meta[n.left as usize].as_ref().unwrap();
                                let mr = self.kbo_meta[n.right as usize].as_ref().unwrap();
                                let vars = if (n.flags & FLAG_HAS_FVAR) == 0 {
                                    Vec::new()
                                } else {
                                    merge_vars_sorted(&ml.vars, &mr.vars)
                                };
                                self.kbo_meta[id as usize] = Some(KboMeta {
                                    weight: 1u64.saturating_add(ml.weight).saturating_add(mr.weight),
                                    vars,
                                });
                            } else {
                                stack.push((id, true));
                                if !r_ready {
                                    stack.push((n.right, false));
                                }
                                if !l_ready && n.left != n.right {
                                    stack.push((n.left, false));
                                }
                            }
                        }
                        _ => {
                            self.kbo_meta[id as usize] = Some(KboMeta {
                                weight: 1,
                                vars: Vec::new(),
                            });
                        }
                    }
                } else {
                    let meta = match n.tag {
                        TAG_NOT => {
                            let m = self.kbo_meta[n.left as usize].as_ref().unwrap();
                            KboMeta {
                                weight: 1u64.saturating_add(m.weight),
                                vars: m.vars.clone(),
                            }
                        }
                        TAG_LAM | TAG_FORALL => {
                            let m = self.kbo_meta[n.right as usize].as_ref().unwrap();
                            KboMeta {
                                weight: 1u64.saturating_add(m.weight),
                                vars: m.vars.clone(),
                            }
                        }
                        TAG_APP | TAG_EQ | TAG_OR => {
                            let ml = self.kbo_meta[n.left as usize].as_ref().unwrap();
                            let mr = self.kbo_meta[n.right as usize].as_ref().unwrap();
                            let vars = if (n.flags & FLAG_HAS_FVAR) == 0 {
                                Vec::new()
                            } else {
                                merge_vars_sorted(&ml.vars, &mr.vars)
                            };
                            KboMeta {
                                weight: 1u64.saturating_add(ml.weight).saturating_add(mr.weight),
                                vars,
                            }
                        }
                        _ => KboMeta {
                            weight: 1,
                            vars: Vec::new(),
                        },
                    };
                    self.kbo_meta[id as usize] = Some(meta);
                }
            }
        }
        self.kbo_meta[root as usize].as_ref().unwrap()
    }

    pub fn set_conj_syms(&mut self, syms: &[u32], non_conj_weight: u32) {
        self.conj_syms.clear();
        for &s in syms {
            self.conj_syms.insert(s);
        }
        self.non_conj_weight = non_conj_weight.max(1);
        self.conj_weight_memo.fill(0);
    }

    pub fn term_conj_weight(&mut self, root: u32) -> u32 {
        if self.conj_syms.is_empty() {
            return self.ensure_kbo_meta(root).weight.min(u32::MAX as u64) as u32;
        }
        if self.conj_weight_memo[root as usize] != 0 {
            return self.conj_weight_memo[root as usize];
        }
        let mut stack: Vec<(u32, bool)> = vec![(root, false)];
        while let Some((id, post)) = stack.pop() {
            if self.conj_weight_memo[id as usize] != 0 {
                continue;
            }
            let n = self.get(id);
            if !post {
                match n.tag {
                    TAG_CONST => {
                        let w = if self.conj_syms.contains(&n.left)
                            || self.true_sym_id == Some(n.left)
                            || self.false_sym_id == Some(n.left)
                        {
                            1
                        } else {
                            self.non_conj_weight
                        };
                        self.conj_weight_memo[id as usize] = w;
                    }
                    TAG_FVAR | TAG_BVAR | TAG_COMB | TAG_SKOLEM => {
                        self.conj_weight_memo[id as usize] = 1;
                    }
                    TAG_NOT => {
                        let cw = self.conj_weight_memo[n.left as usize];
                        if cw != 0 {
                            self.conj_weight_memo[id as usize] = 1u32.saturating_add(cw);
                        } else {
                            stack.push((id, true));
                            stack.push((n.left, false));
                        }
                    }
                    TAG_LAM | TAG_FORALL => {
                        let cw = self.conj_weight_memo[n.right as usize];
                        if cw != 0 {
                            self.conj_weight_memo[id as usize] = 1u32.saturating_add(cw);
                        } else {
                            stack.push((id, true));
                            stack.push((n.right, false));
                        }
                    }
                    TAG_APP | TAG_EQ | TAG_OR => {
                        let lw = self.conj_weight_memo[n.left as usize];
                        let rw = self.conj_weight_memo[n.right as usize];
                        if lw != 0 && rw != 0 {
                            self.conj_weight_memo[id as usize] =
                                1u32.saturating_add(lw).saturating_add(rw);
                        } else {
                            stack.push((id, true));
                            if rw == 0 {
                                stack.push((n.right, false));
                            }
                            if lw == 0 && n.left != n.right {
                                stack.push((n.left, false));
                            }
                        }
                    }
                    _ => {
                        self.conj_weight_memo[id as usize] = 1;
                    }
                }
            } else {
                let w = match n.tag {
                    TAG_NOT => 1u32.saturating_add(self.conj_weight_memo[n.left as usize]),
                    TAG_LAM | TAG_FORALL => {
                        1u32.saturating_add(self.conj_weight_memo[n.right as usize])
                    }
                    TAG_APP | TAG_EQ | TAG_OR => 1u32
                        .saturating_add(self.conj_weight_memo[n.left as usize])
                        .saturating_add(self.conj_weight_memo[n.right as usize]),
                    _ => 1,
                };
                self.conj_weight_memo[id as usize] = w;
            }
        }
        self.conj_weight_memo[root as usize]
    }

    fn kbo_compare(&mut self, root_s: u32, root_t: u32) -> KboOrd {
        let mut stack = vec![(root_s, root_t)];
        while let Some((s_id, t_id)) = stack.pop() {
            if s_id == t_id {
                continue;
            }
            self.ensure_kbo_meta(s_id);
            self.ensure_kbo_meta(t_id);
            let ms = self.kbo_meta[s_id as usize].as_ref().unwrap();
            let mt = self.kbo_meta[t_id as usize].as_ref().unwrap();
            let ws = ms.weight;
            let wt = mt.weight;
            if ws > wt {
                return if vars_dominate_sorted(&ms.vars, &mt.vars) {
                    KboOrd::Gt
                } else {
                    KboOrd::Inc
                };
            } else if wt > ws {
                return if vars_dominate_sorted(&mt.vars, &ms.vars) {
                    KboOrd::Lt
                } else {
                    KboOrd::Inc
                };
            } else if ms.vars != mt.vars {
                return KboOrd::Inc;
            }
            // Equal weight and equal variable multiset -> lexicographic tie-break
            let ns = self.get(s_id);
            let nt = self.get(t_id);
            if ns.tag != nt.tag {
                return if ns.tag > nt.tag {
                    KboOrd::Gt
                } else {
                    KboOrd::Lt
                };
            }
            match ns.tag {
                TAG_CONST | TAG_COMB | TAG_SKOLEM | TAG_BVAR => {
                    if ns.left > nt.left {
                        return KboOrd::Gt;
                    } else if ns.left < nt.left {
                        return KboOrd::Lt;
                    }
                }
                TAG_NOT => stack.push((ns.left, nt.left)),
                TAG_LAM | TAG_FORALL => {
                    if ns.left != nt.left {
                        return if ns.left > nt.left {
                            KboOrd::Gt
                        } else {
                            KboOrd::Lt
                        };
                    }
                    stack.push((ns.right, nt.right));
                }
                TAG_APP | TAG_EQ | TAG_OR => {
                    stack.push((ns.right, nt.right));
                    stack.push((ns.left, nt.left));
                }
                _ => return KboOrd::Inc,
            }
        }
        KboOrd::Eq
    }

    // -----------------------------------------------------------------------
    // Free variables, occurs_fvar, subst_fvar (100% iterative)
    // -----------------------------------------------------------------------

    pub fn free_vars(&self, root: u32) -> Vec<(u32, u16)> {
        let mut out: FxHashSet<(u32, u16)> = FxHashSet::default();
        let mut seen: FxHashSet<u32> = FxHashSet::default();
        let mut stack = vec![root];
        while let Some(id) = stack.pop() {
            let n = self.get(id);
            if (n.flags & FLAG_HAS_FVAR) == 0 || !seen.insert(id) {
                continue;
            }
            match n.tag {
                TAG_FVAR => {
                    out.insert((n.left, n.type_id));
                }
                TAG_NOT => stack.push(n.left),
                TAG_LAM | TAG_FORALL => stack.push(n.right),
                TAG_APP | TAG_EQ | TAG_OR => {
                    stack.push(n.right);
                    stack.push(n.left);
                }
                _ => {}
            }
        }
        out.into_iter().collect()
    }

    pub fn occurs_fvar(
        &mut self,
        term_id: u32,
        target_fvar: u32,
        subst: &FxHashMap<u32, u32>,
    ) -> bool {
        let node = self.get(term_id);
        if (node.flags & FLAG_HAS_FVAR) == 0 {
            return false;
        }
        if subst.is_empty() {
            let m = self.ensure_kbo_meta(term_id);
            return vars_contains(&m.vars, target_fvar);
        }
        let mut seen: FxHashSet<u32> = FxHashSet::default();
        let mut stack = vec![term_id];
        while let Some(id) = stack.pop() {
            let n = self.get(id);
            if (n.flags & FLAG_HAS_FVAR) == 0 || !seen.insert(id) {
                continue;
            }
            match n.tag {
                TAG_FVAR => {
                    if n.left == target_fvar {
                        return true;
                    }
                    if let Some(&rep) = subst.get(&n.left) {
                        stack.push(rep);
                    }
                }
                TAG_NOT => stack.push(n.left),
                TAG_LAM | TAG_FORALL => stack.push(n.right),
                TAG_APP | TAG_EQ | TAG_OR => {
                    stack.push(n.right);
                    stack.push(n.left);
                }
                _ => {}
            }
        }
        false
    }

    fn vars_share_subst(&mut self, term_id: u32, subst: &FxHashMap<u32, u32>) -> bool {
        self.ensure_kbo_meta(term_id);
        let vars = &self.kbo_meta[term_id as usize].as_ref().unwrap().vars;
        if vars.is_empty() || subst.is_empty() {
            return false;
        }
        if vars.len() <= subst.len() {
            vars.iter().any(|&(v, _)| subst.contains_key(&v))
        } else {
            subst.keys().any(|&v| vars_contains(vars, v))
        }
    }

    pub fn subst_idempotent(&mut self, subst: &FxHashMap<u32, u32>) -> bool {
        if subst.len() <= 1 {
            return true;
        }
        for &rep_id in subst.values() {
            if self.vars_share_subst(rep_id, subst) {
                return false;
            }
        }
        true
    }

    pub fn subst_fvar(&mut self, term_id: u32, subst: &FxHashMap<u32, u32>) -> u32 {
        if subst.is_empty() {
            return term_id;
        }
        let node = self.get(term_id);
        if (node.flags & FLAG_HAS_FVAR) == 0 {
            return term_id;
        }
        if !self.vars_share_subst(term_id, subst) {
            return term_id;
        }
        let idempotent = self.subst_idempotent(subst);
        let raw = self.do_subst_fvar_iter(term_id, subst, 0, idempotent);
        if raw == term_id {
            term_id
        } else {
            self.beta_eta_norm(raw)
        }
    }

    fn do_subst_fvar_iter(
        &mut self,
        root: u32,
        subst: &FxHashMap<u32, u32>,
        root_depth: u32,
        idempotent: bool,
    ) -> u32 {
        enum Frame {
            Eval(u32, u32),
            Finish1(u32, u8, u16, u32, u32),
            Finish2(u32, u8, u32, u32, u32),
        }
        let mut memo: FxHashMap<(u32, u32), u32> = FxHashMap::default();
        let mut stack: Vec<Frame> = vec![Frame::Eval(root, root_depth)];
        let mut vals: Vec<u32> = Vec::with_capacity(64);

        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Eval(term_id, depth) => {
                    let n = self.get(term_id);
                    if (n.flags & FLAG_HAS_FVAR) == 0 {
                        vals.push(term_id);
                        continue;
                    }
                    if n.tag == TAG_FVAR {
                        if let Some(&rep_id) = subst.get(&n.left) {
                            let shifted = self.shift(rep_id, depth as i32, 0);
                            if idempotent {
                                vals.push(shifted);
                            } else {
                                let sn = self.get(shifted);
                                if (sn.flags & FLAG_HAS_FVAR) == 0 || subst.len() <= 1 {
                                    vals.push(shifted);
                                } else {
                                    let mut sub_subst = subst.clone();
                                    sub_subst.remove(&n.left);
                                    if sub_subst.is_empty() {
                                        vals.push(shifted);
                                    } else {
                                        let sub_idem = self.subst_idempotent(&sub_subst);
                                        let res = self.do_subst_fvar_iter(
                                            shifted, &sub_subst, depth, sub_idem,
                                        );
                                        vals.push(res);
                                    }
                                }
                            }
                        } else {
                            vals.push(term_id);
                        }
                        continue;
                    }
                    if let Some(&cached) = memo.get(&(term_id, depth)) {
                        vals.push(cached);
                        continue;
                    }
                    match n.tag {
                        TAG_APP | TAG_EQ | TAG_OR => {
                            stack.push(Frame::Finish2(term_id, n.tag, n.left, n.right, depth));
                            stack.push(Frame::Eval(n.right, depth));
                            stack.push(Frame::Eval(n.left, depth));
                        }
                        TAG_LAM | TAG_FORALL => {
                            stack.push(Frame::Finish1(
                                term_id,
                                n.tag,
                                n.left as u16,
                                n.right,
                                depth,
                            ));
                            stack.push(Frame::Eval(n.right, depth + 1));
                        }
                        TAG_NOT => {
                            stack.push(Frame::Finish1(term_id, TAG_NOT, 0, n.left, depth));
                            stack.push(Frame::Eval(n.left, depth));
                        }
                        _ => vals.push(term_id),
                    }
                }
                Frame::Finish1(orig, tag, aux, orig_child, depth) => {
                    let c2 = vals.pop().unwrap();
                    let res = if c2 == orig_child {
                        orig
                    } else {
                        self.rebuild1(tag, aux, c2)
                    };
                    memo.insert((orig, depth), res);
                    vals.push(res);
                }
                Frame::Finish2(orig, tag, orig_l, orig_r, depth) => {
                    let r2 = vals.pop().unwrap();
                    let l2 = vals.pop().unwrap();
                    let res = if l2 == orig_l && r2 == orig_r {
                        orig
                    } else {
                        self.rebuild2(tag, l2, r2)
                    };
                    memo.insert((orig, depth), res);
                    vals.push(res);
                }
            }
        }
        vals.pop().unwrap()
    }

    // -----------------------------------------------------------------------
    // Pattern matching (iterative worklist + bounded eq flip depth <= 8)
    // -----------------------------------------------------------------------

    pub fn match_pattern(
        &self,
        pat_id: u32,
        target_id: u32,
        subst: &mut Vec<(u32, u32)>,
        eq_depth: u8,
    ) -> bool {
        let mut stack = vec![(pat_id, target_id)];
        self.match_pattern_worklist(&mut stack, subst, eq_depth)
    }

    fn match_pattern_worklist(
        &self,
        stack: &mut Vec<(u32, u32)>,
        subst: &mut Vec<(u32, u32)>,
        eq_depth: u8,
    ) -> bool {
        while let Some((pat_id, target_id)) = stack.pop() {
            let p = self.get(pat_id);
            if (p.flags & FLAG_HAS_FVAR) == 0 {
                if pat_id != target_id {
                    return false;
                }
                continue;
            }
            let t = self.get(target_id);
            if p.type_id != t.type_id {
                return false;
            }
            if p.tag == TAG_FVAR {
                if self.has_loose_bvar(target_id, 0) {
                    return false;
                }
                let mut matched = false;
                for &(k, v) in subst.iter() {
                    if k == p.left {
                        if v != target_id {
                            return false;
                        }
                        matched = true;
                        break;
                    }
                }
                if !matched {
                    subst.push((p.left, target_id));
                }
                continue;
            }
            if p.tag != t.tag {
                return false;
            }
            match p.tag {
                TAG_NOT => stack.push((p.left, t.left)),
                TAG_LAM | TAG_FORALL => {
                    if p.left != t.left {
                        return false;
                    }
                    stack.push((p.right, t.right));
                }
                TAG_APP | TAG_OR => {
                    stack.push((p.right, t.right));
                    stack.push((p.left, t.left));
                }
                TAG_EQ => {
                    // Direct orientation first; only branch on flip (C stack bounded <= 8).
                    let mark = subst.len();
                    let mut sub_stack = vec![(p.right, t.right), (p.left, t.left)];
                    if self.match_pattern_worklist(&mut sub_stack, subst, eq_depth) {
                        continue;
                    }
                    subst.truncate(mark);
                    if p.left == p.right || t.left == t.right || eq_depth == 0 {
                        return false;
                    }
                    sub_stack.clear();
                    sub_stack.push((p.right, t.left));
                    sub_stack.push((p.left, t.right));
                    if self.match_pattern_worklist(&mut sub_stack, subst, eq_depth - 1) {
                        continue;
                    }
                    subst.truncate(mark);
                    return false;
                }
                _ => return false,
            }
        }
        true
    }

    pub fn match_exact(
        &self,
        pat_id: u32,
        target_id: u32,
        subst: &mut Vec<(u32, u32)>,
    ) -> bool {
        let mark = subst.len();
        let mut stack = vec![(pat_id, target_id)];
        while let Some((pid, tid)) = stack.pop() {
            let p = self.get(pid);
            if (p.flags & FLAG_HAS_FVAR) == 0 {
                if pid != tid {
                    subst.truncate(mark);
                    return false;
                }
                continue;
            }
            let t = self.get(tid);
            if p.type_id != t.type_id {
                subst.truncate(mark);
                return false;
            }
            if p.tag == TAG_FVAR {
                if self.has_loose_bvar(tid, 0) {
                    subst.truncate(mark);
                    return false;
                }
                let mut found = false;
                for &(k, v) in subst.iter() {
                    if k == p.left {
                        if v != tid {
                            subst.truncate(mark);
                            return false;
                        }
                        found = true;
                        break;
                    }
                }
                if !found {
                    subst.push((p.left, tid));
                }
                continue;
            }
            if p.tag != t.tag {
                subst.truncate(mark);
                return false;
            }
            match p.tag {
                TAG_NOT => stack.push((p.left, t.left)),
                TAG_LAM | TAG_FORALL => {
                    if p.left != t.left {
                        subst.truncate(mark);
                        return false;
                    }
                    stack.push((p.right, t.right));
                }
                TAG_APP | TAG_EQ | TAG_OR => {
                    stack.push((p.right, t.right));
                    stack.push((p.left, t.left));
                }
                _ => {
                    subst.truncate(mark);
                    return false;
                }
            }
        }
        true
    }

    // -----------------------------------------------------------------------
    // Tree size, feature_vector, Subsumption clause_fv & count_symbols (iterative)
    // -----------------------------------------------------------------------

    pub fn tree_size_exceeds(&self, term_id: u32, limit: u32) -> bool {
        let mut stack = vec![term_id];
        let mut budget = limit.saturating_add(1);
        while let Some(id) = stack.pop() {
            if budget == 0 {
                return true;
            }
            budget -= 1;
            let n = self.get(id);
            match n.tag {
                TAG_APP | TAG_EQ | TAG_OR => {
                    stack.push(n.right);
                    stack.push(n.left);
                }
                TAG_LAM | TAG_FORALL => stack.push(n.right),
                TAG_NOT => stack.push(n.left),
                _ => {}
            }
        }
        budget == 0
    }

    pub fn feature_vector(&self, root: u32) -> [u32; 16] {
        let mut acc = [0u32; 16];
        let mut max_depth = 0u32;
        let mut stack = vec![(root, 1u32)];
        while let Some((id, depth)) = stack.pop() {
            if depth > max_depth {
                max_depth = depth;
            }
            let n = self.get(id);
            acc[0] += 1;
            if (1..=11).contains(&n.tag) {
                acc[(n.tag as usize) + 1] += 1;
            }
            match n.tag {
                TAG_CONST => {
                    let bucket = 13 + ((n.left as usize) % 3);
                    acc[bucket] += 1;
                }
                TAG_NOT => stack.push((n.left, depth + 1)),
                TAG_LAM | TAG_FORALL => stack.push((n.right, depth + 1)),
                TAG_APP | TAG_EQ | TAG_OR => {
                    stack.push((n.right, depth + 1));
                    stack.push((n.left, depth + 1));
                }
                _ => {}
            }
        }
        acc[1] = max_depth;
        acc
    }

    pub fn clause_fv(&self, lits: &[(bool, u32)]) -> [u16; 16] {
        if lits.is_empty() {
            return [0u16; 16];
        }
        let mut memo: FxHashMap<u32, [u16; 7]> = FxHashMap::default();
        let mut out = [0u16; 16];
        for &(is_pos, atom) in lits {
            let v = self.subsumption_term_fv_iter(atom, &mut memo);
            out[0] = out[0].saturating_add(1);
            if !is_pos {
                out[1] = out[1].saturating_add(1);
            }
            out[2] = out[2].saturating_add(v[0]);
            if is_pos {
                for k in 0..6 {
                    out[4 + k] = out[4 + k].saturating_add(v[1 + k]);
                }
            } else {
                for k in 0..6 {
                    out[10 + k] = out[10 + k].saturating_add(v[1 + k]);
                }
            }
        }
        out
    }

    fn subsumption_term_fv_iter(
        &self,
        root: u32,
        memo: &mut FxHashMap<u32, [u16; 7]>,
    ) -> [u16; 7] {
        let mut stack: Vec<(u32, bool)> = vec![(root, false)];
        while let Some((id, post)) = stack.pop() {
            if memo.contains_key(&id) {
                continue;
            }
            let n = self.get(id);
            if !post {
                match n.tag {
                    TAG_FVAR => {
                        memo.insert(id, [0; 7]);
                    }
                    TAG_CONST | TAG_SKOLEM | TAG_COMB => {
                        let mut v = [0u16; 7];
                        v[0] = 1;
                        v[1 + (n.left as usize % 6)] = 1;
                        memo.insert(id, v);
                    }
                    TAG_APP | TAG_EQ | TAG_OR => {
                        stack.push((id, true));
                        stack.push((n.right, false));
                        if n.left != n.right {
                            stack.push((n.left, false));
                        }
                    }
                    TAG_NOT => {
                        stack.push((id, true));
                        stack.push((n.left, false));
                    }
                    TAG_LAM | TAG_FORALL => {
                        stack.push((id, true));
                        stack.push((n.right, false));
                    }
                    _ => {
                        memo.insert(id, [1, 0, 0, 0, 0, 0, 0]);
                    }
                }
            } else {
                let v = match n.tag {
                    TAG_APP | TAG_EQ | TAG_OR => {
                        let l = memo[&n.left];
                        let r = memo[&n.right];
                        [
                            l[0].saturating_add(r[0]).saturating_add(1),
                            l[1].saturating_add(r[1]),
                            l[2].saturating_add(r[2]),
                            l[3].saturating_add(r[3]),
                            l[4].saturating_add(r[4]),
                            l[5].saturating_add(r[5]),
                            l[6].saturating_add(r[6]),
                        ]
                    }
                    TAG_NOT => {
                        let mut v = memo[&n.left];
                        v[0] = v[0].saturating_add(1);
                        v
                    }
                    TAG_LAM | TAG_FORALL => {
                        let mut v = memo[&n.right];
                        v[0] = v[0].saturating_add(1);
                        v
                    }
                    _ => [1, 0, 0, 0, 0, 0, 0],
                };
                memo.insert(id, v);
            }
        }
        memo[&root]
    }

    pub fn count_symbols(&self, root: u32) -> u16 {
        let mut memo: FxHashMap<u32, u16> = FxHashMap::default();
        let mut stack: Vec<(u32, bool)> = vec![(root, false)];
        while let Some((id, post)) = stack.pop() {
            if memo.contains_key(&id) {
                continue;
            }
            let n = self.get(id);
            if !post {
                match n.tag {
                    TAG_FVAR => {
                        memo.insert(id, 0);
                    }
                    TAG_APP | TAG_EQ | TAG_OR => {
                        stack.push((id, true));
                        stack.push((n.right, false));
                        if n.left != n.right {
                            stack.push((n.left, false));
                        }
                    }
                    TAG_NOT => {
                        stack.push((id, true));
                        stack.push((n.left, false));
                    }
                    TAG_LAM | TAG_FORALL => {
                        stack.push((id, true));
                        stack.push((n.right, false));
                    }
                    _ => {
                        memo.insert(id, 1);
                    }
                }
            } else {
                let c = match n.tag {
                    TAG_APP | TAG_EQ | TAG_OR => {
                        memo[&n.left].saturating_add(memo[&n.right]).saturating_add(1)
                    }
                    TAG_NOT => memo[&n.left].saturating_add(1),
                    TAG_LAM | TAG_FORALL => memo[&n.right].saturating_add(1),
                    _ => 1,
                };
                memo.insert(id, c);
            }
        }
        memo[&root]
    }

    // -----------------------------------------------------------------------
    // Demodulator.redex_positions (100% iterative pre-order)
    // -----------------------------------------------------------------------

    pub fn redex_positions(&self, root: u32) -> Vec<u32> {
        let mut out = Vec::new();
        let mut seen: FxHashSet<u32> = FxHashSet::default();
        let mut stack = vec![(root, true)];
        while let Some((term_id, check_loose)) = stack.pop() {
            if !seen.insert(term_id) {
                continue;
            }
            let n = self.get(term_id);
            if n.tag == TAG_FVAR {
                continue;
            }
            let has_bvar = (n.flags & FLAG_HAS_BVAR) != 0;
            let loose = check_loose && has_bvar && self.has_loose_bvar(term_id, 0);
            if !loose {
                out.push(term_id);
            }
            match n.tag {
                TAG_APP | TAG_EQ | TAG_OR => {
                    stack.push((n.right, loose));
                    stack.push((n.left, loose));
                }
                TAG_NOT => stack.push((n.left, loose)),
                TAG_LAM => stack.push((n.right, has_bvar)),
                _ => {}
            }
        }
        out
    }

    // -----------------------------------------------------------------------
    // FingerprintIndex.fingerprint (FP8: e, 0, 1, 2, 0.0, 0.1, 1.0, 1.1)
    // -----------------------------------------------------------------------

    pub fn fingerprint(&self, term_id: u32) -> [u32; 8] {
        const POSITIONS: [&[usize]; 8] = [
            &[],
            &[0],
            &[1],
            &[2],
            &[0, 0],
            &[0, 1],
            &[1, 0],
            &[1, 1],
        ];
        let mut out = [0u32; 8];
        for (i, pos) in POSITIONS.iter().enumerate() {
            out[i] = self.fp_sample(term_id, pos);
        }
        out
    }

    fn fp_sample(&self, mut term_id: u32, mut path: &[usize]) -> u32 {
        loop {
            let n = self.get(term_id);
            if path.is_empty() {
                return match n.tag {
                    TAG_LAM => 3,
                    TAG_NOT => 5,
                    TAG_OR => 6,
                    TAG_EQ => 9 + 4 * (self.get(n.left).type_id as u32),
                    TAG_FORALL => 10 + 4 * n.left,
                    TAG_FVAR => 1,
                    TAG_APP => {
                        let head = self.spine_head(term_id);
                        if self.get(head).tag == TAG_FVAR {
                            1
                        } else {
                            8 + 4 * head
                        }
                    }
                    _ => 8 + 4 * term_id,
                };
            }
            let idx = path[0];
            path = &path[1..];
            match n.tag {
                TAG_LAM | TAG_FVAR => return 2,
                TAG_NOT => {
                    if idx == 0 {
                        term_id = n.left;
                    } else {
                        return 0;
                    }
                }
                TAG_EQ | TAG_OR => match idx {
                    0 => term_id = n.left,
                    1 => term_id = n.right,
                    _ => return 0,
                },
                TAG_FORALL => {
                    if idx == 0 {
                        term_id = n.right;
                    } else {
                        return 0;
                    }
                }
                TAG_APP => {
                    let mut args = Vec::with_capacity(4);
                    let mut cur = term_id;
                    loop {
                        let cn = self.get(cur);
                        if cn.tag == TAG_APP {
                            args.push(cn.right);
                            cur = cn.left;
                        } else {
                            break;
                        }
                    }
                    if self.get(cur).tag == TAG_FVAR {
                        return 2;
                    } else if idx < args.len() {
                        term_id = args[args.len() - 1 - idx];
                    } else {
                        return 0;
                    }
                }
                _ => return 0,
            }
        }
    }

    #[inline]
    fn spine_head(&self, mut term_id: u32) -> u32 {
        loop {
            let n = self.get(term_id);
            if n.tag == TAG_APP {
                term_id = n.left;
            } else {
                return term_id;
            }
        }
    }

    // -----------------------------------------------------------------------
    // Terms.rename_loose (100% iterative)
    // -----------------------------------------------------------------------

    pub fn rename_loose(
        &mut self,
        root: u32,
        renaming: &FxHashMap<u32, u32>,
    ) -> Option<u32> {
        enum Frame {
            Eval(u32, u32),
            Finish1(u32, u8, u16, u32, u32),
            Finish2(u32, u8, u32, u32, u32),
        }
        let mut memo: FxHashMap<(u32, u32), u32> = FxHashMap::default();
        let mut stack: Vec<Frame> = vec![Frame::Eval(root, 0)];
        let mut vals: Vec<u32> = Vec::with_capacity(64);

        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Eval(term_id, depth) => {
                    let n = self.get(term_id);
                    if (n.flags & FLAG_HAS_BVAR) == 0 {
                        vals.push(term_id);
                        continue;
                    }
                    let ld = (n.flags >> 3) as u32;
                    if ld < LOOSE_DEPTH_CAP as u32 && ld <= depth {
                        vals.push(term_id);
                        continue;
                    }
                    if n.tag == TAG_BVAR {
                        if n.left < depth {
                            vals.push(term_id);
                        } else {
                            let &new_idx = renaming.get(&(n.left - depth))?;
                            if new_idx + depth == n.left {
                                vals.push(term_id);
                            } else {
                                vals.push(self.mk_bvar(new_idx + depth, n.type_id));
                            }
                        }
                        continue;
                    }
                    if let Some(&cached) = memo.get(&(term_id, depth)) {
                        vals.push(cached);
                        continue;
                    }
                    match n.tag {
                        TAG_APP | TAG_EQ | TAG_OR => {
                            stack.push(Frame::Finish2(term_id, n.tag, n.left, n.right, depth));
                            stack.push(Frame::Eval(n.right, depth));
                            stack.push(Frame::Eval(n.left, depth));
                        }
                        TAG_LAM | TAG_FORALL => {
                            stack.push(Frame::Finish1(
                                term_id,
                                n.tag,
                                n.left as u16,
                                n.right,
                                depth,
                            ));
                            stack.push(Frame::Eval(n.right, depth + 1));
                        }
                        TAG_NOT => {
                            stack.push(Frame::Finish1(term_id, TAG_NOT, 0, n.left, depth));
                            stack.push(Frame::Eval(n.left, depth));
                        }
                        _ => vals.push(term_id),
                    }
                }
                Frame::Finish1(orig, tag, aux, orig_child, depth) => {
                    let c2 = vals.pop().unwrap();
                    let res = if c2 == orig_child {
                        orig
                    } else {
                        self.rebuild1(tag, aux, c2)
                    };
                    memo.insert((orig, depth), res);
                    vals.push(res);
                }
                Frame::Finish2(orig, tag, orig_l, orig_r, depth) => {
                    let r2 = vals.pop().unwrap();
                    let l2 = vals.pop().unwrap();
                    let res = if l2 == orig_l && r2 == orig_r {
                        orig
                    } else {
                        self.rebuild2(tag, l2, r2)
                    };
                    memo.insert((orig, depth), res);
                    vals.push(res);
                }
            }
        }
        Some(vals.pop().unwrap())
    }

    // -----------------------------------------------------------------------
    // Unify.fo_unify + resolve_fo_subst (100% iterative)
    // -----------------------------------------------------------------------

    pub fn fo_unify(&mut self, init_pairs: &[(u32, u32)]) -> FoResult {
        let mut stack: Vec<(u32, u32)> = init_pairs.iter().rev().copied().collect();
        let mut subst: FxHashMap<u32, u32> = FxHashMap::default();

        while let Some((s0, t0)) = stack.pop() {
            if s0 == t0 {
                continue;
            }
            let (s, ns) = self.deref_fo(s0, &subst);
            let (t, nt) = self.deref_fo(t0, &subst);
            if s == t {
                continue;
            }
            if ns.type_id != nt.type_id {
                return FoResult::Fail;
            }
            if ns.tag == TAG_LAM
                || nt.tag == TAG_LAM
                || ns.tag == TAG_FORALL
                || nt.tag == TAG_FORALL
            {
                return FoResult::Fallback;
            }
            if ns.tag == TAG_FVAR {
                match self.fo_bind(ns.left, t, nt.flags, &mut subst) {
                    BindRes::Ok => continue,
                    BindRes::Fail => return FoResult::Fail,
                    BindRes::Fallback => return FoResult::Fallback,
                }
            }
            if nt.tag == TAG_FVAR {
                match self.fo_bind(nt.left, s, ns.flags, &mut subst) {
                    BindRes::Ok => continue,
                    BindRes::Fail => return FoResult::Fail,
                    BindRes::Fallback => return FoResult::Fallback,
                }
            }
            if ns.tag == TAG_APP && nt.tag == TAG_APP {
                let (hs, args_s) = match self.peel_fo_spine(ns.left, ns.right) {
                    Some(v) => v,
                    None => return FoResult::Fallback,
                };
                let (ht, args_t) = match self.peel_fo_spine(nt.left, nt.right) {
                    Some(v) => v,
                    None => return FoResult::Fallback,
                };
                if hs != ht || args_s.len() != args_t.len() {
                    return FoResult::Fail;
                }
                for (&as_id, &at_id) in args_s.iter().zip(args_t.iter()) {
                    stack.push((as_id, at_id));
                }
                continue;
            }
            if ns.tag == TAG_APP {
                return if self.fo_rigid_head(ns.left) {
                    FoResult::Fail
                } else {
                    FoResult::Fallback
                };
            }
            if nt.tag == TAG_APP {
                return if self.fo_rigid_head(nt.left) {
                    FoResult::Fail
                } else {
                    FoResult::Fallback
                };
            }
            if ns.tag != nt.tag {
                return FoResult::Fail;
            }
            match ns.tag {
                TAG_NOT => stack.push((ns.left, nt.left)),
                TAG_OR => {
                    stack.push((ns.right, nt.right));
                    stack.push((ns.left, nt.left));
                }
                TAG_EQ => {
                    if self.get(ns.left).type_id == self.get(nt.left).type_id {
                        stack.push((ns.right, nt.right));
                        stack.push((ns.left, nt.left));
                    } else {
                        return FoResult::Fail;
                    }
                }
                _ => return FoResult::Fail,
            }
        }

        if subst.is_empty() {
            return FoResult::Ok(Vec::new());
        }
        if subst.len() == 1 {
            let (&k, &v) = subst.iter().next().unwrap();
            let v_norm = self.beta_eta_norm(v);
            return FoResult::Ok(vec![(k, v_norm)]);
        }
        let mut resolved = Vec::with_capacity(subst.len());
        let entries: Vec<(u32, u32)> = subst.iter().map(|(&k, &v)| (k, v)).collect();
        for (k, v) in entries {
            let v2 = if (self.get(v).flags & FLAG_HAS_FVAR) != 0 {
                self.subst_fvar(v, &subst)
            } else {
                v
            };
            let v3 = if v2 == v { self.beta_eta_norm(v2) } else { v2 };
            resolved.push((k, v3));
        }
        FoResult::Ok(resolved)
    }

    fn deref_fo(&self, mut term_id: u32, subst: &FxHashMap<u32, u32>) -> (u32, ArenaNode) {
        loop {
            let node = self.get(term_id);
            if node.tag == TAG_FVAR && !subst.is_empty() {
                if let Some(&rep) = subst.get(&node.left) {
                    term_id = rep;
                    continue;
                }
            }
            return (term_id, node);
        }
    }

    fn fo_bind(
        &mut self,
        var: u32,
        t: u32,
        ft: u8,
        subst: &mut FxHashMap<u32, u32>,
    ) -> BindRes {
        if (ft & FLAG_HAS_BVAR) != 0 && self.has_loose_bvar(t, 0) {
            return BindRes::Fallback;
        }
        if (ft & FLAG_HAS_FVAR) == 0 {
            subst.insert(var, t);
            return BindRes::Ok;
        }
        if subst.is_empty() && !self.occurs_fvar(t, var, subst) {
            subst.insert(var, t);
            return BindRes::Ok;
        }
        match self.fo_occurs_check_iter(t, var, subst) {
            OccRes::Ok => {
                subst.insert(var, t);
                BindRes::Ok
            }
            OccRes::Fail => BindRes::Fail,
            OccRes::Fallback => BindRes::Fallback,
        }
    }

    fn fo_occurs_check_iter(
        &mut self,
        root: u32,
        target_var: u32,
        subst: &FxHashMap<u32, u32>,
    ) -> OccRes {
        let mut stack = vec![root];
        let mut seen: FxHashSet<u32> = FxHashSet::default();
        while let Some(term_id) = stack.pop() {
            let n = self.get(term_id);
            if (n.flags & FLAG_HAS_FVAR) == 0 || !seen.insert(term_id) {
                continue;
            }
            match n.tag {
                TAG_FVAR => {
                    if n.left == target_var {
                        return OccRes::Fail;
                    }
                    if let Some(&rep) = subst.get(&n.left) {
                        stack.push(rep);
                    }
                }
                TAG_APP => {
                    // Peel spine iteratively
                    let mut args = Vec::with_capacity(4);
                    let mut cur = term_id;
                    loop {
                        let cn = self.get(cur);
                        if cn.tag == TAG_APP {
                            args.push(cn.right);
                            cur = cn.left;
                        } else {
                            break;
                        }
                    }
                    let head = self.get(cur);
                    match head.tag {
                        TAG_LAM => return OccRes::Fallback,
                        TAG_FVAR => {
                            if head.left == target_var || subst.contains_key(&head.left) {
                                return OccRes::Fallback;
                            }
                            for &arg in &args {
                                if self.occurs_fvar(arg, target_var, subst) {
                                    return OccRes::Fallback;
                                }
                            }
                        }
                        _ => {
                            for &arg in &args {
                                stack.push(arg);
                            }
                        }
                    }
                }
                TAG_NOT => {
                    if !subst.is_empty() {
                        return OccRes::Fallback;
                    }
                    stack.push(n.left);
                }
                TAG_EQ => {
                    stack.push(n.right);
                    stack.push(n.left);
                }
                TAG_OR => {
                    if !subst.is_empty() {
                        return OccRes::Fallback;
                    }
                    stack.push(n.right);
                    stack.push(n.left);
                }
                TAG_LAM | TAG_FORALL => return OccRes::Fallback,
                _ => {}
            }
        }
        OccRes::Ok
    }

    fn peel_fo_spine(&self, mut fun: u32, first_arg: u32) -> Option<(u32, Vec<u32>)> {
        let mut args = vec![first_arg];
        loop {
            let n = self.get(fun);
            match n.tag {
                TAG_APP => {
                    args.push(n.right);
                    fun = n.left;
                }
                TAG_FVAR | TAG_LAM => return None,
                _ => return Some((fun, args)),
            }
        }
    }

    fn fo_rigid_head(&self, mut term_id: u32) -> bool {
        loop {
            let n = self.get(term_id);
            match n.tag {
                TAG_APP => term_id = n.left,
                TAG_FVAR | TAG_LAM => return false,
                _ => return true,
            }
        }
    }

    // -----------------------------------------------------------------------
    // Clause subsumption (exact mirror of Subsumption.subsumes?/4 :matching)
    // -----------------------------------------------------------------------

    pub fn subsumes(&self, c_lits: &[(bool, u32)], d_lits: &[(bool, u32)]) -> bool {
        if c_lits.len() > d_lits.len() {
            return false;
        }
        if c_lits.is_empty() {
            return true;
        }
        if c_lits.len() == 1 {
            let (pol, pat) = c_lits[0];
            let mut subst = Vec::with_capacity(8);
            return d_lits.iter().any(|&(t_pol, t_atom)| {
                t_pol == pol && {
                    subst.clear();
                    self.match_atom_any(pat, t_atom, &mut subst)
                }
            });
        }
        let mut used = vec![false; d_lits.len()];
        let mut subst = Vec::with_capacity(16);
        self.subsumes_rec(c_lits, 0, d_lits, &mut used, &mut subst)
    }

    fn subsumes_rec(
        &self,
        c_lits: &[(bool, u32)],
        idx: usize,
        d_lits: &[(bool, u32)],
        used: &mut [bool],
        subst: &mut Vec<(u32, u32)>,
    ) -> bool {
        if idx == c_lits.len() {
            return true;
        }
        let (pol, pat) = c_lits[idx];
        let is_last = idx + 1 == c_lits.len();
        if is_last {
            for (j, &(t_pol, t_atom)) in d_lits.iter().enumerate() {
                if !used[j] && t_pol == pol {
                    let mark = subst.len();
                    let ok = self.match_atom_any(pat, t_atom, subst);
                    subst.truncate(mark);
                    if ok {
                        return true;
                    }
                }
            }
            return false;
        }
        let p_node = self.get(pat);
        for (j, &(t_pol, t_atom)) in d_lits.iter().enumerate() {
            if used[j] || t_pol != pol {
                continue;
            }
            let mark = subst.len();
            let t_node = self.get(t_atom);
            if p_node.tag == TAG_EQ && t_node.tag == TAG_EQ {
                if self.match_pattern(p_node.left, t_node.left, subst, MATCH_EQ_FLIP_DEPTH)
                    && self.match_pattern(p_node.right, t_node.right, subst, MATCH_EQ_FLIP_DEPTH)
                {
                    used[j] = true;
                    if self.subsumes_rec(c_lits, idx + 1, d_lits, used, subst) {
                        return true;
                    }
                    used[j] = false;
                }
                subst.truncate(mark);
                if p_node.left != p_node.right && t_node.left != t_node.right {
                    if self.match_pattern(p_node.left, t_node.right, subst, MATCH_EQ_FLIP_DEPTH)
                        && self.match_pattern(
                            p_node.right,
                            t_node.left,
                            subst,
                            MATCH_EQ_FLIP_DEPTH,
                        )
                    {
                        used[j] = true;
                        if self.subsumes_rec(c_lits, idx + 1, d_lits, used, subst) {
                            return true;
                        }
                        used[j] = false;
                    }
                    subst.truncate(mark);
                }
            } else {
                if self.match_pattern(pat, t_atom, subst, MATCH_EQ_FLIP_DEPTH) {
                    used[j] = true;
                    if self.subsumes_rec(c_lits, idx + 1, d_lits, used, subst) {
                        return true;
                    }
                    used[j] = false;
                }
                subst.truncate(mark);
            }
        }
        false
    }

    fn match_atom_any(&self, pat: u32, target: u32, subst: &mut Vec<(u32, u32)>) -> bool {
        let p = self.get(pat);
        let t = self.get(target);
        if p.tag == TAG_EQ && t.tag == TAG_EQ {
            let mark = subst.len();
            if self.match_pattern(p.left, t.left, subst, MATCH_EQ_FLIP_DEPTH)
                && self.match_pattern(p.right, t.right, subst, MATCH_EQ_FLIP_DEPTH)
            {
                return true;
            }
            subst.truncate(mark);
            if p.left == p.right || t.left == t.right {
                return false;
            }
            if self.match_pattern(p.left, t.right, subst, MATCH_EQ_FLIP_DEPTH)
                && self.match_pattern(p.right, t.left, subst, MATCH_EQ_FLIP_DEPTH)
            {
                return true;
            }
            subst.truncate(mark);
            false
        } else {
            self.match_pattern(pat, target, subst, MATCH_EQ_FLIP_DEPTH)
        }
    }

    // -----------------------------------------------------------------------
    // Subterm replacement (100% iterative mirror of ProofChecker.replace_subterm/4)
    // -----------------------------------------------------------------------

    pub fn replace_subterm(&mut self, root: u32, root_from: u32, root_to: u32) -> u32 {
        if root_from == root_to {
            return root;
        }
        if root == root_from {
            return root_to;
        }
        enum Frame {
            Eval(u32, u32, u32),
            Finish1(u32, u8, u16, u32, u32, u32),
            Finish2(u32, u8, u32, u32, u32, u32),
        }
        let mut memo: FxHashMap<(u32, u32, u32), u32> = FxHashMap::default();
        let mut stack: Vec<Frame> = vec![Frame::Eval(root, root_from, root_to)];
        let mut vals: Vec<u32> = Vec::with_capacity(64);

        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Eval(term_id, from_id, to_id) => {
                    if term_id == from_id {
                        vals.push(to_id);
                        continue;
                    }
                    let n = self.get(term_id);
                    if !matches!(n.tag, TAG_APP | TAG_EQ | TAG_OR | TAG_NOT | TAG_LAM) {
                        vals.push(term_id);
                        continue;
                    }
                    if let Some(&cached) = memo.get(&(term_id, from_id, to_id)) {
                        vals.push(cached);
                        continue;
                    }
                    match n.tag {
                        TAG_APP | TAG_EQ | TAG_OR => {
                            stack.push(Frame::Finish2(
                                term_id, n.tag, n.left, n.right, from_id, to_id,
                            ));
                            stack.push(Frame::Eval(n.right, from_id, to_id));
                            stack.push(Frame::Eval(n.left, from_id, to_id));
                        }
                        TAG_NOT => {
                            stack.push(Frame::Finish1(
                                term_id, TAG_NOT, 0, n.left, from_id, to_id,
                            ));
                            stack.push(Frame::Eval(n.left, from_id, to_id));
                        }
                        TAG_LAM => {
                            let from_s = self.shift(from_id, 1, 0);
                            let to_s = self.shift(to_id, 1, 0);
                            stack.push(Frame::Finish1(
                                term_id,
                                TAG_LAM,
                                n.left as u16,
                                n.right,
                                from_id,
                                to_id,
                            ));
                            stack.push(Frame::Eval(n.right, from_s, to_s));
                        }
                        _ => vals.push(term_id),
                    }
                }
                Frame::Finish1(orig, tag, aux, orig_child, from_id, to_id) => {
                    let c2 = vals.pop().unwrap();
                    let res = if c2 == orig_child {
                        orig
                    } else {
                        self.rebuild1(tag, aux, c2)
                    };
                    memo.insert((orig, from_id, to_id), res);
                    vals.push(res);
                }
                Frame::Finish2(orig, tag, orig_l, orig_r, from_id, to_id) => {
                    let r2 = vals.pop().unwrap();
                    let l2 = vals.pop().unwrap();
                    let res = if l2 == orig_l && r2 == orig_r {
                        orig
                    } else {
                        self.rebuild2(tag, l2, r2)
                    };
                    memo.insert((orig, from_id, to_id), res);
                    vals.push(res);
                }
            }
        }
        vals.pop().unwrap()
    }

    // -----------------------------------------------------------------------
    // Single-pass atom_subterms_and_flex (100% iterative)
    // -----------------------------------------------------------------------

    #[inline]
    fn is_flex(&self, term_id: u32) -> bool {
        let head = self.spine_head(term_id);
        self.get(head).tag == TAG_FVAR
    }

    pub fn atom_subterms_and_flex(
        &self,
        atom_id: u32,
        green: bool,
        paramod_flex: bool,
        with_fp: bool,
    ) -> (Vec<(u32, u16, Option<[u32; 8]>)>, u32) {
        let check_loose = self.has_loose_bvar(atom_id, 0);
        if !green {
            let mut subs = Vec::new();
            let mut skipped = 0u32;
            let mut seen: FxHashSet<u32> = FxHashSet::default();
            let mut stack = vec![(atom_id, check_loose)];
            while let Some((term_id, cl)) = stack.pop() {
                if !seen.insert(term_id) {
                    continue;
                }
                let n = self.get(term_id);
                let loose = cl && self.has_loose_bvar(term_id, 0);
                if n.tag != TAG_BVAR && n.tag != TAG_FVAR && !loose {
                    if paramod_flex || !self.is_flex(term_id) {
                        let fp = if with_fp {
                            Some(self.fingerprint(term_id))
                        } else {
                            None
                        };
                        subs.push((term_id, n.type_id, fp));
                    } else {
                        skipped += 1;
                    }
                }
                match n.tag {
                    TAG_NOT => stack.push((n.left, loose)),
                    TAG_APP | TAG_EQ | TAG_OR => {
                        stack.push((n.right, loose));
                        stack.push((n.left, loose));
                    }
                    TAG_LAM => stack.push((n.right, true)),
                    _ => {}
                }
            }
            (subs, skipped)
        } else {
            let mut green_ids = Vec::new();
            let mut seen: FxHashSet<u32> = FxHashSet::default();
            let mut stack = vec![(atom_id, check_loose)];
            while let Some((term_id, cl)) = stack.pop() {
                if !seen.insert(term_id) {
                    continue;
                }
                let n = self.get(term_id);
                let loose = cl && self.has_loose_bvar(term_id, 0);
                if n.tag != TAG_FVAR && n.tag != TAG_BVAR && !loose {
                    green_ids.push(term_id);
                }
                match n.tag {
                    TAG_EQ | TAG_OR => {
                        stack.push((n.right, loose));
                        stack.push((n.left, loose));
                    }
                    TAG_NOT => stack.push((n.left, loose)),
                    TAG_FORALL | TAG_LAM | TAG_FVAR => {}
                    TAG_APP => {
                        let mut args = Vec::with_capacity(4);
                        let mut cur = term_id;
                        loop {
                            let cn = self.get(cur);
                            if cn.tag == TAG_APP {
                                args.push(cn.right);
                                cur = cn.left;
                            } else {
                                break;
                            }
                        }
                        if self.get(cur).tag != TAG_FVAR {
                            // `args` is rightmost first, so pushing in order pops leftmost first.
                            for &arg in &args {
                                stack.push((arg, loose));
                            }
                        }
                    }
                    _ => {}
                }
            }
            let mut subs = Vec::with_capacity(green_ids.len());
            for &term_id in green_ids.iter().rev() {
                if paramod_flex || !self.is_flex(term_id) {
                    let fp = if with_fp {
                        Some(self.fingerprint(term_id))
                    } else {
                        None
                    };
                    subs.push((term_id, self.get(term_id).type_id, fp));
                }
            }
            let skipped = if paramod_flex {
                0
            } else {
                let mut all_subs: FxHashSet<u32> = FxHashSet::default();
                let mut seen2: FxHashSet<u32> = FxHashSet::default();
                let mut st2 = vec![(atom_id, check_loose)];
                while let Some((tid, cl)) = st2.pop() {
                    if !seen2.insert(tid) {
                        continue;
                    }
                    let n = self.get(tid);
                    let loose = cl && self.has_loose_bvar(tid, 0);
                    if n.tag != TAG_BVAR && n.tag != TAG_FVAR && !loose {
                        all_subs.insert(tid);
                    }
                    match n.tag {
                        TAG_NOT => st2.push((n.left, loose)),
                        TAG_APP | TAG_EQ | TAG_OR => {
                            st2.push((n.right, loose));
                            st2.push((n.left, loose));
                        }
                        TAG_LAM => st2.push((n.right, true)),
                        _ => {}
                    }
                }
                all_subs.into_iter().filter(|&id| self.is_flex(id)).count() as u32
            };
            (subs, skipped)
        }
    }

    // -----------------------------------------------------------------------
    // Canonical clause signature (100% iterative pre-order)
    // -----------------------------------------------------------------------

    pub fn canonical_clause_sig(&self, lits: &[(bool, u32)]) -> Vec<(bool, Vec<u8>)> {
        match lits.len() {
            0 => Vec::new(),
            1 => {
                let (is_pos, id) = lits[0];
                let n = self.get(id);
                if (n.flags & FLAG_HAS_FVAR) == 0 {
                    let mut buf = Vec::with_capacity(5);
                    buf.push(0);
                    buf.extend_from_slice(&id.to_be_bytes());
                    vec![(is_pos, buf)]
                } else {
                    let mut vars: FxHashMap<u32, u32> = FxHashMap::default();
                    let mut buf = Vec::with_capacity(32);
                    self.sig_bytes_iter(id, &mut vars, &mut buf);
                    vec![(is_pos, buf)]
                }
            }
            _ => {
                let all_ground = lits
                    .iter()
                    .all(|&(_, id)| (self.get(id).flags & FLAG_HAS_FVAR) == 0);
                if all_ground {
                    let mut out: Vec<(bool, Vec<u8>)> = lits
                        .iter()
                        .map(|&(is_pos, id)| {
                            let mut buf = Vec::with_capacity(5);
                            buf.push(0);
                            buf.extend_from_slice(&id.to_be_bytes());
                            (is_pos, buf)
                        })
                        .collect();
                    out.sort_unstable();
                    out
                } else {
                    let mut entries: Vec<((bool, Vec<u8>), Option<(bool, u32)>)> = lits
                        .iter()
                        .map(|&(is_pos, id)| {
                            let n = self.get(id);
                            if (n.flags & FLAG_HAS_FVAR) == 0 {
                                let mut buf = Vec::with_capacity(5);
                                buf.push(0);
                                buf.extend_from_slice(&id.to_be_bytes());
                                ((is_pos, buf), None)
                            } else {
                                let mut blind = Vec::with_capacity(32);
                                self.sig_bytes_blind_iter(id, &mut blind);
                                ((is_pos, blind), Some((is_pos, id)))
                            }
                        })
                        .collect();
                    entries.sort_by(|a, b| a.0.cmp(&b.0));
                    let mut vars: FxHashMap<u32, u32> = FxHashMap::default();
                    let mut out = Vec::with_capacity(entries.len());
                    for (key, maybe_fvar) in entries {
                        match maybe_fvar {
                            None => out.push(key),
                            Some((is_pos, id)) => {
                                let mut buf = Vec::with_capacity(32);
                                self.sig_bytes_iter(id, &mut vars, &mut buf);
                                out.push((is_pos, buf));
                            }
                        }
                    }
                    out
                }
            }
        }
    }

    fn sig_bytes_blind_iter(&self, root: u32, out: &mut Vec<u8>) {
        let mut stack = vec![root];
        while let Some(term_id) = stack.pop() {
            let n = self.get(term_id);
            if (n.flags & FLAG_HAS_FVAR) == 0 {
                out.push(0);
                out.extend_from_slice(&term_id.to_be_bytes());
                continue;
            }
            match n.tag {
                TAG_FVAR => {
                    out.push(TAG_FVAR);
                    out.extend_from_slice(&n.type_id.to_be_bytes());
                }
                TAG_NOT => {
                    out.push(TAG_NOT);
                    stack.push(n.left);
                }
                TAG_LAM | TAG_FORALL => {
                    out.push(n.tag);
                    out.extend_from_slice(&(n.left as u16).to_be_bytes());
                    stack.push(n.right);
                }
                TAG_APP | TAG_EQ | TAG_OR => {
                    out.push(n.tag);
                    stack.push(n.right);
                    stack.push(n.left);
                }
                _ => {
                    out.push(n.tag);
                    out.extend_from_slice(&n.left.to_be_bytes());
                }
            }
        }
    }

    fn sig_bytes_iter(&self, root: u32, vars: &mut FxHashMap<u32, u32>, out: &mut Vec<u8>) {
        let mut stack = vec![root];
        while let Some(term_id) = stack.pop() {
            let n = self.get(term_id);
            if (n.flags & FLAG_HAS_FVAR) == 0 {
                out.push(0);
                out.extend_from_slice(&term_id.to_be_bytes());
                continue;
            }
            match n.tag {
                TAG_FVAR => {
                    let next_id = vars.len() as u32;
                    let num = *vars.entry(n.left).or_insert(next_id);
                    out.push(TAG_FVAR);
                    out.extend_from_slice(&n.type_id.to_be_bytes());
                    out.extend_from_slice(&num.to_be_bytes());
                }
                TAG_NOT => {
                    out.push(TAG_NOT);
                    stack.push(n.left);
                }
                TAG_LAM | TAG_FORALL => {
                    out.push(n.tag);
                    out.extend_from_slice(&(n.left as u16).to_be_bytes());
                    stack.push(n.right);
                }
                TAG_APP | TAG_EQ | TAG_OR => {
                    out.push(n.tag);
                    stack.push(n.right);
                    stack.push(n.left);
                }
                _ => {
                    out.push(n.tag);
                    out.extend_from_slice(&n.left.to_be_bytes());
                }
            }
        }
    }
}

pub enum FoResult {
    Ok(Vec<(u32, u32)>),
    Fail,
    Fallback,
}

enum BindRes {
    Ok,
    Fail,
    Fallback,
}

enum OccRes {
    Ok,
    Fail,
    Fallback,
}

// ---------------------------------------------------------------------------
// Term encoding/decoding helpers for Rustler NIFs
// ---------------------------------------------------------------------------

fn decode_type_def(term: Term) -> NifResult<TypeDef> {
    if let Ok(a) = term.decode::<Atom>() {
        if a == atoms::o() {
            return Ok(TypeDef::O);
        }
        if a == atoms::i() {
            return Ok(TypeDef::I);
        }
        return Err(rustler::Error::Term(Box::new(atoms::err_invalid_type())));
    }
    if let Ok(elems) = get_tuple(term) {
        if elems.len() == 2 {
            if let Ok(tag) = elems[0].decode::<Atom>() {
                if tag == atoms::base() {
                    let name: String = elems[1].decode()?;
                    return Ok(TypeDef::Base(name));
                }
            }
        } else if elems.len() == 3 {
            if let Ok(tag) = elems[0].decode::<Atom>() {
                if tag == atoms::arrow() {
                    let d: u16 = elems[1].decode()?;
                    let c: u16 = elems[2].decode()?;
                    return Ok(TypeDef::Arrow(d, c));
                }
            }
        }
    }
    Err(rustler::Error::Term(Box::new(atoms::err_invalid_type())))
}

fn intern_type_term(arena: &mut NativeArena, term: Term) -> NifResult<u16> {
    if let Ok(id) = term.decode::<u16>() {
        return Ok(id);
    }
    if let Ok(a) = term.decode::<Atom>() {
        if a == atoms::o() {
            return Ok(TY_O);
        }
        if a == atoms::i() {
            return Ok(TY_I);
        }
        return Err(rustler::Error::Term(Box::new(atoms::err_invalid_type())));
    }
    if let Ok(elems) = get_tuple(term) {
        if elems.len() == 2 {
            if let Ok(tag) = elems[0].decode::<Atom>() {
                if tag == atoms::base() {
                    let name: String = elems[1].decode()?;
                    return Ok(arena.intern_type_def(TypeDef::Base(name)));
                }
            }
        } else if elems.len() == 3 {
            if let Ok(tag) = elems[0].decode::<Atom>() {
                if tag == atoms::arrow() {
                    let dom_id = intern_type_term(arena, elems[1])?;
                    let cod_id = intern_type_term(arena, elems[2])?;
                    return Ok(arena.intern_type_def(TypeDef::Arrow(dom_id, cod_id)));
                }
            }
        }
    }
    Err(rustler::Error::Term(Box::new(atoms::err_invalid_type())))
}

fn encode_type_def<'a>(env: Env<'a>, td: &TypeDef) -> Term<'a> {
    match td {
        TypeDef::O => atoms::o().encode(env),
        TypeDef::I => atoms::i().encode(env),
        TypeDef::Base(name) => (atoms::base(), name.as_str()).encode(env),
        TypeDef::Arrow(d, c) => (atoms::arrow(), *d, *c).encode(env),
    }
}

fn decode_u32_map(term: Term) -> NifResult<FxHashMap<u32, u32>> {
    let mut map: FxHashMap<u32, u32> = FxHashMap::default();
    let iter = MapIterator::new(term).ok_or(rustler::Error::BadArg)?;
    for (k, v) in iter {
        map.insert(k.decode::<u32>()?, v.decode::<u32>()?);
    }
    Ok(map)
}

fn decode_u32_pairs(term: Term) -> NifResult<Vec<(u32, u32)>> {
    let mut out = Vec::new();
    let iter = MapIterator::new(term).ok_or(rustler::Error::BadArg)?;
    for (k, v) in iter {
        out.push((k.decode::<u32>()?, v.decode::<u32>()?));
    }
    Ok(out)
}

pub(crate) fn encode_u32_map<'a>(env: Env<'a>, pairs: &[(u32, u32)]) -> NifResult<Term<'a>> {
    let keys: Vec<Term<'a>> = pairs.iter().map(|&(k, _)| k.encode(env)).collect();
    let vals: Vec<Term<'a>> = pairs.iter().map(|&(_, v)| v.encode(env)).collect();
    Term::map_from_arrays(env, &keys, &vals)
}

fn decode_lits(lits_term: Vec<(Atom, u32)>) -> Vec<(bool, u32)> {
    lits_term
        .into_iter()
        .map(|(pol, id)| (pol == atoms::pos(), id))
        .collect()
}

// ---------------------------------------------------------------------------
// Exported Rustler NIFs
// ---------------------------------------------------------------------------

#[rustler::nif]
pub fn nif_arena_from_elixir(
    nodes_bin: Binary,
    types_terms: Vec<Term>,
    symbols: Vec<String>,
) -> NifResult<ResourceArc<NativeArenaResource>> {
    let mut types = Vec::with_capacity(types_terms.len());
    for t in types_terms {
        types.push(decode_type_def(t)?);
    }
    let arena = NativeArena::from_parts(nodes_bin.as_slice(), types, symbols)
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_invalid_arena())))?;
    Ok(ResourceArc::new(NativeArenaResource {
        inner: Mutex::new(arena),
    }))
}

#[rustler::nif]
pub fn nif_arena_to_elixir<'a>(
    env: Env<'a>,
    res: ResourceArc<NativeArenaResource>,
) -> NifResult<Term<'a>> {
    let guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    let mut bin = OwnedBinary::new(guard.nodes.len() * NODE_BYTES)
        .ok_or_else(|| rustler::Error::Term(Box::new(atoms::err_invalid_arena())))?;
    let slice = bin.as_mut_slice();
    for (idx, n) in guard.nodes.iter().enumerate() {
        let off = idx * NODE_BYTES;
        slice[off] = n.tag;
        slice[off + 1] = n.flags;
        let ty = n.type_id.to_be_bytes();
        slice[off + 2] = ty[0];
        slice[off + 3] = ty[1];
        let l = n.left.to_be_bytes();
        slice[off + 4..off + 8].copy_from_slice(&l);
        let r = n.right.to_be_bytes();
        slice[off + 8..off + 12].copy_from_slice(&r);
    }
    let types_enc: Vec<Term<'a>> = guard
        .types
        .iter()
        .map(|td| encode_type_def(env, td))
        .collect();
    let syms_enc: Vec<&str> = guard.symbols[1..].iter().map(|s| s.as_str()).collect();
    Ok((bin.release(env), types_enc, syms_enc).encode(env))
}

#[rustler::nif]
pub fn nif_arena_node_count(res: ResourceArc<NativeArenaResource>) -> NifResult<u32> {
    let guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    Ok(guard.nodes.len() as u32)
}

#[rustler::nif]
pub fn nif_arena_sync_meta<'a>(
    env: Env<'a>,
    res: ResourceArc<NativeArenaResource>,
    known_types: usize,
    known_syms: usize,
) -> NifResult<Term<'a>> {
    let guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    if guard.types.len() <= known_types && guard.symbols.len() <= known_syms {
        return Ok(atoms::ok().encode(env));
    }
    let new_types: Vec<(u16, Term<'a>)> = if guard.types.len() > known_types {
        guard.types[known_types..]
            .iter()
            .enumerate()
            .map(|(off, td)| ((known_types + off) as u16, encode_type_def(env, td)))
            .collect()
    } else {
        Vec::new()
    };
    let start_sym = known_syms.max(1);
    let new_syms: Vec<(u32, &str)> = if guard.symbols.len() > start_sym {
        guard.symbols[start_sym..]
            .iter()
            .enumerate()
            .map(|(off, s)| ((start_sym + off) as u32, s.as_str()))
            .collect()
    } else {
        Vec::new()
    };
    Ok((atoms::sync(), new_types, new_syms).encode(env))
}

#[rustler::nif]
pub fn nif_arena_get_node(
    res: ResourceArc<NativeArenaResource>,
    id: u32,
) -> NifResult<(u8, u8, u16, u32, u32)> {
    let guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    let n = *guard
        .nodes
        .get(id as usize)
        .ok_or_else(|| rustler::Error::Term(Box::new(atoms::err_invalid_node())))?;
    Ok((n.tag, n.flags, n.type_id, n.left, n.right))
}

#[rustler::nif]
pub fn nif_arena_intern_type(
    res: ResourceArc<NativeArenaResource>,
    ty_term: Term,
) -> NifResult<u16> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    intern_type_term(&mut guard, ty_term)
}

#[rustler::nif]
pub fn nif_arena_type_def<'a>(
    env: Env<'a>,
    res: ResourceArc<NativeArenaResource>,
    ty_id: u16,
) -> NifResult<Term<'a>> {
    let guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    match guard.types.get(ty_id as usize) {
        Some(td) => Ok(encode_type_def(env, td)),
        None => Err(rustler::Error::Term(Box::new(atoms::err_invalid_type()))),
    }
}

#[rustler::nif]
pub fn nif_arena_intern_symbol(
    res: ResourceArc<NativeArenaResource>,
    name: String,
) -> NifResult<u32> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    Ok(guard.intern_symbol(&name))
}

#[rustler::nif]
pub fn nif_arena_symbol_name(
    res: ResourceArc<NativeArenaResource>,
    sym_id: u32,
) -> NifResult<Option<String>> {
    let guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    if sym_id == 0 {
        return Ok(None);
    }
    Ok(guard.symbols.get(sym_id as usize).cloned())
}

#[rustler::nif]
pub fn nif_arena_intern_node(
    res: ResourceArc<NativeArenaResource>,
    tag: u8,
    flags: u8,
    type_id: u16,
    left: u32,
    right: u32,
) -> NifResult<u32> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    Ok(guard.intern_node(ArenaNode {
        tag,
        flags,
        type_id,
        left,
        right,
    }))
}

#[rustler::nif]
pub fn nif_arena_lookup_const(
    res: ResourceArc<NativeArenaResource>,
    name: String,
    ty_term: Term,
) -> NifResult<Option<u32>> {
    let guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    let ty_id = if let Ok(id) = ty_term.decode::<u16>() {
        id
    } else if let Ok(td) = decode_type_def(ty_term) {
        match guard.type_index.get(&td) {
            Some(&id) => id,
            None => return Ok(None),
        }
    } else {
        return Ok(None);
    };
    let sym_id = match guard.symbol_index.get(&name) {
        Some(&id) => id,
        None => return Ok(None),
    };
    let node = ArenaNode {
        tag: TAG_CONST,
        flags: 0,
        type_id: ty_id,
        left: sym_id,
        right: 0,
    };
    Ok(guard.node_index.get(&node).copied())
}

#[rustler::nif]
pub fn nif_arena_mk_const(
    res: ResourceArc<NativeArenaResource>,
    name: String,
    ty_term: Term,
) -> NifResult<u32> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    let ty_id = intern_type_term(&mut guard, ty_term)?;
    Ok(guard.mk_const(&name, ty_id))
}

#[rustler::nif]
pub fn nif_arena_mk_bvar(
    res: ResourceArc<NativeArenaResource>,
    idx: u32,
    ty_term: Term,
) -> NifResult<u32> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    let ty_id = intern_type_term(&mut guard, ty_term)?;
    Ok(guard.mk_bvar(idx, ty_id))
}

#[rustler::nif]
pub fn nif_arena_mk_fvar(
    res: ResourceArc<NativeArenaResource>,
    var_id: u32,
    ty_term: Term,
) -> NifResult<u32> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    let ty_id = intern_type_term(&mut guard, ty_term)?;
    Ok(guard.mk_fvar(var_id, ty_id))
}

#[rustler::nif]
pub fn nif_arena_mk_app(
    res: ResourceArc<NativeArenaResource>,
    fun_id: u32,
    arg_id: u32,
) -> NifResult<u32> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    guard
        .mk_app(fun_id, arg_id)
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_type_mismatch())))
}

#[rustler::nif]
pub fn nif_arena_mk_lam(
    res: ResourceArc<NativeArenaResource>,
    var_ty_term: Term,
    body_id: u32,
) -> NifResult<u32> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    let dom_id = intern_type_term(&mut guard, var_ty_term)?;
    Ok(guard.mk_lam(dom_id, body_id))
}

#[rustler::nif]
pub fn nif_arena_mk_eq(
    res: ResourceArc<NativeArenaResource>,
    lhs_id: u32,
    rhs_id: u32,
) -> NifResult<u32> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    guard
        .mk_eq(lhs_id, rhs_id)
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_type_mismatch())))
}

#[rustler::nif]
pub fn nif_arena_mk_not(
    res: ResourceArc<NativeArenaResource>,
    arg_id: u32,
) -> NifResult<u32> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    guard
        .mk_not(arg_id)
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_type_mismatch())))
}

#[rustler::nif]
pub fn nif_arena_mk_or(
    res: ResourceArc<NativeArenaResource>,
    lhs_id: u32,
    rhs_id: u32,
) -> NifResult<u32> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    guard
        .mk_or(lhs_id, rhs_id)
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_type_mismatch())))
}

#[rustler::nif]
pub fn nif_arena_mk_forall(
    res: ResourceArc<NativeArenaResource>,
    var_ty_term: Term,
    body_id: u32,
) -> NifResult<u32> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    let dom_id = intern_type_term(&mut guard, var_ty_term)?;
    guard
        .mk_forall(dom_id, body_id)
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_type_mismatch())))
}

#[rustler::nif]
pub fn nif_arena_mk_comb(
    res: ResourceArc<NativeArenaResource>,
    comb_id: u32,
    ty_term: Term,
) -> NifResult<u32> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    let ty_id = intern_type_term(&mut guard, ty_term)?;
    Ok(guard.mk_comb(comb_id, ty_id))
}

#[rustler::nif]
pub fn nif_arena_shift(
    res: ResourceArc<NativeArenaResource>,
    term_id: u32,
    delta: i32,
    cutoff: u32,
) -> NifResult<u32> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    Ok(guard.shift(term_id, delta, cutoff))
}

#[rustler::nif]
pub fn nif_arena_subst_bvar(
    res: ResourceArc<NativeArenaResource>,
    body_id: u32,
    bvar_idx: u32,
    replacement_id: u32,
) -> NifResult<u32> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    Ok(guard.subst_bvar(body_id, bvar_idx, replacement_id))
}

#[rustler::nif]
pub fn nif_arena_beta_eta_norm(
    env: Env,
    res: ResourceArc<NativeArenaResource>,
    term_id: u32,
) -> NifResult<u32> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    let out = guard.beta_eta_norm(term_id);
    rustler::schedule::consume_timeslice(env, 1);
    Ok(out)
}

#[rustler::nif]
pub fn nif_arena_occurs_bvar(
    res: ResourceArc<NativeArenaResource>,
    term_id: u32,
    target_idx: u32,
) -> NifResult<bool> {
    let guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    Ok(guard.occurs_bvar(term_id, target_idx))
}

#[rustler::nif]
pub fn nif_arena_has_loose_bvar(
    res: ResourceArc<NativeArenaResource>,
    term_id: u32,
    depth: u32,
) -> NifResult<bool> {
    let guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    Ok(guard.has_loose_bvar(term_id, depth))
}

#[rustler::nif]
pub fn nif_arena_free_vars(
    res: ResourceArc<NativeArenaResource>,
    term_id: u32,
) -> NifResult<Vec<(u32, u16)>> {
    let guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    Ok(guard.free_vars(term_id))
}

#[rustler::nif]
pub fn nif_arena_fvar_ids(
    res: ResourceArc<NativeArenaResource>,
    term_id: u32,
) -> NifResult<Vec<u32>> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    let m = guard.ensure_kbo_meta(term_id);
    Ok(m.vars.iter().map(|&(v, _)| v).collect())
}

#[rustler::nif]
pub fn nif_arena_occurs_fvar(
    res: ResourceArc<NativeArenaResource>,
    term_id: u32,
    target_fvar: u32,
    subst_term: Term,
) -> NifResult<bool> {
    let subst = decode_u32_map(subst_term)?;
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    Ok(guard.occurs_fvar(term_id, target_fvar, &subst))
}

#[rustler::nif]
pub fn nif_arena_subst_fvar(
    env: Env,
    res: ResourceArc<NativeArenaResource>,
    term_id: u32,
    subst_term: Term,
) -> NifResult<u32> {
    let subst = decode_u32_map(subst_term)?;
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    let out = guard.subst_fvar(term_id, &subst);
    rustler::schedule::consume_timeslice(env, 1);
    Ok(out)
}

#[rustler::nif]
pub fn nif_arena_subst_idempotent(
    res: ResourceArc<NativeArenaResource>,
    subst_term: Term,
) -> NifResult<bool> {
    let subst = decode_u32_map(subst_term)?;
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    Ok(guard.subst_idempotent(&subst))
}

#[rustler::nif]
pub fn nif_arena_match_pattern<'a>(
    env: Env<'a>,
    res: ResourceArc<NativeArenaResource>,
    pat_id: u32,
    target_id: u32,
    subst_term: Term<'a>,
) -> NifResult<Term<'a>> {
    let mut subst = decode_u32_pairs(subst_term)?;
    let guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    if guard.match_pattern(pat_id, target_id, &mut subst, MATCH_EQ_FLIP_DEPTH) {
        let map = encode_u32_map(env, &subst)?;
        Ok((atoms::ok(), map).encode(env))
    } else {
        Ok(atoms::error().encode(env))
    }
}

#[rustler::nif]
pub fn nif_arena_match_exact<'a>(
    env: Env<'a>,
    res: ResourceArc<NativeArenaResource>,
    pat_id: u32,
    target_id: u32,
    subst_term: Term<'a>,
) -> NifResult<Term<'a>> {
    let mut subst = decode_u32_pairs(subst_term)?;
    let guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    if guard.match_exact(pat_id, target_id, &mut subst) {
        let map = encode_u32_map(env, &subst)?;
        Ok((atoms::ok(), map).encode(env))
    } else {
        Ok(atoms::error().encode(env))
    }
}

#[rustler::nif]
pub fn nif_arena_term_weight_and_vars<'a>(
    env: Env<'a>,
    res: ResourceArc<NativeArenaResource>,
    term_id: u32,
) -> NifResult<Term<'a>> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    let m = guard.ensure_kbo_meta(term_id);
    let weight = m.weight;
    let keys: Vec<Term<'a>> = m.vars.iter().map(|&(k, _)| k.encode(env)).collect();
    let vals: Vec<Term<'a>> = m.vars.iter().map(|&(_, v)| v.encode(env)).collect();
    let map = Term::map_from_arrays(env, &keys, &vals)?;
    Ok((weight, map).encode(env))
}

#[rustler::nif]
pub fn nif_arena_kbo_compare(
    res: ResourceArc<NativeArenaResource>,
    s_id: u32,
    t_id: u32,
) -> NifResult<Atom> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    Ok(match guard.kbo_compare(s_id, t_id) {
        KboOrd::Gt => atoms::gt(),
        KboOrd::Lt => atoms::lt(),
        KboOrd::Eq => atoms::eq(),
        KboOrd::Inc => atoms::inc(),
    })
}

#[rustler::nif]
pub fn nif_arena_tree_size_exceeds(
    res: ResourceArc<NativeArenaResource>,
    term_id: u32,
    limit: u32,
) -> NifResult<bool> {
    let guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    Ok(guard.tree_size_exceeds(term_id, limit))
}

#[rustler::nif]
pub fn nif_arena_feature_vector(
    res: ResourceArc<NativeArenaResource>,
    term_id: u32,
) -> NifResult<Vec<u32>> {
    let guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    Ok(guard.feature_vector(term_id).to_vec())
}

#[rustler::nif]
pub fn nif_arena_clause_fv<'a>(
    env: Env<'a>,
    res: ResourceArc<NativeArenaResource>,
    lits: Vec<(Atom, u32)>,
) -> NifResult<Term<'a>> {
    let decoded = decode_lits(lits);
    let guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    let fv = guard.clause_fv(&decoded);
    let terms: [Term<'a>; 16] = [
        fv[0].encode(env),
        fv[1].encode(env),
        fv[2].encode(env),
        fv[3].encode(env),
        fv[4].encode(env),
        fv[5].encode(env),
        fv[6].encode(env),
        fv[7].encode(env),
        fv[8].encode(env),
        fv[9].encode(env),
        fv[10].encode(env),
        fv[11].encode(env),
        fv[12].encode(env),
        fv[13].encode(env),
        fv[14].encode(env),
        fv[15].encode(env),
    ];
    Ok(make_tuple(env, &terms))
}

#[rustler::nif]
pub fn nif_arena_count_symbols(
    res: ResourceArc<NativeArenaResource>,
    term_id: u32,
) -> NifResult<u16> {
    let guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    Ok(guard.count_symbols(term_id))
}

#[rustler::nif]
pub fn nif_arena_redex_positions(
    res: ResourceArc<NativeArenaResource>,
    term_id: u32,
) -> NifResult<Vec<u32>> {
    let guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    Ok(guard.redex_positions(term_id))
}

#[rustler::nif]
pub fn nif_arena_fingerprint<'a>(
    env: Env<'a>,
    res: ResourceArc<NativeArenaResource>,
    term_id: u32,
) -> NifResult<Term<'a>> {
    let guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    let fp = guard.fingerprint(term_id);
    let terms: [Term<'a>; 8] = [
        fp[0].encode(env),
        fp[1].encode(env),
        fp[2].encode(env),
        fp[3].encode(env),
        fp[4].encode(env),
        fp[5].encode(env),
        fp[6].encode(env),
        fp[7].encode(env),
    ];
    Ok(make_tuple(env, &terms))
}

#[rustler::nif]
pub fn nif_arena_rename_loose<'a>(
    env: Env<'a>,
    res: ResourceArc<NativeArenaResource>,
    term_id: u32,
    renaming_term: Term<'a>,
) -> NifResult<Term<'a>> {
    let renaming = decode_u32_map(renaming_term)?;
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    match guard.rename_loose(term_id, &renaming) {
        Some(id) => Ok((atoms::ok(), id).encode(env)),
        None => Ok(atoms::error().encode(env)),
    }
}

#[rustler::nif]
pub fn nif_arena_fo_unify<'a>(
    env: Env<'a>,
    res: ResourceArc<NativeArenaResource>,
    pairs: Vec<(u32, u32)>,
) -> NifResult<Term<'a>> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    let res_term = match guard.fo_unify(&pairs) {
        FoResult::Ok(subst) => {
            let map = encode_u32_map(env, &subst)?;
            (atoms::ok(), map).encode(env)
        }
        FoResult::Fail => atoms::fail().encode(env),
        FoResult::Fallback => atoms::fallback().encode(env),
    };
    rustler::schedule::consume_timeslice(env, 1);
    Ok(res_term)
}

#[rustler::nif]
pub fn nif_arena_subsumes(
    env: Env,
    res: ResourceArc<NativeArenaResource>,
    c_lits: Vec<(Atom, u32)>,
    d_lits: Vec<(Atom, u32)>,
) -> NifResult<bool> {
    let c = decode_lits(c_lits);
    let d = decode_lits(d_lits);
    let guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    let out = guard.subsumes(&c, &d);
    rustler::schedule::consume_timeslice(env, 1);
    Ok(out)
}

#[rustler::nif]
pub fn nif_arena_replace_subterm(
    res: ResourceArc<NativeArenaResource>,
    term_id: u32,
    from_id: u32,
    to_id: u32,
) -> NifResult<u32> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    Ok(guard.replace_subterm(term_id, from_id, to_id))
}

#[rustler::nif]
pub fn nif_arena_atom_subterms_and_flex<'a>(
    env: Env<'a>,
    res: ResourceArc<NativeArenaResource>,
    atom_id: u32,
    green: bool,
    paramod_flex: bool,
    with_fp: bool,
) -> NifResult<Term<'a>> {
    let guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    let (subs, skipped) = guard.atom_subterms_and_flex(atom_id, green, paramod_flex, with_fp);
    let mut out = Vec::with_capacity(subs.len());
    let iter: Box<dyn Iterator<Item = &(u32, u16, Option<[u32; 8]>)>> = if !green {
        Box::new(subs.iter().rev())
    } else {
        Box::new(subs.iter())
    };
    for &(tid, ty, fp_opt) in iter {
        let fp_term = match fp_opt {
            Some(fp) => {
                let terms: [Term<'a>; 8] = [
                    fp[0].encode(env),
                    fp[1].encode(env),
                    fp[2].encode(env),
                    fp[3].encode(env),
                    fp[4].encode(env),
                    fp[5].encode(env),
                    fp[6].encode(env),
                    fp[7].encode(env),
                ];
                make_tuple(env, &terms)
            }
            None => rustler::types::atom::nil().encode(env),
        };
        out.push((tid, ty, fp_term).encode(env));
    }
    Ok((out, skipped).encode(env))
}

#[rustler::nif]
pub fn nif_arena_canonical_clause_sig<'a>(
    env: Env<'a>,
    res: ResourceArc<NativeArenaResource>,
    lits: Vec<(Atom, u32)>,
) -> NifResult<Term<'a>> {
    let decoded = decode_lits(lits);
    let guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    let sig = guard.canonical_clause_sig(&decoded);
    let mut out = Vec::with_capacity(sig.len());
    for (is_pos, bytes) in sig {
        let mut bin = OwnedBinary::new(bytes.len())
            .ok_or_else(|| rustler::Error::Term(Box::new(atoms::err_invalid_arena())))?;
        bin.as_mut_slice().copy_from_slice(&bytes);
        let pol = if is_pos { atoms::pos() } else { atoms::neg() };
        out.push((pol, bin.release(env)).encode(env));
    }
    Ok(out.encode(env))
}

#[rustler::nif]
pub fn nif_arena_set_conj_syms(
    res: ResourceArc<NativeArenaResource>,
    syms: Vec<u32>,
    non_conj_weight: u32,
) -> NifResult<Atom> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    guard.set_conj_syms(&syms, non_conj_weight);
    Ok(atoms::ok())
}

#[rustler::nif]
pub fn nif_arena_clause_conj_weight(
    res: ResourceArc<NativeArenaResource>,
    atom_ids: Vec<u32>,
) -> NifResult<u64> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    let mut total: u64 = 0;
    for aid in atom_ids {
        total = total.saturating_add(guard.term_conj_weight(aid) as u64);
    }
    Ok(total)
}
