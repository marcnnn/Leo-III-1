use crate::arena::{
    encode_u32_map, FoResult, FxHashMap, NativeArena, NativeArenaResource, TypeDef, FLAG_HAS_FVAR,
    TAG_APP, TAG_BVAR, TAG_EQ, TAG_FORALL, TAG_FVAR, TAG_LAM, TAG_NOT, TAG_OR, TY_O,
};
use rustler::{Encoder, Env, NifResult, ResourceArc, Term};
use std::collections::VecDeque;

mod atoms {
    rustler::atoms! {
        err_lock_poisoned,
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum RigidHead {
    Sym(u32),
    Eq(u16),
    Not,
    Or,
    Forall(u16),
}

#[derive(Clone, Debug)]
enum TermView {
    Flex(u32, Vec<u32>),
    Rigid(RigidHead, Vec<(u32, u32)>),
    Lam,
}

#[derive(Clone)]
struct Conf {
    todo: VecDeque<(u32, u32, u32)>,
    flex_rigid: VecDeque<(u32, u32, u32)>,
    flex_flex: Vec<(u32, u32, u32)>, // top of stack at back (matches Elixir head prepend)
    subst: FxHashMap<u32, u32>,
    depth: u32,
}

enum DetResult {
    Fail,
    Solved(FxHashMap<u32, u32>),
    Branch((u32, u32, u32), Conf),
    FlexFlex(Conf),
}

enum BindResult {
    Postpone,
    Fail,
    Bind(u32, u32),
}

struct UnifyCtx<'a> {
    arena: &'a mut NativeArena,
    next_fvar: u32,
    cutoffs: u32,
}

#[inline]
fn arrow_domain(arena: &NativeArena, ty: u16) -> Option<u16> {
    match arena.types.get(ty as usize) {
        Some(TypeDef::Arrow(dom, _)) => Some(*dom),
        _ => None,
    }
}

fn arrow_types(arena: &NativeArena, mut ty: u16) -> (Vec<u16>, u16) {
    let mut doms = Vec::new();
    while let Some(TypeDef::Arrow(dom, cod)) = arena.types.get(ty as usize) {
        doms.push(*dom);
        ty = *cod;
    }
    (doms, ty)
}

fn mk_arrows(arena: &mut NativeArena, doms: &[u16], mut result: u16) -> u16 {
    for &dom in doms.iter().rev() {
        result = arena.intern_type_def(TypeDef::Arrow(dom, result));
    }
    result
}

fn mk_apps(arena: &mut NativeArena, mut head: u32, args: &[u32]) -> Result<u32, ()> {
    for &arg in args {
        head = arena.mk_app(head, arg)?;
    }
    Ok(head)
}

fn mk_lams(arena: &mut NativeArena, doms: &[u16], mut body: u32) -> u32 {
    for &dom in doms.iter().rev() {
        body = arena.mk_lam(dom, body);
    }
    body
}

fn bound_args(arena: &mut NativeArena, doms: &[u16]) -> Vec<u32> {
    let n = doms.len();
    let mut out = Vec::with_capacity(n);
    for (j, &dom) in doms.iter().enumerate() {
        out.push(arena.mk_bvar((n - 1 - j) as u32, dom));
    }
    out
}

fn spine(arena: &NativeArena, mut term_id: u32) -> (u32, Vec<u32>) {
    let mut args = Vec::new();
    loop {
        let node = arena.get(term_id);
        if node.tag == TAG_APP {
            args.push(node.right);
            term_id = node.left;
        } else {
            args.reverse();
            return (term_id, args);
        }
    }
}

fn view(arena: &NativeArena, term_id: u32) -> TermView {
    let node = arena.get(term_id);
    match node.tag {
        TAG_EQ => {
            let lhs_ty = arena.get(node.left).type_id;
            TermView::Rigid(RigidHead::Eq(lhs_ty), vec![(node.left, 0), (node.right, 0)])
        }
        TAG_NOT => TermView::Rigid(RigidHead::Not, vec![(node.left, 0)]),
        TAG_OR => TermView::Rigid(RigidHead::Or, vec![(node.left, 0), (node.right, 0)]),
        TAG_FORALL => TermView::Rigid(RigidHead::Forall(node.left as u16), vec![(node.right, 1)]),
        TAG_LAM => TermView::Lam,
        _ => {
            let (head, args) = spine(arena, term_id);
            if arena.get(head).tag == TAG_FVAR {
                TermView::Flex(head, args)
            } else {
                TermView::Rigid(
                    RigidHead::Sym(head),
                    args.into_iter().map(|a| (a, 0)).collect(),
                )
            }
        }
    }
}

#[inline]
fn is_flex(arena: &NativeArena, mut term_id: u32) -> bool {
    loop {
        let node = arena.get(term_id);
        if node.tag == TAG_APP {
            term_id = node.left;
        } else {
            return node.tag == TAG_FVAR;
        }
    }
}

fn eta_body(arena: &mut NativeArena, term_id: u32) -> Result<u32, ()> {
    let node = arena.get(term_id);
    if node.tag == TAG_LAM {
        Ok(node.right)
    } else {
        let dom = arrow_domain(arena, node.type_id).ok_or(())?;
        let shifted = arena.shift(term_id, 1, 0);
        let x0 = arena.mk_bvar(0, dom);
        arena.mk_app(shifted, x0)
    }
}

#[inline]
fn instantiate(arena: &mut NativeArena, term_id: u32, subst: &FxHashMap<u32, u32>) -> u32 {
    if subst.is_empty() || (arena.get(term_id).flags & FLAG_HAS_FVAR) == 0 {
        term_id
    } else {
        arena.subst_fvar(term_id, subst)
    }
}

fn deref_head(
    arena: &mut NativeArena,
    mut term_id: u32,
    subst: &FxHashMap<u32, u32>,
) -> Result<u32, ()> {
    if subst.is_empty() {
        return Ok(term_id);
    }
    for _ in 0..256 {
        let node = arena.get(term_id);
        if (node.flags & FLAG_HAS_FVAR) == 0 {
            return Ok(term_id);
        }
        match node.tag {
            TAG_FVAR => {
                if let Some(&rep) = subst.get(&node.left) {
                    term_id = rep;
                } else {
                    return Ok(term_id);
                }
            }
            TAG_APP => {
                // Find flex head var without allocating unless bound.
                let mut cur = node.left;
                let head_var = loop {
                    let cn = arena.get(cur);
                    if cn.tag == TAG_APP {
                        cur = cn.left;
                    } else if cn.tag == TAG_FVAR {
                        break Some(cn.left);
                    } else {
                        break None;
                    }
                };
                if let Some(var) = head_var {
                    if let Some(&rep) = subst.get(&var) {
                        let (_, args) = spine(arena, term_id);
                        let ap = mk_apps(arena, rep, &args)?;
                        term_id = arena.beta_eta_norm(ap);
                        continue;
                    }
                }
                return Ok(term_id);
            }
            _ => return Ok(term_id),
        }
    }
    Ok(term_id)
}

fn pattern_indices(arena: &NativeArena, args: &[u32], k: u32) -> Option<Vec<u32>> {
    if args.is_empty() {
        return Some(Vec::new());
    }
    if k == 0 {
        return None;
    }
    let mut out = Vec::with_capacity(args.len());
    let mut seen_mask: u64 = 0;
    let mut seen_high: Vec<u32> = Vec::new();
    for &a in args {
        let node = arena.get(a);
        if node.tag != TAG_BVAR || node.left >= k {
            return None;
        }
        let idx = node.left;
        if idx < 64 {
            let bit = 1u64 << idx;
            if (seen_mask & bit) != 0 {
                return None;
            }
            seen_mask |= bit;
        } else {
            if seen_high.contains(&idx) {
                return None;
            }
            seen_high.push(idx);
        }
        out.push(idx);
    }
    Some(out)
}

// Iterative: returns true iff `target_var` occurs on a rigid path below the root of `t`.
fn rigid_occurs(arena: &NativeArena, target_var: u32, root: u32) -> bool {
    let mut stack: Vec<(u32, bool)> = vec![(root, false)]; // (term_id, match_flex_head)
    while let Some((tid, check_flex)) = stack.pop() {
        let node = arena.get(tid);
        if (node.flags & FLAG_HAS_FVAR) == 0 {
            continue;
        }
        match node.tag {
            TAG_LAM => stack.push((node.right, false)),
            TAG_EQ | TAG_OR => {
                stack.push((node.right, true));
                stack.push((node.left, true));
            }
            TAG_NOT => stack.push((node.left, true)),
            TAG_FORALL => stack.push((node.right, true)),
            TAG_FVAR => {
                if check_flex && node.left == target_var {
                    return true;
                }
            }
            TAG_APP => {
                let (head, args) = spine(arena, tid);
                let hn = arena.get(head);
                if hn.tag == TAG_FVAR {
                    if check_flex && hn.left == target_var {
                        return true;
                    }
                } else {
                    for a in args {
                        stack.push((a, true));
                    }
                }
            }
            _ => {}
        }
    }
    false
}

// Iterative: returns true iff a loose bvar not in `renaming` occurs on a rigid path of `t`.
fn rigid_bvar_escape(
    arena: &NativeArena,
    root: u32,
    renaming: &FxHashMap<u32, u32>,
) -> bool {
    let mut stack: Vec<(u32, u32)> = vec![(root, 0)];
    while let Some((tid, depth)) = stack.pop() {
        let node = arena.get(tid);
        match node.tag {
            TAG_LAM => stack.push((node.right, depth + 1)),
            TAG_FORALL => stack.push((node.right, depth + 1)),
            TAG_EQ | TAG_OR => {
                stack.push((node.right, depth));
                stack.push((node.left, depth));
            }
            TAG_NOT => stack.push((node.left, depth)),
            TAG_BVAR => {
                if node.left >= depth && !renaming.contains_key(&(node.left - depth)) {
                    return true;
                }
            }
            TAG_FVAR => {}
            TAG_APP => {
                let (head, args) = spine(arena, tid);
                let hn = arena.get(head);
                if hn.tag != TAG_FVAR {
                    if hn.tag == TAG_BVAR
                        && hn.left >= depth
                        && !renaming.contains_key(&(hn.left - depth))
                    {
                        return true;
                    }
                    for a in args {
                        stack.push((a, depth));
                    }
                }
            }
            _ => {}
        }
    }
    false
}

fn rebind(conf: &mut Conf, var: u32, binding: u32) {
    conf.subst.insert(var, binding);
    while let Some(p) = conf.flex_rigid.pop_front() {
        conf.todo.push_back(p);
    }
    while let Some(p) = conf.flex_flex.pop() {
        conf.todo.push_back(p);
    }
}

fn try_bind(
    ctx: &mut UnifyCtx<'_>,
    f: u32,
    args: &[u32],
    t0: u32,
    k: u32,
    subst: &FxHashMap<u32, u32>,
) -> BindResult {
    let var = ctx.arena.get(f).left;
    let idxs = match pattern_indices(ctx.arena, args, k) {
        Some(idxs) => idxs,
        None => return BindResult::Postpone,
    };
    let t = instantiate(ctx.arena, t0, subst);
    let empty_subst = FxHashMap::default();
    if !ctx.arena.occurs_fvar(t, var, &empty_subst) {
        let n = idxs.len() as u32;
        let mut renaming: FxHashMap<u32, u32> =
            FxHashMap::with_capacity_and_hasher(idxs.len(), Default::default());
        for (j, &idx) in idxs.iter().enumerate() {
            renaming.insert(idx, n - 1 - (j as u32));
        }
        match ctx.arena.rename_loose(t, &renaming) {
            Some(body) => {
                let arg_tys: Vec<u16> = args.iter().map(|&a| ctx.arena.get(a).type_id).collect();
                let binding = mk_lams(ctx.arena, &arg_tys, body);
                BindResult::Bind(var, binding)
            }
            None => {
                if (ctx.arena.get(t).flags & FLAG_HAS_FVAR) == 0
                    || rigid_bvar_escape(ctx.arena, t, &renaming)
                {
                    BindResult::Fail
                } else {
                    BindResult::Postpone
                }
            }
        }
    } else if rigid_occurs(ctx.arena, var, t) {
        BindResult::Fail
    } else {
        BindResult::Postpone
    }
}

fn exhaust_det(ctx: &mut UnifyCtx<'_>, mut conf: Conf) -> DetResult {
    loop {
        let (s0, t0, k) = match conf.todo.pop_front() {
            Some(p) => p,
            None => {
                if let Some(pair) = conf.flex_rigid.pop_front() {
                    return DetResult::Branch(pair, conf);
                }
                if conf.flex_flex.is_empty() {
                    return DetResult::Solved(conf.subst);
                }
                return DetResult::FlexFlex(conf);
            }
        };

        if s0 == t0 {
            continue;
        }
        let ty_s0 = ctx.arena.get(s0).type_id;
        let ty_t0 = ctx.arena.get(t0).type_id;
        if ty_s0 != ty_t0 {
            return DetResult::Fail;
        }
        let s = match deref_head(ctx.arena, s0, &conf.subst) {
            Ok(v) => v,
            Err(()) => return DetResult::Fail,
        };
        let t = match deref_head(ctx.arena, t0, &conf.subst) {
            Ok(v) => v,
            Err(()) => return DetResult::Fail,
        };
        if s == t {
            continue;
        }
        let ty_s = if s == s0 { ty_s0 } else { ctx.arena.get(s).type_id };
        let ty_t = if t == t0 { ty_t0 } else { ctx.arena.get(t).type_id };
        if ty_s != ty_t {
            return DetResult::Fail;
        }

        let vs = view(ctx.arena, s);
        let vt = view(ctx.arena, t);

        if arrow_domain(ctx.arena, ty_s).is_some()
            && !(matches!(vs, TermView::Rigid(_, _)) && matches!(vt, TermView::Rigid(_, _)))
        {
            let s1 = match eta_body(ctx.arena, s) {
                Ok(v) => v,
                Err(()) => return DetResult::Fail,
            };
            let t1 = match eta_body(ctx.arena, t) {
                Ok(v) => v,
                Err(()) => return DetResult::Fail,
            };
            conf.todo.push_front((s1, t1, k + 1));
            continue;
        }

        match (vs, vt) {
            (TermView::Rigid(hs, cs), TermView::Rigid(ht, ds)) => {
                if hs == ht && cs.len() == ds.len() {
                    // Prepend in reverse so cs[0], ds[0] is at front of todo.
                    for (&(c, sh_c), &(d, sh_d)) in cs.iter().zip(ds.iter()).rev() {
                        if sh_c != sh_d {
                            return DetResult::Fail;
                        }
                        conf.todo.push_front((c, d, k + sh_c));
                    }
                } else {
                    return DetResult::Fail;
                }
            }
            (TermView::Flex(f, as_), TermView::Flex(g, bs)) => {
                match try_bind(ctx, f, &as_, t, k, &conf.subst) {
                    BindResult::Bind(var, b) => rebind(&mut conf, var, b),
                    BindResult::Fail => return DetResult::Fail,
                    BindResult::Postpone => match try_bind(ctx, g, &bs, s, k, &conf.subst) {
                        BindResult::Bind(var, b) => rebind(&mut conf, var, b),
                        BindResult::Fail => return DetResult::Fail,
                        BindResult::Postpone => conf.flex_flex.push((s, t, k)),
                    },
                }
            }
            (TermView::Flex(f, as_), TermView::Rigid(_, _)) => {
                match try_bind(ctx, f, &as_, t, k, &conf.subst) {
                    BindResult::Bind(var, b) => rebind(&mut conf, var, b),
                    BindResult::Fail => return DetResult::Fail,
                    BindResult::Postpone => conf.flex_rigid.push_back((s, t, k)),
                }
            }
            (TermView::Rigid(_, _), TermView::Flex(g, bs)) => {
                match try_bind(ctx, g, &bs, s, k, &conf.subst) {
                    BindResult::Bind(var, b) => rebind(&mut conf, var, b),
                    BindResult::Fail => return DetResult::Fail,
                    BindResult::Postpone => conf.flex_rigid.push_back((t, s, k)),
                }
            }
            _ => return DetResult::Fail,
        }
    }
}

fn fresh_var(ctx: &mut UnifyCtx<'_>, taus: &[u16], sigma: u16) -> u32 {
    let ty = mk_arrows(ctx.arena, taus, sigma);
    let id = ctx.next_fvar;
    ctx.next_fvar += 1;
    ctx.arena.mk_fvar(id, ty)
}

fn fresh_app(ctx: &mut UnifyCtx<'_>, taus: &[u16], sigma: u16) -> Result<u32, ()> {
    let h = fresh_var(ctx, taus, sigma);
    let xs = bound_args(ctx.arena, taus);
    mk_apps(ctx.arena, h, &xs)
}

fn fresh_apps(ctx: &mut UnifyCtx<'_>, taus: &[u16], sigmas: &[u16]) -> Result<Vec<u32>, ()> {
    let mut out = Vec::with_capacity(sigmas.len());
    for &sigma in sigmas {
        out.push(fresh_app(ctx, taus, sigma)?);
    }
    Ok(out)
}

enum PartialHead {
    Rigid(RigidHead),
    Project(usize),
}

fn build_partial(ctx: &mut UnifyCtx<'_>, taus: &[u16], head: PartialHead) -> Result<u32, ()> {
    let body = match head {
        PartialHead::Rigid(RigidHead::Sym(h)) => {
            let (sigmas, _) = arrow_types(ctx.arena, ctx.arena.get(h).type_id);
            let args = fresh_apps(ctx, taus, &sigmas)?;
            mk_apps(ctx.arena, h, &args)?
        }
        PartialHead::Project(j) => {
            let tau = taus[j];
            let (rhos, _) = arrow_types(ctx.arena, tau);
            let args = fresh_apps(ctx, taus, &rhos)?;
            let xj = ctx.arena.mk_bvar((taus.len() - 1 - j) as u32, tau);
            mk_apps(ctx.arena, xj, &args)?
        }
        PartialHead::Rigid(RigidHead::Eq(ty)) => {
            let l = fresh_app(ctx, taus, ty)?;
            let r = fresh_app(ctx, taus, ty)?;
            ctx.arena.mk_eq(l, r)?
        }
        PartialHead::Rigid(RigidHead::Not) => {
            let a = fresh_app(ctx, taus, TY_O)?;
            ctx.arena.mk_not(a)?
        }
        PartialHead::Rigid(RigidHead::Or) => {
            let l = fresh_app(ctx, taus, TY_O)?;
            let r = fresh_app(ctx, taus, TY_O)?;
            ctx.arena.mk_or(l, r)?
        }
        PartialHead::Rigid(RigidHead::Forall(dom)) => {
            let mut ext_taus = Vec::with_capacity(taus.len() + 1);
            ext_taus.extend_from_slice(taus);
            ext_taus.push(dom);
            let b = fresh_app(ctx, &ext_taus, TY_O)?;
            ctx.arena.mk_forall(dom, b)?
        }
    };
    Ok(mk_lams(ctx.arena, taus, body))
}

fn branch(ctx: &mut UnifyCtx<'_>, pair: (u32, u32, u32), conf: Conf) -> Vec<Conf> {
    let (s, t, _) = pair;
    let (flex, rigid) = if is_flex(ctx.arena, s) {
        (s, t)
    } else {
        (t, s)
    };
    let (f, _) = spine(ctx.arena, flex);
    let f_var = ctx.arena.get(f).left;
    let (taus, beta) = arrow_types(ctx.arena, ctx.arena.get(f).type_id);
    let head = match view(ctx.arena, rigid) {
        TermView::Rigid(h, _) => h,
        _ => return Vec::new(),
    };

    let mut bindings = Vec::new();
    let skip_imit = matches!(head, RigidHead::Sym(h) if ctx.arena.get(h).tag == TAG_BVAR);
    if !skip_imit {
        if let Ok(b) = build_partial(ctx, &taus, PartialHead::Rigid(head)) {
            bindings.push(b);
        }
    }
    for (j, &tau) in taus.iter().enumerate() {
        if arrow_types(ctx.arena, tau).1 == beta {
            if let Ok(b) = build_partial(ctx, &taus, PartialHead::Project(j)) {
                bindings.push(b);
            }
        }
    }

    let mut children = Vec::with_capacity(bindings.len());
    for binding in bindings {
        let mut child = conf.clone();
        child.todo.clear();
        child.todo.push_back(pair);
        rebind(&mut child, f_var, binding);
        child.depth += 1;
        children.push(child);
    }
    children
}

#[inline]
fn rigid_head_of(arena: &NativeArena, term_id: u32) -> Option<RigidHead> {
    let node = arena.get(term_id);
    match node.tag {
        TAG_EQ => Some(RigidHead::Eq(arena.get(node.left).type_id)),
        TAG_NOT => Some(RigidHead::Not),
        TAG_OR => Some(RigidHead::Or),
        TAG_FORALL => Some(RigidHead::Forall(node.left as u16)),
        TAG_LAM | TAG_FVAR => None,
        TAG_APP => {
            let mut cur = node.left;
            loop {
                let cn = arena.get(cur);
                if cn.tag == TAG_APP {
                    cur = cn.left;
                } else if cn.tag == TAG_FVAR {
                    return None;
                } else {
                    return Some(RigidHead::Sym(cur));
                }
            }
        }
        _ => Some(RigidHead::Sym(term_id)),
    }
}

fn no_arg_clash(arena: &NativeArena, as_: &[u32], bs: &[u32]) -> bool {
    if as_.len() != bs.len() {
        return false;
    }
    for (&a, &b) in as_.iter().zip(bs.iter()) {
        if a == b {
            continue;
        }
        if let (Some(h1), Some(h2)) = (rigid_head_of(arena, a), rigid_head_of(arena, b)) {
            if h1 != h2 {
                return false;
            }
        }
    }
    true
}

fn shared_head(ctx: &mut UnifyCtx<'_>, f: u32, keep: &[usize]) -> u32 {
    let (taus, beta) = arrow_types(ctx.arena, ctx.arena.get(f).type_id);
    let kept_taus: Vec<u16> = keep.iter().map(|&p| taus[p]).collect();
    fresh_var(ctx, &kept_taus, beta)
}

fn binding_with_head(
    ctx: &mut UnifyCtx<'_>,
    f: u32,
    positions: &[usize],
    h: u32,
) -> Result<u32, ()> {
    let (taus, _) = arrow_types(ctx.arena, ctx.arena.get(f).type_id);
    let xs = bound_args(ctx.arena, &taus);
    let args: Vec<u32> = positions.iter().map(|&p| xs[p]).collect();
    let body = mk_apps(ctx.arena, h, &args)?;
    Ok(mk_lams(ctx.arena, &taus, body))
}

fn close_flex_flex_step_checked(
    ctx: &mut UnifyCtx<'_>,
    pair: (u32, u32, u32),
    mut conf: Conf,
) -> Result<(Conf, bool), ()> {
    let (s0, t0, k) = pair;
    let s = instantiate(ctx.arena, s0, &conf.subst);
    let t = instantiate(ctx.arena, t0, &conf.subst);
    if s == t {
        return Ok((conf, false));
    }
    let (f, as_) = spine(ctx.arena, s);
    let (g, bs) = spine(ctx.arena, t);
    let f_var = ctx.arena.get(f).left;
    let g_var = ctx.arena.get(g).left;

    let (bindings, pairs, trivial) = match (
        pattern_indices(ctx.arena, &as_, k),
        pattern_indices(ctx.arena, &bs, k),
    ) {
        (Some(ia), Some(ib)) => {
            if f == g {
                let keep: Vec<usize> = ia
                    .iter()
                    .zip(ib.iter())
                    .enumerate()
                    .filter_map(|(j, (x, y))| if x == y { Some(j) } else { None })
                    .collect();
                let h = shared_head(ctx, f, &keep);
                let b = binding_with_head(ctx, f, &keep, h)?;
                (vec![(f_var, b)], vec![pair], false)
            } else {
                let common: Vec<u32> = ia.iter().copied().filter(|x| ib.contains(x)).collect();
                let pos_a: Vec<usize> = common
                    .iter()
                    .map(|c| ia.iter().position(|x| x == c).unwrap())
                    .collect();
                let pos_b: Vec<usize> = common
                    .iter()
                    .map(|c| ib.iter().position(|x| x == c).unwrap())
                    .collect();
                let h = shared_head(ctx, f, &pos_a);
                let bf = binding_with_head(ctx, f, &pos_a, h)?;
                let bg = binding_with_head(ctx, g, &pos_b, h)?;
                (vec![(f_var, bf), (g_var, bg)], vec![pair], false)
            }
        }
        _ => {
            ctx.cutoffs += 1;
            if ctx.arena.get(f).type_id == ctx.arena.get(g).type_id
                && no_arg_clash(ctx.arena, &as_, &bs)
            {
                let bindings = if f == g { vec![] } else { vec![(f_var, g)] };
                let pairs: Vec<(u32, u32, u32)> =
                    as_.into_iter().zip(bs).map(|(a, b)| (a, b, k)).collect();
                (bindings, pairs, false)
            } else {
                let h = shared_head(ctx, f, &[]);
                let bf = binding_with_head(ctx, f, &[], h)?;
                let bg = binding_with_head(ctx, g, &[], h)?;
                let bindings = if f_var == g_var {
                    vec![(f_var, bf)]
                } else {
                    vec![(f_var, bf), (g_var, bg)]
                };
                (bindings, vec![pair], true)
            }
        }
    };

    for (var, b) in bindings {
        rebind(&mut conf, var, b);
    }
    for p in pairs.into_iter().rev() {
        conf.todo.push_front(p);
    }
    Ok((conf, trivial))
}

fn exhaust(ctx: &mut UnifyCtx<'_>, mut conf: Conf) -> DetResult {
    loop {
        match exhaust_det(ctx, conf) {
            DetResult::FlexFlex(mut ff_conf) => {
                let pair = ff_conf.flex_flex.pop().unwrap();
                match close_flex_flex_step_checked(ctx, pair, ff_conf) {
                    Ok((next_conf, _)) => conf = next_conf,
                    Err(()) => return DetResult::Fail,
                }
            }
            other => return other,
        }
    }
}

fn eligible_deferred_rem(rem: &[(u32, u32, u32)], max_constraints: usize) -> bool {
    !rem.is_empty() && rem.len() <= max_constraints && rem.iter().all(|&(_, _, k)| k == 0)
}

fn exhaust_for_constraints(
    ctx: &mut UnifyCtx<'_>,
    mut conf: Conf,
    ff_deferred: &mut Vec<(FxHashMap<u32, u32>, Vec<(u32, u32, u32)>)>,
    max_ff: usize,
    max_constraints: usize,
) -> DetResult {
    loop {
        match exhaust_det(ctx, conf) {
            DetResult::FlexFlex(mut ff_conf) => {
                let all_ff: Vec<(u32, u32, u32)> = ff_conf.flex_flex.iter().rev().copied().collect();
                let saved_subst = if ff_deferred.len() < max_ff
                    && eligible_deferred_rem(&all_ff, max_constraints)
                {
                    Some(ff_conf.subst.clone())
                } else {
                    None
                };
                let pair = ff_conf.flex_flex.pop().unwrap();
                match close_flex_flex_step_checked(ctx, pair, ff_conf) {
                    Ok((next_conf, trivial)) => {
                        if trivial {
                            if let Some(sub) = saved_subst {
                                ff_deferred.push((sub, all_ff));
                            }
                        }
                        conf = next_conf;
                    }
                    Err(()) => return DetResult::Fail,
                }
            }
            other => return other,
        }
    }
}

fn pairs_domain(arena: &NativeArena, pairs: &[(u32, u32)]) -> Vec<(u32, u16)> {
    let mut seen: FxHashMap<u32, u16> = FxHashMap::default();
    for &(s, t) in pairs {
        if (arena.get(s).flags & FLAG_HAS_FVAR) != 0 {
            for (v, ty) in arena.free_vars(s) {
                seen.entry(v).or_insert(ty);
            }
        }
        if (arena.get(t).flags & FLAG_HAS_FVAR) != 0 {
            for (v, ty) in arena.free_vars(t) {
                seen.entry(v).or_insert(ty);
            }
        }
    }
    let mut out: Vec<(u32, u16)> = seen.into_iter().collect();
    out.sort_unstable_by_key(|&(v, _)| v);
    out
}

fn restrict(
    arena: &mut NativeArena,
    subst: &FxHashMap<u32, u32>,
    domain: &[(u32, u16)],
) -> Vec<(u32, u32)> {
    if subst.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    for &(var, ty) in domain {
        if subst.contains_key(&var) {
            let fv = arena.mk_fvar(var, ty);
            let val = arena.subst_fvar(fv, subst);
            out.push((var, val));
        }
    }
    out
}

fn dedup_substs(substs: Vec<Vec<(u32, u32)>>) -> Vec<Vec<(u32, u32)>> {
    let mut out: Vec<Vec<(u32, u32)>> = Vec::with_capacity(substs.len());
    for s in substs {
        if !out.contains(&s) {
            out.push(s);
        }
    }
    out
}

fn finalize_deferred(
    arena: &mut NativeArena,
    deferred: Vec<(FxHashMap<u32, u32>, Vec<(u32, u32, u32)>)>,
    domain: &[(u32, u16)],
    max_constraints: usize,
    max_constrained: usize,
) -> Vec<(Vec<(u32, u32)>, Vec<(u32, u32)>)> {
    let mut out: Vec<(Vec<(u32, u32)>, Vec<(u32, u32)>)> = Vec::new();
    for (raw_subst, rem) in deferred {
        let mut clean: Vec<(u32, u32)> = Vec::new();
        let mut ok = true;
        for (s, t, k) in rem {
            if k != 0 {
                ok = false;
                break;
            }
            let s1 = instantiate(arena, s, &raw_subst);
            let t1 = instantiate(arena, t, &raw_subst);
            let s1 = arena.beta_eta_norm(s1);
            let t1 = arena.beta_eta_norm(t1);
            if s1 == t1 {
                continue;
            }
            let sn = arena.get(s1);
            let tn = arena.get(t1);
            if sn.type_id != tn.type_id
                || arena.has_loose_bvar(s1, 0)
                || arena.has_loose_bvar(t1, 0)
                || sn.tag == TAG_FVAR
                || tn.tag == TAG_FVAR
            {
                ok = false;
                break;
            }
            if !clean.contains(&(s1, t1)) {
                clean.push((s1, t1));
            }
        }
        if ok && !clean.is_empty() && clean.len() <= max_constraints {
            let partial = restrict(arena, &raw_subst, domain);
            let entry = (partial, clean);
            if !out.contains(&entry) {
                out.push(entry);
                if out.len() >= max_constrained {
                    break;
                }
            }
        }
    }
    out
}

fn run_huet_search(
    arena: &mut NativeArena,
    pairs: &[(u32, u32)],
    next_fvar: u32,
    max_depth: u32,
    max_unifiers: usize,
    max_steps: usize,
) -> (u32, Vec<Vec<(u32, u32)>>, u32) {
    let root = Conf {
        todo: pairs.iter().map(|&(s, t)| (s, t, 0)).collect(),
        flex_rigid: VecDeque::new(),
        flex_flex: Vec::new(),
        subst: FxHashMap::default(),
        depth: 0,
    };
    let mut queue = VecDeque::new();
    queue.push_back(root);
    let mut ctx = UnifyCtx {
        arena,
        next_fvar,
        cutoffs: 0,
    };
    let mut found: Vec<FxHashMap<u32, u32>> = Vec::new();
    let mut steps = max_steps;

    while let Some(conf) = queue.pop_front() {
        if found.len() >= max_unifiers || steps == 0 {
            ctx.cutoffs += 1;
            break;
        }
        steps -= 1;
        match exhaust(&mut ctx, conf) {
            DetResult::Fail => {}
            DetResult::Solved(sub) => found.push(sub),
            DetResult::Branch(_, c) if c.depth >= max_depth => {
                ctx.cutoffs += 1;
            }
            DetResult::Branch(pair, c) => {
                for child in branch(&mut ctx, pair, c) {
                    queue.push_back(child);
                }
            }
            DetResult::FlexFlex(_) => unreachable!(),
        }
    }

    if found.is_empty() {
        return (ctx.next_fvar, Vec::new(), ctx.cutoffs);
    }
    if found.len() == 1 && found[0].is_empty() {
        return (ctx.next_fvar, vec![Vec::new()], ctx.cutoffs);
    }
    let domain = pairs_domain(ctx.arena, pairs);
    let restricted: Vec<Vec<(u32, u32)>> = found
        .iter()
        .map(|s| restrict(ctx.arena, s, &domain))
        .collect();
    (ctx.next_fvar, dedup_substs(restricted), ctx.cutoffs)
}

#[rustler::nif]
pub fn nif_arena_unify<'a>(
    env: Env<'a>,
    res: ResourceArc<NativeArenaResource>,
    pairs: Vec<(u32, u32)>,
    next_fvar: u32,
    max_depth: u32,
    max_unifiers: usize,
    max_steps: usize,
) -> NifResult<Term<'a>> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;

    if max_unifiers >= 1 && max_steps >= 1 {
        if pairs.is_empty() {
            let empty = encode_u32_map(env, &[])?;
            return Ok((next_fvar, vec![empty], 0u32).encode(env));
        }
        match guard.fo_unify(&pairs) {
            FoResult::Fail => {
                rustler::schedule::consume_timeslice(env, 1);
                return Ok((next_fvar, Vec::<Term<'a>>::new(), 0u32).encode(env));
            }
            FoResult::Ok(subst) => {
                let m = encode_u32_map(env, &subst)?;
                rustler::schedule::consume_timeslice(env, 1);
                return Ok((next_fvar, vec![m], 0u32).encode(env));
            }
            FoResult::Fallback => {}
        }
    }

    let (nf, unifiers, cutoffs) =
        run_huet_search(&mut guard, &pairs, next_fvar, max_depth, max_unifiers, max_steps);
    let mut encoded_unifiers = Vec::with_capacity(unifiers.len());
    for u in &unifiers {
        encoded_unifiers.push(encode_u32_map(env, u)?);
    }
    rustler::schedule::consume_timeslice(env, 1);
    Ok((nf, encoded_unifiers, cutoffs).encode(env))
}

#[rustler::nif]
#[allow(clippy::too_many_arguments)]
pub fn nif_arena_unify_with_constraints<'a>(
    env: Env<'a>,
    res: ResourceArc<NativeArenaResource>,
    pairs: Vec<(u32, u32)>,
    next_fvar: u32,
    max_depth: u32,
    max_unifiers: usize,
    max_steps: usize,
    max_constraints: usize,
    max_constrained: usize,
) -> NifResult<Term<'a>> {
    let mut guard = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;

    if max_unifiers >= 1 && max_steps >= 1 {
        if pairs.is_empty() {
            let empty = encode_u32_map(env, &[])?;
            return Ok((next_fvar, vec![empty], Vec::<Term<'a>>::new(), 0u32).encode(env));
        }
        match guard.fo_unify(&pairs) {
            FoResult::Fail => {
                rustler::schedule::consume_timeslice(env, 1);
                return Ok(
                    (next_fvar, Vec::<Term<'a>>::new(), Vec::<Term<'a>>::new(), 0u32).encode(env),
                );
            }
            FoResult::Ok(subst) => {
                let m = encode_u32_map(env, &subst)?;
                rustler::schedule::consume_timeslice(env, 1);
                return Ok((next_fvar, vec![m], Vec::<Term<'a>>::new(), 0u32).encode(env));
            }
            FoResult::Fallback => {}
        }
    }

    if max_constrained == 0 || max_constraints == 0 {
        let (nf, unifiers, cutoffs) =
            run_huet_search(&mut guard, &pairs, next_fvar, max_depth, max_unifiers, max_steps);
        let mut encoded_unifiers = Vec::with_capacity(unifiers.len());
        for u in &unifiers {
            encoded_unifiers.push(encode_u32_map(env, u)?);
        }
        rustler::schedule::consume_timeslice(env, 1);
        return Ok((nf, encoded_unifiers, Vec::<Term<'a>>::new(), cutoffs).encode(env));
    }

    let max_def = max_constrained * 4;
    let root = Conf {
        todo: pairs.iter().map(|&(s, t)| (s, t, 0)).collect(),
        flex_rigid: VecDeque::new(),
        flex_flex: Vec::new(),
        subst: FxHashMap::default(),
        depth: 0,
    };
    let mut queue = VecDeque::new();
    queue.push_back(root);
    let mut ctx = UnifyCtx {
        arena: &mut guard,
        next_fvar,
        cutoffs: 0,
    };
    let mut found: Vec<FxHashMap<u32, u32>> = Vec::new();
    let mut deferred: Vec<(FxHashMap<u32, u32>, Vec<(u32, u32, u32)>)> = Vec::new();
    let mut ff_deferred: Vec<(FxHashMap<u32, u32>, Vec<(u32, u32, u32)>)> = Vec::new();
    let mut steps = max_steps;

    loop {
        if queue.is_empty() {
            break;
        }
        if found.len() >= max_unifiers {
            ctx.cutoffs += 1;
            deferred.clear();
            break;
        }
        if steps == 0 {
            if found.is_empty() {
                for conf in queue.drain(..) {
                    if deferred.len() >= max_def {
                        break;
                    }
                    let mut rem: Vec<(u32, u32, u32)> =
                        Vec::with_capacity(conf.todo.len() + conf.flex_rigid.len() + conf.flex_flex.len());
                    rem.extend(conf.todo.iter().copied());
                    rem.extend(conf.flex_rigid.iter().copied());
                    rem.extend(conf.flex_flex.iter().rev().copied());
                    if eligible_deferred_rem(&rem, max_constraints) {
                        deferred.push((conf.subst, rem));
                    }
                }
            } else {
                deferred.clear();
            }
            ctx.cutoffs += 1;
            break;
        }
        let conf = queue.pop_front().unwrap();
        steps -= 1;
        match exhaust_for_constraints(&mut ctx, conf, &mut ff_deferred, max_def, max_constraints) {
            DetResult::Fail => {}
            DetResult::Solved(sub) => found.push(sub),
            DetResult::Branch(pair, c) if c.depth >= max_depth => {
                if found.is_empty() && deferred.len() < max_def {
                    let mut rem = Vec::with_capacity(1 + c.flex_rigid.len() + c.flex_flex.len());
                    rem.push(pair);
                    rem.extend(c.flex_rigid.iter().copied());
                    rem.extend(c.flex_flex.iter().rev().copied());
                    if eligible_deferred_rem(&rem, max_constraints) {
                        deferred.push((c.subst, rem));
                    }
                }
                ctx.cutoffs += 1;
            }
            DetResult::Branch(pair, c) => {
                for child in branch(&mut ctx, pair, c) {
                    queue.push_back(child);
                }
            }
            DetResult::FlexFlex(_) => unreachable!(),
        }
    }

    let nf = ctx.next_fvar;
    let cutoffs = ctx.cutoffs;
    let arena = ctx.arena;

    let (unifiers, constraints) = if found.len() == 1 && found[0].is_empty() && ff_deferred.is_empty() {
        (vec![Vec::new()], Vec::new())
    } else if !found.is_empty() {
        let domain = pairs_domain(arena, &pairs);
        let restricted: Vec<Vec<(u32, u32)>> =
            found.iter().map(|s| restrict(arena, s, &domain)).collect();
        let cons = if !ff_deferred.is_empty() {
            finalize_deferred(arena, ff_deferred, &domain, max_constraints, max_constrained)
        } else {
            Vec::new()
        };
        (dedup_substs(restricted), cons)
    } else if !deferred.is_empty() || !ff_deferred.is_empty() {
        let domain = pairs_domain(arena, &pairs);
        deferred.extend(ff_deferred);
        let cons = finalize_deferred(arena, deferred, &domain, max_constraints, max_constrained);
        (Vec::new(), cons)
    } else {
        (Vec::new(), Vec::new())
    };

    let mut enc_u = Vec::with_capacity(unifiers.len());
    for u in &unifiers {
        enc_u.push(encode_u32_map(env, u)?);
    }
    let mut enc_c = Vec::with_capacity(constraints.len());
    for (sub, ps) in &constraints {
        let sm = encode_u32_map(env, sub)?;
        enc_c.push((sm, ps).encode(env));
    }
    rustler::schedule::consume_timeslice(env, 1);
    Ok((nf, enc_u, enc_c, cutoffs).encode(env))
}
