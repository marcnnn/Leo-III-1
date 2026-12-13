mod arena;
mod unify;

use rustler::{Atom, Binary, NifResult, ResourceArc};
use std::collections::HashSet;
use std::sync::Mutex;

mod atoms {
    rustler::atoms! {
        gt,
        lt,
        eq,
        inc,
        subsumers,
        subsumed,
        unify,
        match_mode = "match",
        err_invalid_arena,
        err_invalid_fv,
        err_invalid_dir,
        err_invalid_fp,
        err_invalid_mode,
        err_lock_poisoned,
    }
}

const NODE_BYTES: usize = 12;
const FV_LANES: usize = 16;
const FV_BYTES: usize = FV_LANES * 2;
const FP_LANES: usize = 8;
const FP_BYTES: usize = FP_LANES * 4;
const TILE_ROWS: usize = 256;
const INLINE_VARS: usize = 16;

const TAG_CONST: u8 = 1;
const TAG_BVAR: u8 = 2;
const TAG_FVAR: u8 = 3;
const TAG_APP: u8 = 4;
const TAG_LAM: u8 = 5;
const TAG_EQ: u8 = 6;
const TAG_NOT: u8 = 7;
const TAG_OR: u8 = 8;
const TAG_FORALL: u8 = 9;
const TAG_SKOLEM: u8 = 10;
const TAG_COMB: u8 = 11;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
struct RawNode {
    tag: u8,
    left: u32,
    right: u32,
}

#[inline(always)]
fn get_node(buf: &[u8], id: u32) -> Option<RawNode> {
    let offset = (id as usize).checked_mul(NODE_BYTES)?;
    let slice = buf.get(offset..offset + NODE_BYTES)?;
    Some(RawNode {
        tag: slice[0],
        left: u32::from_be_bytes([slice[4], slice[5], slice[6], slice[7]]),
        right: u32::from_be_bytes([slice[8], slice[9], slice[10], slice[11]]),
    })
}

/// Stack-allocated signed variable-count difference map (`+1` for `s`, `-1` for `t`).
/// Avoids heap allocation and SipHash overhead for terms with <= 16 distinct free variables.
struct VarDiffs {
    inline: [(u32, i32); INLINE_VARS],
    len: usize,
    overflow: Vec<(u32, i32)>,
}

impl VarDiffs {
    #[inline]
    fn new() -> Self {
        Self {
            inline: [(0, 0); INLINE_VARS],
            len: 0,
            overflow: Vec::new(),
        }
    }

    #[inline]
    fn add(&mut self, var: u32, delta: i32) {
        for entry in &mut self.inline[..self.len] {
            if entry.0 == var {
                entry.1 += delta;
                return;
            }
        }
        if self.len < INLINE_VARS {
            self.inline[self.len] = (var, delta);
            self.len += 1;
            return;
        }
        for entry in &mut self.overflow {
            if entry.0 == var {
                entry.1 += delta;
                return;
            }
        }
        self.overflow.push((var, delta));
    }

    #[inline]
    fn dominance(&self) -> (bool, bool) {
        let mut s_ge_t = true;
        let mut t_ge_s = true;
        for &(_, d) in &self.inline[..self.len] {
            s_ge_t &= d >= 0;
            t_ge_s &= d <= 0;
        }
        for &(_, d) in &self.overflow {
            s_ge_t &= d >= 0;
            t_ge_s &= d <= 0;
        }
        (s_ge_t, t_ge_s)
    }
}

fn weight_and_vars<const DELTA: i32>(
    buf: &[u8],
    id: u32,
    diffs: &mut VarDiffs,
) -> Option<u32> {
    let node = get_node(buf, id)?;
    match node.tag {
        TAG_FVAR => {
            diffs.add(node.left, DELTA);
            Some(1)
        }
        TAG_BVAR | TAG_CONST | TAG_COMB | TAG_SKOLEM => Some(1),
        TAG_NOT => {
            let w = weight_and_vars::<DELTA>(buf, node.left, diffs)?;
            Some(1 + w)
        }
        TAG_LAM | TAG_FORALL => {
            let w = weight_and_vars::<DELTA>(buf, node.right, diffs)?;
            Some(1 + w)
        }
        TAG_APP | TAG_EQ | TAG_OR => {
            let wl = weight_and_vars::<DELTA>(buf, node.left, diffs)?;
            let wr = weight_and_vars::<DELTA>(buf, node.right, diffs)?;
            Some(1 + wl + wr)
        }
        _ => None,
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
enum KboOrd {
    Gt,
    Lt,
    Eq,
    Inc,
}

fn kbo_cmp(buf: &[u8], s_id: u32, t_id: u32) -> Option<KboOrd> {
    if s_id == t_id {
        return Some(KboOrd::Eq);
    }
    let mut diffs = VarDiffs::new();
    let ws = weight_and_vars::<1>(buf, s_id, &mut diffs)?;
    let wt = weight_and_vars::<-1>(buf, t_id, &mut diffs)?;

    let (s_ge_t, t_ge_s) = diffs.dominance();

    if s_ge_t && ws > wt {
        Some(KboOrd::Gt)
    } else if t_ge_s && wt > ws {
        Some(KboOrd::Lt)
    } else if s_ge_t && t_ge_s && ws == wt {
        kbo_lex(buf, s_id, t_id)
    } else {
        Some(KboOrd::Inc)
    }
}

fn kbo_lex(buf: &[u8], s_id: u32, t_id: u32) -> Option<KboOrd> {
    let ns = get_node(buf, s_id)?;
    let nt = get_node(buf, t_id)?;

    if ns.tag != nt.tag {
        return Some(if ns.tag > nt.tag {
            KboOrd::Gt
        } else {
            KboOrd::Lt
        });
    }

    match ns.tag {
        TAG_CONST | TAG_COMB | TAG_SKOLEM | TAG_BVAR => Some(if ns.left > nt.left {
            KboOrd::Gt
        } else if ns.left < nt.left {
            KboOrd::Lt
        } else {
            KboOrd::Eq
        }),
        TAG_NOT => kbo_cmp(buf, ns.left, nt.left),
        TAG_LAM | TAG_FORALL => {
            if ns.left != nt.left {
                Some(if ns.left > nt.left {
                    KboOrd::Gt
                } else {
                    KboOrd::Lt
                })
            } else {
                kbo_cmp(buf, ns.right, nt.right)
            }
        }
        TAG_APP | TAG_EQ | TAG_OR => match kbo_cmp(buf, ns.left, nt.left)? {
            KboOrd::Eq => kbo_cmp(buf, ns.right, nt.right),
            other => Some(other),
        },
        _ => Some(KboOrd::Inc),
    }
}

fn walk_fv(buf: &[u8], term_id: u32, fv: &mut [u32; FV_LANES]) -> Option<u32> {
    let node = get_node(buf, term_id)?;
    fv[0] += 1;
    if (1..=11).contains(&node.tag) {
        fv[(node.tag as usize) + 1] += 1;
    }

    match node.tag {
        TAG_CONST => {
            let bucket = 13 + ((node.left as usize) % 3);
            fv[bucket] += 1;
            Some(1)
        }
        TAG_BVAR | TAG_FVAR | TAG_COMB | TAG_SKOLEM => Some(1),
        TAG_NOT => Some(1 + walk_fv(buf, node.left, fv)?),
        TAG_LAM | TAG_FORALL => Some(1 + walk_fv(buf, node.right, fv)?),
        TAG_APP | TAG_EQ | TAG_OR => {
            let dl = walk_fv(buf, node.left, fv)?;
            let dr = walk_fv(buf, node.right, fv)?;
            Some(1 + dl.max(dr))
        }
        _ => None,
    }
}

/// Zero-copy native Knuth-Bendix Ordering comparator over a flat 12-byte Arena binary.
#[rustler::nif]
fn nif_kbo_compare(arena_bin: Binary, s_id: u32, t_id: u32) -> NifResult<Atom> {
    match kbo_cmp(arena_bin.as_slice(), s_id, t_id) {
        Some(KboOrd::Gt) => Ok(atoms::gt()),
        Some(KboOrd::Lt) => Ok(atoms::lt()),
        Some(KboOrd::Eq) => Ok(atoms::eq()),
        Some(KboOrd::Inc) => Ok(atoms::inc()),
        None => Err(rustler::Error::Term(Box::new(atoms::err_invalid_arena()))),
    }
}

/// Zero-copy native 16-lane Feature Vector (`FVIndex`) extractor.
#[rustler::nif]
fn nif_feature_vector(arena_bin: Binary, term_id: u32) -> NifResult<Vec<u32>> {
    let mut fv = [0u32; FV_LANES];
    match walk_fv(arena_bin.as_slice(), term_id, &mut fv) {
        Some(depth) => {
            fv[1] = depth;
            Ok(fv.to_vec())
        }
        None => Err(rustler::Error::Term(Box::new(atoms::err_invalid_arena()))),
    }
}

/// SIMD-auto-vectorized 16-lane u32 Feature-Vector batch subsumption filter.
/// Checks `cand_fv[0..16] <= target_fv[0..16]` across a contiguous buffer of target FVs
/// (`64 bytes = 16 * u32-big` per target) and returns the matching target indices.
#[rustler::nif]
fn nif_fv_subsumes_batch(cand_fv: Vec<u32>, targets_bin: Binary) -> NifResult<Vec<u32>> {
    if cand_fv.len() != FV_LANES || targets_bin.len() % 64 != 0 {
        return Err(rustler::Error::Term(Box::new(atoms::err_invalid_fv())));
    }

    let mut cand = [0u32; FV_LANES];
    cand.copy_from_slice(&cand_fv);

    let bytes = targets_bin.as_slice();
    let mut matches = Vec::new();

    for (idx, chunk) in bytes.chunks_exact(64).enumerate() {
        let row: &[u8; 64] = chunk.try_into().unwrap();
        let mut subsumes = true;
        for lane in 0..FV_LANES {
            let off = lane * 4;
            let target = u32::from_be_bytes([row[off], row[off + 1], row[off + 2], row[off + 3]]);
            subsumes &= cand[lane] <= target;
        }
        if subsumes {
            matches.push(idx as u32);
        }
    }

    Ok(matches)
}

// ---------------------------------------------------------------------------
// Copy-on-branch, functionally immutable SIMD FVIndex table resource
// ---------------------------------------------------------------------------

struct FvTable {
    ids: Vec<u32>,
    // 16 lanes of u16 per row: 32 contiguous bytes (2 NEON / SSE registers).
    fvs: Vec<[u16; FV_LANES]>,
}

struct FvTableResource {
    inner: Mutex<FvTable>,
}

#[rustler::resource_impl]
impl rustler::Resource for FvTableResource {}

#[derive(Copy, Clone, PartialEq, Eq)]
enum QueryDir {
    Subsumers,
    Subsumed,
}

#[inline]
fn parse_dir(dir: Atom) -> NifResult<QueryDir> {
    if dir == atoms::subsumers() {
        Ok(QueryDir::Subsumers)
    } else if dir == atoms::subsumed() {
        Ok(QueryDir::Subsumed)
    } else {
        Err(rustler::Error::Term(Box::new(atoms::err_invalid_dir())))
    }
}

#[inline(always)]
fn decode_fv_ne(bytes: &[u8; FV_BYTES]) -> [u16; FV_LANES] {
    let mut out = [0u16; FV_LANES];
    for i in 0..FV_LANES {
        let off = i * 2;
        out[i] = u16::from_ne_bytes([bytes[off], bytes[off + 1]]);
    }
    out
}

/// Branchless 16-lane u16 comparison (`a[i] <= b[i]` for all `0..16`).
/// Auto-vectorizes to 2 NEON `cmhs` + `and` + `uminv` (or AVX2 `vpmaxuw` + `vpcmpeqw`).
#[inline(always)]
fn fv_le(a: &[u16; FV_LANES], b: &[u16; FV_LANES]) -> bool {
    let mut ok = true;
    for i in 0..FV_LANES {
        ok &= a[i] <= b[i];
    }
    ok
}

#[inline]
fn new_fv_table_resource() -> ResourceArc<FvTableResource> {
    ResourceArc::new(FvTableResource {
        inner: Mutex::new(FvTable {
            ids: Vec::new(),
            fvs: Vec::new(),
        }),
    })
}

/// Allocates a new empty native SIMD FVIndex table.
#[rustler::nif]
fn nif_fv_table_new() -> ResourceArc<FvTableResource> {
    new_fv_table_resource()
}

/// Copy-on-branch append to an immutable FVIndex snapshot.
///
/// On the linear prover path (`table.len == expected_len`), appends in-place in O(1)
/// with zero copies and returns `(res, expected_len + 1)`.
/// If a caller branches from an older snapshot (`expected_len < table.len`), clones
/// the prefix `0..expected_len`, appends the new entry, and returns a fresh resource.
#[rustler::nif]
fn nif_fv_table_push(
    res: ResourceArc<FvTableResource>,
    expected_len: usize,
    id: u32,
    fv_bin: Binary,
) -> NifResult<(ResourceArc<FvTableResource>, usize)> {
    let bytes: &[u8; FV_BYTES] = fv_bin
        .as_slice()
        .try_into()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_invalid_fv())))?;
    let fv = decode_fv_ne(bytes);

    let mut table = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;

    if table.ids.len() == expected_len {
        table.ids.push(id);
        table.fvs.push(fv);
        drop(table);
        Ok((res, expected_len + 1))
    } else if expected_len < table.ids.len() {
        let mut ids = Vec::with_capacity(expected_len + 1);
        ids.extend_from_slice(&table.ids[..expected_len]);
        ids.push(id);
        let mut fvs = Vec::with_capacity(expected_len + 1);
        fvs.extend_from_slice(&table.fvs[..expected_len]);
        fvs.push(fv);
        drop(table);
        let new_res = ResourceArc::new(FvTableResource {
            inner: Mutex::new(FvTable { ids, fvs }),
        });
        Ok((new_res, expected_len + 1))
    } else {
        Err(rustler::Error::Term(Box::new(atoms::err_invalid_fv())))
    }
}

/// Scans `0..limit` against a single 32-byte native-endian `[u16; 16]` query vector.
#[rustler::nif]
fn nif_fv_table_query_one(
    res: ResourceArc<FvTableResource>,
    limit: usize,
    dir: Atom,
    query_bin: Binary,
) -> NifResult<Vec<u32>> {
    let dir = parse_dir(dir)?;
    let arr: &[u8; FV_BYTES] = query_bin
        .as_slice()
        .try_into()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_invalid_fv())))?;
    if limit == 0 {
        return Ok(Vec::new());
    }
    let q = decode_fv_ne(arr);

    let table = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    if limit > table.ids.len() {
        return Err(rustler::Error::Term(Box::new(atoms::err_invalid_fv())));
    }

    let ids = &table.ids[..limit];
    let fvs = &table.fvs[..limit];
    let mut out = Vec::new();

    match dir {
        QueryDir::Subsumers => {
            for (row, &id) in fvs.iter().zip(ids.iter()) {
                if fv_le(row, &q) {
                    out.push(id);
                }
            }
        }
        QueryDir::Subsumed => {
            for (row, &id) in fvs.iter().zip(ids.iter()) {
                if fv_le(&q, row) {
                    out.push(id);
                }
            }
        }
    }

    Ok(out)
}

/// Cache-tiled batch scan of `0..limit` against `k` packed 32-byte native-endian `[u16; 16]` queries.
#[rustler::nif]
fn nif_fv_table_query(
    res: ResourceArc<FvTableResource>,
    limit: usize,
    dir: Atom,
    queries_bin: Binary,
) -> NifResult<Vec<Vec<u32>>> {
    let dir = parse_dir(dir)?;
    let q_bytes = queries_bin.as_slice();
    if q_bytes.len() % FV_BYTES != 0 {
        return Err(rustler::Error::Term(Box::new(atoms::err_invalid_fv())));
    }
    let num_queries = q_bytes.len() / FV_BYTES;
    if num_queries == 0 {
        return Ok(Vec::new());
    }
    if limit == 0 {
        return Ok(vec![Vec::new(); num_queries]);
    }

    let mut queries = Vec::with_capacity(num_queries);
    for chunk in q_bytes.chunks_exact(FV_BYTES) {
        let arr: &[u8; FV_BYTES] = chunk.try_into().unwrap();
        queries.push(decode_fv_ne(arr));
    }

    let table = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    if limit > table.ids.len() {
        return Err(rustler::Error::Term(Box::new(atoms::err_invalid_fv())));
    }

    let ids = &table.ids[..limit];
    let fvs = &table.fvs[..limit];
    let mut results: Vec<Vec<u32>> = vec![Vec::new(); num_queries];

    let mut start = 0;
    while start < limit {
        let end = (start + TILE_ROWS).min(limit);
        let fvs_tile = &fvs[start..end];
        let ids_tile = &ids[start..end];

        match dir {
            QueryDir::Subsumers => {
                for (q, out) in queries.iter().zip(results.iter_mut()) {
                    for (row, &id) in fvs_tile.iter().zip(ids_tile.iter()) {
                        if fv_le(row, q) {
                            out.push(id);
                        }
                    }
                }
            }
            QueryDir::Subsumed => {
                for (q, out) in queries.iter().zip(results.iter_mut()) {
                    for (row, &id) in fvs_tile.iter().zip(ids_tile.iter()) {
                        if fv_le(q, row) {
                            out.push(id);
                        }
                    }
                }
            }
        }

        start = end;
    }

    Ok(results)
}

/// Compacts `0..limit` into a brand-new `FvTableResource` containing only entries whose id
/// is present in `live_ids`. Never mutates `res`, preserving snapshot immutability.
#[rustler::nif]
fn nif_fv_table_compact(
    res: ResourceArc<FvTableResource>,
    limit: usize,
    live_ids: Vec<u32>,
) -> NifResult<(ResourceArc<FvTableResource>, usize)> {
    if live_ids.is_empty() || limit == 0 {
        return Ok((new_fv_table_resource(), 0));
    }

    let live_set: HashSet<u32> = live_ids.into_iter().collect();

    let table = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    if limit > table.ids.len() {
        return Err(rustler::Error::Term(Box::new(atoms::err_invalid_fv())));
    }

    let cap = live_set.len().min(limit);
    let mut ids = Vec::with_capacity(cap);
    let mut fvs = Vec::with_capacity(cap);

    for (&id, &fv) in table.ids[..limit].iter().zip(table.fvs[..limit].iter()) {
        if live_set.contains(&id) {
            ids.push(id);
            fvs.push(fv);
        }
    }
    drop(table);

    let new_len = ids.len();
    let new_res = ResourceArc::new(FvTableResource {
        inner: Mutex::new(FvTable { ids, fvs }),
    });
    Ok((new_res, new_len))
}

// ---------------------------------------------------------------------------
// Copy-on-branch, functionally immutable SIMD FingerprintIndex table resource
// ---------------------------------------------------------------------------

struct FpTable {
    // 8 lanes of i32 per row: 32 contiguous bytes (2 NEON / SSE or 1 AVX2 register).
    fps: Vec<[i32; FP_LANES]>,
}

struct FpTableResource {
    inner: Mutex<FpTable>,
}

#[rustler::resource_impl]
impl rustler::Resource for FpTableResource {}

#[derive(Copy, Clone, PartialEq, Eq)]
enum FpMode {
    Unify,
    Match,
}

#[inline]
fn parse_fp_mode(mode: Atom) -> NifResult<FpMode> {
    if mode == atoms::unify() {
        Ok(FpMode::Unify)
    } else if mode == atoms::match_mode() {
        Ok(FpMode::Match)
    } else {
        Err(rustler::Error::Term(Box::new(atoms::err_invalid_mode())))
    }
}

#[inline(always)]
fn decode_fp_ne(bytes: &[u8; FP_BYTES]) -> [i32; FP_LANES] {
    let mut out = [0i32; FP_LANES];
    for i in 0..FP_LANES {
        let off = i * 4;
        out[i] = i32::from_ne_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]]);
    }
    out
}

/// Branchless 8-lane FP8 unification compatibility predicate (`Astraea.Calculus.FingerprintIndex`).
///
/// Incompatible iff a lane has:
/// - `qv == 0 (N)` and `tv` not in `{0 (N), 2 (B)}` (i.e. `(tv & !2) != 0`), or
/// - `tv == 0 (N)` and `qv` not in `{0 (N), 2 (B)}` (i.e. `(qv & !2) != 0`), or
/// - `qv >= 4 (S)` and `tv >= 4 (S)` and `qv != tv` (distinct rigid heads).
#[inline(always)]
fn fp_compat_unify(q: &[i32; FP_LANES], t: &[i32; FP_LANES]) -> bool {
    let mut ok = true;
    for i in 0..FP_LANES {
        let qv = q[i];
        let tv = t[i];
        let fail = ((qv == 0) & ((tv & !2) != 0))
            | ((tv == 0) & ((qv & !2) != 0))
            | ((qv >= 4) & (tv >= 4) & (qv != tv));
        ok &= !fail;
    }
    ok
}

/// Branchless 8-lane FP8 matching compatibility predicate (`Astraea.Calculus.FingerprintIndex`).
///
/// Identical to `fp_compat_unify`, plus rejects `qv >= 4 (S)` against `tv == 1 (V)`.
#[inline(always)]
fn fp_compat_match(q: &[i32; FP_LANES], t: &[i32; FP_LANES]) -> bool {
    let mut ok = true;
    for i in 0..FP_LANES {
        let qv = q[i];
        let tv = t[i];
        let fail = ((qv == 0) & ((tv & !2) != 0))
            | ((tv == 0) & ((qv & !2) != 0))
            | ((qv >= 4) & (((tv >= 4) & (qv != tv)) | (tv == 1)));
        ok &= !fail;
    }
    ok
}

#[inline]
fn new_fp_table_resource() -> ResourceArc<FpTableResource> {
    ResourceArc::new(FpTableResource {
        inner: Mutex::new(FpTable { fps: Vec::new() }),
    })
}

/// Allocates a new empty native SIMD FingerprintIndex table.
#[rustler::nif]
fn nif_fp_table_new() -> ResourceArc<FpTableResource> {
    new_fp_table_resource()
}

/// Copy-on-branch append to an immutable FingerprintIndex snapshot.
///
/// On the linear prover path (`table.fps.len() == expected_len`), appends in-place in O(1)
/// with zero copies and returns `(res, expected_len + 1)`.
/// If a caller branches from an older snapshot (`expected_len < table.fps.len()`), clones
/// the prefix `0..expected_len`, appends the new fingerprint, and returns a fresh resource.
#[rustler::nif]
fn nif_fp_table_push(
    res: ResourceArc<FpTableResource>,
    expected_len: usize,
    fp_bin: Binary,
) -> NifResult<(ResourceArc<FpTableResource>, usize)> {
    let bytes: &[u8; FP_BYTES] = fp_bin
        .as_slice()
        .try_into()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_invalid_fp())))?;
    let fp = decode_fp_ne(bytes);

    let mut table = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;

    if table.fps.len() == expected_len {
        table.fps.push(fp);
        drop(table);
        Ok((res, expected_len + 1))
    } else if expected_len < table.fps.len() {
        let mut fps = Vec::with_capacity(expected_len + 1);
        fps.extend_from_slice(&table.fps[..expected_len]);
        fps.push(fp);
        drop(table);
        let new_res = ResourceArc::new(FpTableResource {
            inner: Mutex::new(FpTable { fps }),
        });
        Ok((new_res, expected_len + 1))
    } else {
        Err(rustler::Error::Term(Box::new(atoms::err_invalid_fp())))
    }
}

/// Cache-tiled batch scan of `0..limit` against `k` packed 32-byte native-endian `[i32; 8]`
/// query fingerprints, returning matching slot indices for each query.
#[rustler::nif]
fn nif_fp_table_query(
    res: ResourceArc<FpTableResource>,
    limit: usize,
    mode: Atom,
    queries_bin: Binary,
) -> NifResult<Vec<Vec<u32>>> {
    let mode = parse_fp_mode(mode)?;
    let q_bytes = queries_bin.as_slice();
    if q_bytes.len() % FP_BYTES != 0 {
        return Err(rustler::Error::Term(Box::new(atoms::err_invalid_fp())));
    }
    let num_queries = q_bytes.len() / FP_BYTES;
    if num_queries == 0 {
        return Ok(Vec::new());
    }
    if limit == 0 {
        return Ok(vec![Vec::new(); num_queries]);
    }

    let mut queries = Vec::with_capacity(num_queries);
    for chunk in q_bytes.chunks_exact(FP_BYTES) {
        let arr: &[u8; FP_BYTES] = chunk.try_into().unwrap();
        queries.push(decode_fp_ne(arr));
    }

    let table = res
        .inner
        .lock()
        .map_err(|_| rustler::Error::Term(Box::new(atoms::err_lock_poisoned())))?;
    if limit > table.fps.len() {
        return Err(rustler::Error::Term(Box::new(atoms::err_invalid_fp())));
    }

    let fps = &table.fps[..limit];
    let mut results: Vec<Vec<u32>> = vec![Vec::new(); num_queries];

    let mut start = 0;
    while start < limit {
        let end = (start + TILE_ROWS).min(limit);
        let fps_tile = &fps[start..end];

        match mode {
            FpMode::Unify => {
                for (q, out) in queries.iter().zip(results.iter_mut()) {
                    for (offset, row) in fps_tile.iter().enumerate() {
                        if fp_compat_unify(q, row) {
                            out.push((start + offset) as u32);
                        }
                    }
                }
            }
            FpMode::Match => {
                for (q, out) in queries.iter().zip(results.iter_mut()) {
                    for (offset, row) in fps_tile.iter().enumerate() {
                        if fp_compat_match(q, row) {
                            out.push((start + offset) as u32);
                        }
                    }
                }
            }
        }

        start = end;
    }

    Ok(results)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[rustfmt::skip]
    const UNIFY_TABLE: [u8; 25] = [
        1, 0, 1, 0, 0,
        0, 1, 1, 1, 1,
        1, 1, 1, 1, 1,
        0, 1, 1, 1, 1,
        0, 1, 1, 1, 1,
    ];

    #[rustfmt::skip]
    const MATCH_TABLE: [u8; 25] = [
        1, 0, 1, 0, 0,
        0, 1, 1, 1, 1,
        1, 1, 1, 1, 1,
        0, 1, 1, 1, 1,
        0, 0, 1, 1, 1,
    ];

    fn ref_lane_ok(table: &[u8; 25], qv: i32, tv: i32) -> bool {
        if qv == tv {
            true
        } else if qv >= 4 && tv >= 4 {
            false
        } else {
            let qc = qv.min(4) as usize;
            let tc = tv.min(4) as usize;
            table[5 * qc + tc] == 1
        }
    }

    #[test]
    fn fp_compat_matches_reference_tables_exhaustively() {
        for qv in 0..16 {
            for tv in 0..16 {
                let mut q = [2i32; FP_LANES];
                let mut t = [2i32; FP_LANES];
                for lane in 0..FP_LANES {
                    q[lane] = qv;
                    t[lane] = tv;
                    assert_eq!(
                        fp_compat_unify(&q, &t),
                        ref_lane_ok(&UNIFY_TABLE, qv, tv),
                        "unify mismatch for qv={qv}, tv={tv}, lane={lane}"
                    );
                    assert_eq!(
                        fp_compat_match(&q, &t),
                        ref_lane_ok(&MATCH_TABLE, qv, tv),
                        "match mismatch for qv={qv}, tv={tv}, lane={lane}"
                    );
                    q[lane] = 2;
                    t[lane] = 2;
                }
            }
        }
    }
}

rustler::init!("Elixir.Astraea.Native");
