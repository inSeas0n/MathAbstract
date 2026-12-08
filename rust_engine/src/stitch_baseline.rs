//! Exact POPL '23 Top-Down Branch-and-Bound Stitch Baseline (`b0_stitch`, `b1_stitch`, `no_c15_stitch`)
//! and Flat Syntactic LGG Baseline (`b2_lgg`), operating directly over canonicalized `(C0)`-`(C4)` S-expressions
//! under the exact same frozen empirical bit-cost table P_0 and constraints as DTS-EGAU.

use crate::sexp::{
    is_boilerplate_pattern, CandidateRecord, ExportDecl, FrozenCostModel, MatchRecord, Sexp,
    SlotRecord,
};
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, HashSet};

#[derive(Debug, Clone)]
pub struct StitchConfig {
    pub max_arity: usize,
    pub min_support: usize,
    pub min_modules: usize,
    pub max_candidates: usize,
    pub beam_expansions: usize,
    pub allow_boilerplate: bool,
}

impl Default for StitchConfig {
    fn default() -> Self {
        Self {
            max_arity: 6,
            min_support: 3,
            min_modules: 2,
            max_candidates: 100,
            beam_expansions: 600,
            allow_boilerplate: false,
        }
    }
}

/// Flattened indexed subterm node across the corpus (strictly syntactic).
#[allow(dead_code)]
#[derive(Debug, Clone)]
struct SubNode<'a> {
    decl_idx: usize,
    node_idx: usize,
    expr: &'a Sexp,
    bits: f64,
    span_start: usize,
    span_end: usize,
}

/// Strictly linear $O(|T|)$ bottom-up subnode collector (returns `(node_count, expr_bits)`).
fn collect_subnodes<'a>(
    decl_idx: usize,
    expr: &'a Sexp,
    cost: &FrozenCostModel,
    counter: &mut usize,
    out: &mut Vec<SubNode<'a>>,
) -> (usize, f64) {
    // Do NOT descend into opaque (cert ...) leaves — (C1) invariant
    if expr.is_cert() || expr.is_inst() || expr.is_irrel() {
        let _idx = *counter;
        *counter += 1;
        let bits = cost.expr_bits(expr);
        return (1, bits);
    }
    let start = *counter;
    *counter += 1;
    let mut n_nodes = 1usize;
    let mut bits = match expr {
        Sexp::Atom(s) => {
            if s.starts_with("?h") {
                2.5
            } else {
                cost.sym_bits(s)
            }
        }
        Sexp::List(v) => match expr.head() {
            Some("const") | Some("slot") | Some("bvar") | Some("lit") | Some("sort") => {
                cost.sym_bits(&expr.symbol_key())
            }
            Some("lam") | Some("forall") if v.len() >= 4 => {
                let (bn, bb) = collect_subnodes(decl_idx, &v[3], cost, counter, out);
                n_nodes += bn;
                cost.sym_bits(&expr.symbol_key()) + bb + 4.0
            }
            Some("let") if v.len() >= 5 => {
                let (vn, vb) = collect_subnodes(decl_idx, &v[3], cost, counter, out);
                let (bn, bb) = collect_subnodes(decl_idx, &v[4], cost, counter, out);
                n_nodes += vn + bn;
                cost.sym_bits(&expr.symbol_key()) + vb + bb + 4.0
            }
            Some("ac_bag") => {
                let mut bsum = cost.sym_bits(&expr.symbol_key());
                for c in v.iter().skip(2) {
                    let (cn, cb) = collect_subnodes(decl_idx, c, cost, counter, out);
                    n_nodes += cn;
                    bsum += cb + 1.5;
                }
                bsum
            }
            _ => {
                let mut bsum = cost.sym_bits(&expr.symbol_key());
                for c in v.iter().skip(1) {
                    let (cn, cb) = collect_subnodes(decl_idx, c, cost, counter, out);
                    n_nodes += cn;
                    bsum += cb + 1.0;
                }
                bsum
            }
        },
    };
    let end = *counter - 1;
    if bits < 0.0 {
        bits = 0.0;
    }
    if (2..=192).contains(&n_nodes) {
        out.push(SubNode {
            decl_idx,
            node_idx: start,
            expr,
            bits,
            span_start: start,
            span_end: end,
        });
    }
    (n_nodes, bits)
}

/// Structural signature for matching outer head & arity in Stitch.
fn shape_key(expr: &Sexp) -> Option<(String, usize)> {
    if expr.is_cert() || expr.is_inst() || expr.is_irrel() {
        return None;
    }
    match expr {
        Sexp::Atom(_) => None,
        Sexp::List(v) => match expr.head() {
            Some("const") | Some("slot") | Some("bvar") | Some("lit") | Some("sort") => None,
            Some("app") if v.len() == 3 => {
                // Distinguish constant-headed applications when possible
                let fn_key = match &v[1] {
                    Sexp::List(fv)
                        if matches!(fv.first(), Some(Sexp::Atom(h)) if h == "const") =>
                    {
                        format!("app:{}", v[1].symbol_key())
                    }
                    Sexp::List(fv) if matches!(fv.first(), Some(Sexp::Atom(h)) if h == "app") => {
                        format!("app2:{}", leftmost_head(&v[1]))
                    }
                    _ => "app".to_string(),
                };
                Some((fn_key, 2))
            }
            Some(h) => Some((h.to_string(), v.len().saturating_sub(1))),
            None => None,
        },
    }
}

fn leftmost_head(expr: &Sexp) -> String {
    let mut cur = expr;
    let mut depth = 0;
    while let Sexp::List(v) = cur {
        if matches!(v.first(), Some(Sexp::Atom(h)) if h == "app") && v.len() == 3 && depth < 12 {
            cur = &v[1];
            depth += 1;
        } else {
            break;
        }
    }
    cur.symbol_key()
}

/// A partial Stitch abstraction pattern with open hole paths and zero-copy matched subnodes.
#[derive(Debug, Clone)]
struct StitchState<'a> {
    pattern: Sexp,
    /// Open holes that can still be expanded (index -> hole name `?hK`)
    open_holes: Vec<usize>,
    /// Next fresh hole ID
    next_hole: usize,
    /// Matched corpus occurrences: (subnode_idx, hole_id -> borrowed sub-Sexp ref, ZERO cloning!)
    matches: Vec<(usize, BTreeMap<usize, &'a Sexp>)>,
    /// Optimistic branch-and-bound upper bound on MDL savings
    upper_bound: f64,
}

impl<'a> PartialEq for StitchState<'a> {
    fn eq(&self, other: &Self) -> bool {
        self.upper_bound.to_bits() == other.upper_bound.to_bits()
            && self.pattern == other.pattern
    }
}
impl<'a> Eq for StitchState<'a> {}
impl<'a> PartialOrd for StitchState<'a> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl<'a> Ord for StitchState<'a> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.upper_bound
            .partial_cmp(&other.upper_bound)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| self.matches.len().cmp(&other.matches.len()))
    }
}

fn replace_hole(expr: &Sexp, hole_name: &str, replacement: &Sexp) -> Sexp {
    match expr {
        Sexp::Atom(s) if s == hole_name => replacement.clone(),
        Sexp::Atom(_) => expr.clone(),
        Sexp::List(v) => Sexp::List(
            v.iter()
                .map(|c| replace_hole(c, hole_name, replacement))
                .collect(),
        ),
    }
}

/// Filter matches to strictly non-overlapping spans within each declaration (greedy largest-bits first),
/// and enforce `allow_single_task = false` (distinct decls >= min_support, distinct modules >= min_modules).
fn select_non_overlapping<'a>(
    matches: &[(usize, BTreeMap<usize, &'a Sexp>)],
    subnodes: &[SubNode<'a>],
    decls: &[ExportDecl],
) -> Vec<usize> {
    let mut order: Vec<usize> = (0..matches.len()).collect();
    order.sort_by(|&a, &b| {
        subnodes[matches[b].0]
            .bits
            .partial_cmp(&subnodes[matches[a].0].bits)
            .unwrap_or(std::cmp::Ordering::Equal)
    });
    let mut chosen = Vec::new();
    let mut used_spans: HashMap<usize, Vec<(usize, usize)>> = HashMap::new();
    for idx in order {
        let sn = &subnodes[matches[idx].0];
        let spans = used_spans.entry(sn.decl_idx).or_default();
        let overlaps = spans
            .iter()
            .any(|&(s, e)| !(sn.span_end < s || sn.span_start > e));
        if !overlaps {
            spans.push((sn.span_start, sn.span_end));
            chosen.push(idx);
        }
    }
    let _ = decls;
    chosen
}

fn compute_state_upper_bound<'a>(
    pattern: &Sexp,
    matches: &[(usize, BTreeMap<usize, &'a Sexp>)],
    subnodes: &[SubNode<'a>],
    cost: &FrozenCostModel,
) -> f64 {
    let mut per_decl_best: HashMap<usize, f64> = HashMap::new();
    for (sn_idx, _) in matches {
        let sn = &subnodes[*sn_idx];
        let e = per_decl_best.entry(sn.decl_idx).or_insert(0.0);
        *e += sn.bits;
    }
    let gross: f64 = per_decl_best.values().sum();
    gross - cost.expr_bits(pattern)
}

fn evaluate_candidate<'a>(
    pattern: &Sexp,
    matches: &[(usize, BTreeMap<usize, &'a Sexp>)],
    subnodes: &[SubNode<'a>],
    decls: &[ExportDecl],
    cost: &FrozenCostModel,
    cfg: &StitchConfig,
    method: &str,
    track: &str,
    k_rank: usize,
) -> Option<CandidateRecord> {
    let chosen_idxs = select_non_overlapping(matches, subnodes, decls);
    let mut distinct_decls = HashSet::new();
    let mut distinct_mods = HashSet::new();
    for &mi in &chosen_idxs {
        let d = &decls[subnodes[matches[mi].0].decl_idx];
        distinct_decls.insert(d.decl_name.clone());
        distinct_mods.insert(d.module.clone());
    }
    if distinct_decls.len() < cfg.min_support || distinct_mods.len() < cfg.min_modules {
        return None;
    }

    // Collect actually used holes in canonical order
    let mut used_holes: Vec<usize> = Vec::new();
    collect_hole_ids(pattern, &mut used_holes);
    if used_holes.len() > cfg.max_arity {
        return None;
    }

    // Canonicalize hole names to ?h0, ?h1, ...
    let mut canon_pat = pattern.clone();
    let mut remap: HashMap<usize, usize> = HashMap::new();
    for (new_id, &old_id) in used_holes.iter().enumerate() {
        remap.insert(old_id, new_id);
        if old_id != new_id {
            canon_pat = replace_hole(
                &canon_pat,
                &format!("?h{}", old_id),
                &Sexp::Atom(format!("?tmp_h{}", new_id)),
            );
        }
    }
    for new_id in 0..used_holes.len() {
        canon_pat = replace_hole(
            &canon_pat,
            &format!("?tmp_h{}", new_id),
            &Sexp::Atom(format!("?h{}", new_id)),
        );
    }

    let is_bp = is_boilerplate_pattern(&canon_pat);
    if is_bp && !cfg.allow_boilerplate {
        return None;
    }

    let mut classes = BTreeSet::new();
    canon_pat.collect_classes(&mut classes);
    let req_classes: Vec<String> = classes.into_iter().collect();

    let pat_bits = cost.expr_bits(&canon_pat);
    let header_bits = cost.abstraction_header_bits(used_holes.len(), req_classes.len());
    let call_sym_bits = cost.new_symbol_bits(k_rank);

    let mut match_records = Vec::new();
    let mut total_saved = 0.0;
    for &mi in &chosen_idxs {
        let (sn_idx, subst) = &matches[mi];
        let sn = &subnodes[*sn_idx];
        let d = &decls[sn.decl_idx];
        let mut subst_pairs = Vec::new();
        let mut args_bits = 0.0;
        for (new_id, &old_id) in used_holes.iter().enumerate() {
            if let Some(arg_expr) = subst.get(&old_id) {
                args_bits += cost.expr_bits(arg_expr) + 2.0;
                subst_pairs.push((format!("h{}", new_id), arg_expr.to_sexp_string()));
            }
        }
        let call_cost = call_sym_bits + args_bits;
        let saved = sn.bits - call_cost;
        if saved > 0.0 {
            total_saved += saved;
            match_records.push(MatchRecord {
                decl_name: d.decl_name.clone(),
                module: d.module.clone(),
                subst: subst_pairs,
                transport_wrapper: "none".to_string(),
                witness_bits: 0.0,
                saved_bits_est: saved,
            });
        }
    }

    // Re-check support strictly among positive-savings call sites
    let support_decls = match_records
        .iter()
        .map(|m| m.decl_name.as_str())
        .collect::<HashSet<&str>>()
        .len();
    let support_modules = match_records
        .iter()
        .map(|m| m.module.as_str())
        .collect::<HashSet<&str>>()
        .len();
    if support_decls < cfg.min_support || support_modules < cfg.min_modules {
        return None;
    }

    let delta_m_skel = total_saved - (pat_bits + header_bits);
    if delta_m_skel <= 0.0 {
        return None;
    }

    let slots = (0..used_holes.len())
        .map(|i| SlotRecord {
            slot: format!("h{}", i),
            type_sexp: None,
            is_prop: false,
            order: 0,
        })
        .collect();

    Some(CandidateRecord {
        candidate_id: format!("{}_{:04}", method, k_rank),
        method: method.to_string(),
        track: track.to_string(),
        pattern_sexp: canon_pat.to_sexp_string(),
        type_sexp: None,
        arity: used_holes.len(),
        slots,
        required_classes: req_classes,
        matched_decls: match_records,
        pattern_bits: pat_bits,
        delta_m_skel_est: delta_m_skel,
        support_decls,
        support_modules,
        is_boilerplate_pattern: is_bp,
        stitch_missed: false,
    })
}

fn collect_hole_ids(expr: &Sexp, out: &mut Vec<usize>) {
    match expr {
        Sexp::Atom(s) if s.starts_with("?h") => {
            if let Ok(id) = s[2..].parse::<usize>() {
                if !out.contains(&id) {
                    out.push(id);
                }
            }
        }
        Sexp::List(v) => {
            for c in v {
                collect_hole_ids(c, out);
            }
        }
        _ => {}
    }
}

/// Uncurry a curried `(app ...)` spine into `(head, vec![arg_refs...])`.
fn uncurry_spine<'a>(expr: &'a Sexp) -> (&'a Sexp, Vec<&'a Sexp>) {
    let mut args = Vec::new();
    let mut cur = expr;
    while let Sexp::List(v) = cur {
        if matches!(v.first(), Some(Sexp::Atom(h)) if h == "app") && v.len() == 3 {
            args.push(&v[2]);
            cur = &v[1];
        } else {
            break;
        }
    }
    args.reverse();
    (cur, args)
}

fn build_curried_holes(head: Sexp, start_hole: usize, n_args: usize) -> Sexp {
    let mut cur = head;
    for i in 0..n_args {
        cur = Sexp::List(vec![
            Sexp::Atom("app".to_string()),
            cur,
            Sexp::Atom(format!("?h{}", start_hole + i)),
        ]);
    }
    cur
}

/// Run exact POPL '23 top-down branch-and-bound Stitch compression over the corpus.
/// Uses uncurried application-spine expansion (matching Stitch's n-ary AST steps) and fair
/// per-bucket exploration budgets so no single high-frequency glue bucket starves the corpus.
pub fn run_stitch(
    decls: &[ExportDecl],
    exprs: &[Sexp],
    cost: &FrozenCostModel,
    cfg: &StitchConfig,
    method: &str,
    track: &str,
) -> Vec<CandidateRecord> {
    let mut subnodes = Vec::new();
    for (di, e) in exprs.iter().enumerate() {
        let mut counter = 0usize;
        collect_subnodes(di, e, cost, &mut counter, &mut subnodes);
    }

    // Group initial subnodes by outer syntactic shape key (top-down seeding), capped per bucket
    // to at most 2 highest-bit subnodes per decl (<= 600 total per bucket) for fast O(N log N) B&B.
    let mut buckets: HashMap<(String, usize), Vec<usize>> = HashMap::new();
    for (idx, sn) in subnodes.iter().enumerate() {
        if let Some(sk) = shape_key(sn.expr) {
            buckets.entry(sk).or_default().push(idx);
        }
    }

    // Sort surviving buckets by gross bit mass so top structural families are explored first
    let mut ranked_buckets: Vec<(f64, Vec<usize>)> = Vec::new();
    for ((_head, _arity), mut node_idxs) in buckets {
        let mut dset = HashSet::new();
        let mut mset = HashSet::new();
        for &ni in &node_idxs {
            let d = &decls[subnodes[ni].decl_idx];
            dset.insert(d.decl_name.as_str());
            mset.insert(d.module.as_str());
        }
        if dset.len() < cfg.min_support || mset.len() < cfg.min_modules {
            continue;
        }
        if node_idxs.len() > 600 {
            node_idxs.sort_by(|&a, &b| {
                subnodes[b]
                    .bits
                    .partial_cmp(&subnodes[a].bits)
                    .unwrap_or(std::cmp::Ordering::Equal)
            });
            let mut per_decl_cnt: HashMap<usize, usize> = HashMap::new();
            node_idxs.retain(|&ni| {
                let c = per_decl_cnt.entry(subnodes[ni].decl_idx).or_insert(0);
                *c += 1;
                *c <= 2
            });
            node_idxs.truncate(600);
        }
        let gross: f64 = node_idxs.iter().map(|&ni| subnodes[ni].bits).sum();
        ranked_buckets.push((gross, node_idxs));
    }
    ranked_buckets.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap_or(std::cmp::Ordering::Equal));
    ranked_buckets.truncate(160);

    let mut best_candidates: Vec<CandidateRecord> = Vec::new();
    let mut seen_patterns: HashSet<String> = HashSet::new();
    let per_bucket_budget = (cfg.beam_expansions / ranked_buckets.len().max(1)).clamp(16, 48);

    for (_gross, node_idxs) in ranked_buckets {
        let mut heap: BinaryHeap<StitchState<'_>> = BinaryHeap::new();
        let matches: Vec<(usize, BTreeMap<usize, &Sexp>)> = node_idxs
            .into_iter()
            .map(|ni| {
                let mut m = BTreeMap::new();
                m.insert(0, subnodes[ni].expr);
                (ni, m)
            })
            .collect();
        let pat = Sexp::Atom("?h0".to_string());
        let ub = compute_state_upper_bound(&pat, &matches, &subnodes, cost);
        heap.push(StitchState {
            pattern: pat,
            open_holes: vec![0],
            next_hole: 1,
            matches,
            upper_bound: ub,
        });

        let mut expansions = 0usize;
        while let Some(state) = heap.pop() {
            if expansions >= per_bucket_budget {
                break;
            }
            expansions += 1;

            if state.pattern.depth() >= 1 {
                if let Some(cand) = evaluate_candidate(
                    &state.pattern,
                    &state.matches,
                    &subnodes,
                    decls,
                    cost,
                    cfg,
                    method,
                    track,
                    best_candidates.len() + 1,
                ) {
                    if seen_patterns.insert(cand.pattern_sexp.clone()) {
                        best_candidates.push(cand);
                        best_candidates.sort_by(|a, b| {
                            b.delta_m_skel_est
                                .partial_cmp(&a.delta_m_skel_est)
                                .unwrap_or(std::cmp::Ordering::Equal)
                        });
                        if best_candidates.len() > cfg.max_candidates {
                            best_candidates.truncate(cfg.max_candidates);
                        }
                    }
                }
            }

            let Some(&hole_id) = state.open_holes.first() else {
                continue;
            };
            let rest_holes: Vec<usize> = state.open_holes[1..].to_vec();

            // Partition matched values at `hole_id` by atomic uncurried spine `(head, n_args)` or leaf!
            let mut child_groups: HashMap<String, Vec<usize>> = HashMap::new();
            for (mi, (_sn_idx, subst)) in state.matches.iter().enumerate() {
                if let Some(&val) = subst.get(&hole_id) {
                    if val.is_cert() {
                        continue; // (C1): never expand inside opaque cert
                    }
                    let tag = match val {
                        Sexp::Atom(a) => format!("A:{}", a),
                        Sexp::List(v) => match val.head() {
                            Some("const") | Some("slot") | Some("bvar") | Some("lit")
                            | Some("sort") | Some("inst") | Some("irrel") => {
                                format!("L:{}", val.to_sexp_string())
                            }
                            Some("app") => {
                                let (hd, args) = uncurry_spine(val);
                                if args.len() <= cfg.max_arity + 2 {
                                    format!("S:{}:{}", hd.to_sexp_string(), args.len())
                                } else {
                                    format!("C:app:{}", v.len())
                                }
                            }
                            Some(h) => format!("C:{}:{}", h, v.len()),
                            None => continue,
                        },
                    };
                    child_groups.entry(tag).or_default().push(mi);
                }
            }

            for (tag, group_mis) in child_groups {
                let mut dset = HashSet::new();
                let mut mset = HashSet::new();
                for &mi in &group_mis {
                    let d = &decls[subnodes[state.matches[mi].0].decl_idx];
                    dset.insert(d.decl_name.as_str());
                    mset.insert(d.module.as_str());
                }
                if dset.len() < cfg.min_support || mset.len() < cfg.min_modules {
                    continue;
                }

                let rep = *state.matches[group_mis[0]].1.get(&hole_id).unwrap();
                let (replacement, new_open, new_next_hole, spine_mode) =
                    if tag.starts_with("A:") || tag.starts_with("L:") {
                        (rep.clone(), rest_holes.clone(), state.next_hole, 0usize)
                    } else if tag.starts_with("S:") {
                        let (hd, args) = uncurry_spine(rep);
                        let n_args = args.len();
                        if rest_holes.len() + n_args > cfg.max_arity + 2 {
                            continue;
                        }
                        let repl = build_curried_holes(hd.clone(), state.next_hole, n_args);
                        let mut nxt_open: Vec<usize> =
                            (state.next_hole..state.next_hole + n_args).collect();
                        nxt_open.extend_from_slice(&rest_holes);
                        (repl, nxt_open, state.next_hole + n_args, 2usize)
                    } else if let Sexp::List(rv) = rep {
                        let n_args = rv.len().saturating_sub(1);
                        if rest_holes.len() + n_args > cfg.max_arity + 2 {
                            continue;
                        }
                        let mut list_items = Vec::with_capacity(rv.len());
                        list_items.push(rv[0].clone());
                        let mut next_h = state.next_hole;
                        let mut added_holes = Vec::new();
                        for arg_i in 1..rv.len() {
                            if matches!(rep.head(), Some("lam") | Some("forall") | Some("let"))
                                && arg_i == 1
                            {
                                list_items.push(rv[1].clone());
                                continue;
                            }
                            let hid = next_h;
                            next_h += 1;
                            added_holes.push(hid);
                            list_items.push(Sexp::Atom(format!("?h{}", hid)));
                        }
                        let mut nxt_open = added_holes;
                        nxt_open.extend_from_slice(&rest_holes);
                        (Sexp::List(list_items), nxt_open, next_h, 1usize)
                    } else {
                        continue;
                    };

                let new_pat = replace_hole(&state.pattern, &format!("?h{}", hole_id), &replacement);
                let mut new_matches = Vec::with_capacity(group_mis.len());
                let mut valid = true;
                for &mi in &group_mis {
                    let (sn_idx, old_subst) = &state.matches[mi];
                    let mut ns = old_subst.clone();
                    let val = ns.remove(&hole_id).unwrap();
                    if spine_mode == 2 {
                        let (_vhd, vargs) = uncurry_spine(val);
                        for (k, arg_ref) in vargs.into_iter().enumerate() {
                            ns.insert(state.next_hole + k, arg_ref);
                        }
                    } else if spine_mode == 1 {
                        if let Sexp::List(vv) = val {
                            let mut cur_h = state.next_hole;
                            for arg_i in 1..vv.len() {
                                if matches!(rep.head(), Some("lam") | Some("forall") | Some("let"))
                                    && arg_i == 1
                                {
                                    continue;
                                }
                                ns.insert(cur_h, &vv[arg_i]);
                                cur_h += 1;
                            }
                        } else {
                            valid = false;
                            break;
                        }
                    }
                    new_matches.push((*sn_idx, ns));
                }
                if !valid {
                    continue;
                }
                let ub = compute_state_upper_bound(&new_pat, &new_matches, &subnodes, cost);
                if ub <= 0.0 {
                    continue;
                }
                heap.push(StitchState {
                    pattern: new_pat,
                    open_holes: new_open,
                    next_hole: new_next_hole,
                    matches: new_matches,
                    upper_bound: ub,
                });
            }

            // Branch 2: Freeze current hole
            if !rest_holes.is_empty() {
                heap.push(StitchState {
                    pattern: state.pattern.clone(),
                    open_holes: rest_holes,
                    next_hole: state.next_hole,
                    matches: state.matches.clone(),
                    upper_bound: state.upper_bound - 0.1,
                });
            }

            // Branch 3: Non-linear variable reuse
            if state.next_hole >= 2 {
                let mut existing_holes = Vec::new();
                collect_hole_ids(&state.pattern, &mut existing_holes);
                for prev_h in existing_holes {
                    if prev_h == hole_id {
                        continue;
                    }
                    let matched_eq: Vec<(usize, BTreeMap<usize, &Sexp>)> = state
                        .matches
                        .iter()
                        .filter(|(_, s)| {
                            matches!((s.get(&prev_h), s.get(&hole_id)), (Some(a), Some(b)) if *a == *b)
                        })
                        .map(|(sn, s)| {
                            let mut ns = s.clone();
                            ns.remove(&hole_id);
                            (*sn, ns)
                        })
                        .collect();
                    let mut dset = HashSet::new();
                    let mut mset = HashSet::new();
                    for (ni, _) in &matched_eq {
                        let d = &decls[subnodes[*ni].decl_idx];
                        dset.insert(d.decl_name.as_str());
                        mset.insert(d.module.as_str());
                    }
                    if dset.len() >= cfg.min_support && mset.len() >= cfg.min_modules {
                        let merged_pat = replace_hole(
                            &state.pattern,
                            &format!("?h{}", hole_id),
                            &Sexp::Atom(format!("?h{}", prev_h)),
                        );
                        let ub =
                            compute_state_upper_bound(&merged_pat, &matched_eq, &subnodes, cost);
                        if ub > 0.0 {
                            heap.push(StitchState {
                                pattern: merged_pat,
                                open_holes: state.open_holes[1..].to_vec(),
                                next_hole: state.next_hole,
                                matches: matched_eq,
                                upper_bound: ub,
                            });
                        }
                    }
                }
            }
        }
    }

    // Re-number final candidate IDs deterministically
    for (i, c) in best_candidates.iter_mut().enumerate() {
        c.candidate_id = format!("{}_{:04}", method, i + 1);
    }
    best_candidates
}

/// Flat syntactic pairwise/bucket LGG baseline (`b2_lgg`, QUiVER-style without equality saturation).
pub fn run_flat_lgg(
    decls: &[ExportDecl],
    exprs: &[Sexp],
    cost: &FrozenCostModel,
    cfg: &StitchConfig,
    track: &str,
) -> Vec<CandidateRecord> {
    let mut subnodes = Vec::new();
    for (di, e) in exprs.iter().enumerate() {
        let mut counter = 0usize;
        collect_subnodes(di, e, cost, &mut counter, &mut subnodes);
    }

    let mut buckets: HashMap<(String, usize), Vec<usize>> = HashMap::new();
    for (idx, sn) in subnodes.iter().enumerate() {
        if sn.expr.depth() >= 1 {
            if let Some(sk) = shape_key(sn.expr) {
                buckets.entry(sk).or_default().push(idx);
            }
        }
    }

    let mut candidates = Vec::new();
    let mut seen = HashSet::new();

    for ((_h, _a), idxs) in buckets {
        if idxs.len() < cfg.min_support {
            continue;
        }
        // Compute syntactic LGG across top-scoring representatives from distinct declarations
        let mut by_decl: HashMap<usize, usize> = HashMap::new();
        for &ni in &idxs {
            let d = subnodes[ni].decl_idx;
            by_decl
                .entry(d)
                .and_modify(|cur| {
                    if subnodes[ni].bits > subnodes[*cur].bits {
                        *cur = ni;
                    }
                })
                .or_insert(ni);
        }
        let mut reps: Vec<usize> = by_decl.into_values().collect();
        if reps.len() < cfg.min_support {
            continue;
        }
        reps.sort_by(|&a, &b| {
            subnodes[b]
                .bits
                .partial_cmp(&subnodes[a].bits)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        reps.truncate(24);

        // Pairwise syntactic LGG seeding + multi-match verification across bucket
        for i in 0..reps.len().min(8) {
            for j in (i + 1)..reps.len().min(12) {
                let mut pair_map: HashMap<(Sexp, Sexp), usize> = HashMap::new();
                let pat = syntactic_lgg(
                    subnodes[reps[i]].expr,
                    subnodes[reps[j]].expr,
                    &mut pair_map,
                    cfg.max_arity,
                );
                if pat.depth() < 1 || pair_map.len() > cfg.max_arity {
                    continue;
                }
                let pat_s = pat.to_sexp_string();
                if !seen.insert(pat_s) {
                    continue;
                }
                // Match pattern against all subnodes in bucket (zero-copy &'a Sexp!)
                let mut matches = Vec::new();
                for &ni in &idxs {
                    let mut subst = BTreeMap::new();
                    if match_pattern(&pat, subnodes[ni].expr, &mut subst) {
                        matches.push((ni, subst));
                    }
                }
                if let Some(cand) = evaluate_candidate(
                    &pat,
                    &matches,
                    &subnodes,
                    decls,
                    cost,
                    cfg,
                    "b2_lgg",
                    track,
                    candidates.len() + 1,
                ) {
                    candidates.push(cand);
                }
            }
        }
    }

    candidates.sort_by(|a, b| {
        b.delta_m_skel_est
            .partial_cmp(&a.delta_m_skel_est)
            .unwrap_or(std::cmp::Ordering::Equal)
    });
    candidates.truncate(cfg.max_candidates);
    for (i, c) in candidates.iter_mut().enumerate() {
        c.candidate_id = format!("b2_lgg_{:04}", i + 1);
    }
    candidates
}

fn syntactic_lgg(
    a: &Sexp,
    b: &Sexp,
    pair_map: &mut HashMap<(Sexp, Sexp), usize>,
    max_holes: usize,
) -> Sexp {
    if a == b {
        return a.clone();
    }
    if !a.is_cert() && !b.is_cert() {
        if let (Sexp::List(va), Sexp::List(vb)) = (a, b) {
            if va.len() == vb.len() && !va.is_empty() && va[0] == vb[0] {
                // Keep const/inst/irrel/slot atomic
                if !matches!(
                    a.head(),
                    Some("const")
                        | Some("slot")
                        | Some("bvar")
                        | Some("lit")
                        | Some("sort")
                        | Some("inst")
                        | Some("irrel")
                ) {
                    let mut out = Vec::with_capacity(va.len());
                    out.push(va[0].clone());
                    for k in 1..va.len() {
                        out.push(syntactic_lgg(&va[k], &vb[k], pair_map, max_holes));
                    }
                    return Sexp::List(out);
                }
            }
        }
    }
    let key = (a.clone(), b.clone());
    let next_id = pair_map.len();
    let id = *pair_map.entry(key).or_insert(next_id);
    Sexp::Atom(format!("?h{}", id))
}

pub fn match_pattern<'a>(
    pat: &Sexp,
    target: &'a Sexp,
    subst: &mut BTreeMap<usize, &'a Sexp>,
) -> bool {
    match pat {
        Sexp::Atom(s) if s.starts_with("?h") => {
            if let Ok(hid) = s[2..].parse::<usize>() {
                if let Some(prev) = subst.get(&hid) {
                    return *prev == target;
                }
                subst.insert(hid, target);
                return true;
            }
            false
        }
        Sexp::Atom(s) => matches!(target, Sexp::Atom(t) if t == s),
        Sexp::List(pv) => match target {
            Sexp::List(tv) if pv.len() == tv.len() => pv
                .iter()
                .zip(tv.iter())
                .all(|(p, t)| match_pattern(p, t, subst)),
            _ => false,
        },
    }
}
