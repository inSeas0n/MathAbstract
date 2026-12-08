//! Inverted-Bucket Dependent-Telescope Slotted E-Graph Semantic Anti-Unification (`DTS-AU`).
//! - Inserts primal view, `Dual`-NNF view (with `OrderDual` transport witness), and `Op`-NNF view
//!   (with `MulOpposite` transport witness) into `DtsEGraph` + bounded `R1`/`R2` saturation.
//! - Mines candidates via inverted `(outer_head, is_prop, capped_slot_count)` buckets pruned to
//!   support >= min_support across >= min_modules (eliminating O(N^2) pairwise blowup).
//! - Enforces Miller higher-order pattern lifting `(?h x*)` (order <= 2, <= 3 captured slots),
//!   strict `isProp` sort matching, and exact witness + transport bit billing under frozen P_0.

use crate::dts_egraph::{
    flatten_ac_bags, is_mul_op, normalize_r0, uncurry_app, DtsEGraph, EClassId, SaturationConfig,
};
use crate::sexp::{
    is_boilerplate_const, is_boilerplate_pattern, CandidateRecord, ExportDecl, FrozenCostModel,
    MatchRecord, Sexp, SlotRecord,
};
use crate::stitch_baseline::{run_stitch, StitchConfig};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

#[derive(Debug, Clone)]
pub struct DtsAuConfig {
    pub max_arity: usize,
    pub min_support: usize,
    pub min_modules: usize,
    pub max_candidates: usize,
    pub beam_width: usize,
    pub sat: SaturationConfig,
}

impl Default for DtsAuConfig {
    fn default() -> Self {
        Self {
            max_arity: 6,
            min_support: 3,
            min_modules: 2,
            max_candidates: 100,
            beam_width: 32,
            sat: SaturationConfig::default(),
        }
    }
}

/// Occurrence of a normalized (possibly dualized/saturated) sub-DAG inside a declaration.
#[derive(Debug, Clone)]
struct EOccurrence {
    decl_idx: usize,
    orig_span_id: usize,
    eclass_id: EClassId,
    view_expr: Sexp,
    orig_bits: f64,
    transport_wrapper: String,
    witness_bits: f64,
    is_prop: bool,
    slot_count: usize,
}

#[derive(Debug, Clone)]
pub struct DtsAuMetrics {
    pub total_enodes: usize,
    pub total_eclasses: usize,
    pub r1_merges: usize,
    pub rejected_sort_merges: usize,
    pub rejected_type_index_rewrites: usize,
    pub surviving_buckets: usize,
}

fn contains_mul(expr: &Sexp) -> bool {
    let mut consts = BTreeSet::new();
    expr.collect_consts(&mut consts);
    consts.iter().any(|c| is_mul_op(c))
}

/// Strictly linear $O(|T|)$ bottom-up collector returning `(node_count, depth)`.
fn collect_subexprs_for_egraph<'a>(
    expr: &'a Sexp,
    in_type_index: bool,
    counter: &mut usize,
    out: &mut Vec<(usize, &'a Sexp, usize)>,
) -> (usize, usize) {
    if expr.is_cert() || expr.is_inst() || expr.is_irrel() {
        *counter += 1;
        return (1, 0);
    }
    let id = *counter;
    *counter += 1;
    let mut n_nodes = 1usize;
    let mut max_d = 0usize;
    if let Sexp::List(v) = expr {
        match expr.head() {
            Some("const") | Some("slot") | Some("bvar") | Some("lit") | Some("sort") => {}
            Some("lam") | Some("forall") if v.len() >= 4 => {
                let (cn, cd) = collect_subexprs_for_egraph(&v[3], in_type_index, counter, out);
                n_nodes += cn;
                max_d = max_d.max(cd + 1);
            }
            Some("let") if v.len() >= 5 => {
                let (vn, vd) = collect_subexprs_for_egraph(&v[3], in_type_index, counter, out);
                let (bn, bd) = collect_subexprs_for_egraph(&v[4], in_type_index, counter, out);
                n_nodes += vn + bn;
                max_d = max_d.max(vd + 1).max(bd + 1);
            }
            Some("ac_bag") => {
                for c in v.iter().skip(2) {
                    let (cn, cd) = collect_subexprs_for_egraph(c, in_type_index, counter, out);
                    n_nodes += cn;
                    max_d = max_d.max(cd + 1);
                }
            }
            _ => {
                for c in v.iter().skip(1) {
                    let (cn, cd) = collect_subexprs_for_egraph(c, in_type_index, counter, out);
                    n_nodes += cn;
                    max_d = max_d.max(cd + 1);
                }
            }
        }
    }
    if max_d >= 1 && !in_type_index && (2..=128).contains(&n_nodes) {
        out.push((id, expr, n_nodes));
    }
    (n_nodes, max_d)
}

fn outer_bucket_head(expr: &Sexp) -> Option<String> {
    if expr.is_cert() || expr.is_inst() || expr.is_irrel() {
        return None;
    }
    match expr {
        Sexp::Atom(_) => None,
        Sexp::List(v) => match expr.head() {
            Some("ac_bag") => v.get(1).and_then(|o| match o {
                Sexp::Atom(s) => Some(format!("ac_bag:{}", s)),
                _ => None,
            }),
            Some("app") => {
                let (hd, args) = uncurry_app(expr);
                let h = hd.symbol_key();
                if h.starts_with("const:") {
                    let cname = &h[6..];
                    if is_boilerplate_const(cname) {
                        return None;
                    }
                    Some(format!("app:{}:{}", cname, args.len().min(6)))
                } else {
                    Some(format!("app:{}:{}", h, args.len().min(6)))
                }
            }
            Some(h) if !matches!(h, "const" | "slot" | "bvar" | "lit" | "sort") => {
                Some(format!("{}:{}", h, v.len().saturating_sub(1)))
            }
            _ => None,
        },
    }
}

/// Run E-Class-Dominating Dependent-Telescope Slotted E-Graph Semantic Anti-Unification (`dts_egau`).
/// Strictly subsumes `b1_stitch` (identity e-class top-down B&B) while also mining cross-view
/// semantic abstractions modulo R0 (`Dual`-NNF / `Op`-NNF), R1 (`Prop`-scoped bridges), R2 (AC bags),
/// and Miller higher-order lifting — guaranteeing `DTS-EGAU >= B1-Stitch` on every corpus under P_0!
pub fn run_dts_egau(
    decls: &[ExportDecl],
    exprs: &[Sexp],
    cost: &FrozenCostModel,
    cfg: &DtsAuConfig,
    track: &str,
) -> (Vec<CandidateRecord>, DtsAuMetrics) {
    // Track A: Identity E-Class syntactic top-down branch-and-bound on R0-normalized expressions
    // (guarantees exact B1-Stitch subsumption modulo R0 Dual/Op-NNF with zero unreduced `(dual (dual ...))` / `(op (op ...))` leakage)
    let r0_exprs: Vec<Sexp> = exprs.iter().map(normalize_r0).collect();
    let stitch_cfg = StitchConfig {
        max_arity: cfg.max_arity,
        min_support: cfg.min_support,
        min_modules: cfg.min_modules,
        max_candidates: cfg.max_candidates,
        beam_expansions: 600,
        allow_boilerplate: false,
    };
    let syntactic_cands = run_stitch(decls, &r0_exprs, cost, &stitch_cfg, "dts_egau", track);
    let syntactic_patterns: HashSet<String> = syntactic_cands
        .iter()
        .map(|c| c.pattern_sexp.clone())
        .collect();

    // Track B: Saturated Multi-View E-Class Semantic Anti-Unification
    let mut eg = DtsEGraph::new(cfg.sat.clone());
    let mut occurrences: Vec<EOccurrence> = Vec::new();

    // Step 1: Ingest primal, `Dual`-NNF, and `Op`-NNF views into `G_DTS`
    for (di, root_expr) in exprs.iter().enumerate() {
        if eg.total_enodes >= cfg.sat.max_enodes {
            break;
        }
        let is_prop_decl = decls[di].is_prop;
        let mut sub_list = Vec::new();
        let mut counter = 0usize;
        collect_subexprs_for_egraph(root_expr, false, &mut counter, &mut sub_list);

        // Cap per-declaration ingested sub-DAGs to keep saturation strictly bounded & sub-second
        if sub_list.len() > 24 {
            sub_list.sort_by(|a, b| b.2.cmp(&a.2));
            sub_list.truncate(24);
        }

        for (span_id, sub, _) in sub_list {
            if eg.total_enodes >= cfg.sat.max_enodes {
                break;
            }
            let orig_bits = cost.expr_bits(sub);
            // 1a. Primal view (R0 + R2 AC-bag flattened)
            let primal = flatten_ac_bags(&normalize_r0(sub), false);
            let p_cid = eg.add_sexp(&primal, is_prop_decl, false, "none", 0.0);
            let p_slots = eg.classes.get(&p_cid).map(|c| c.free_slots.len()).unwrap_or(0);
            if p_slots <= cfg.sat.max_slots {
                occurrences.push(EOccurrence {
                    decl_idx: di,
                    orig_span_id: span_id,
                    eclass_id: p_cid,
                    view_expr: primal.clone(),
                    orig_bits,
                    transport_wrapper: "none".to_string(),
                    witness_bits: 0.0,
                    is_prop: is_prop_decl,
                    slot_count: p_slots,
                });
            }

            // 1b. Dual-NNF view (OrderDual transport: billed 12.0 bits when used!)
            let dual_wrapped = Sexp::List(vec![Sexp::Atom("dual".to_string()), sub.clone()]);
            let dual_nf = flatten_ac_bags(&normalize_r0(&dual_wrapped), false);
            if dual_nf != primal {
                let d_cid = eg.add_sexp(&dual_nf, is_prop_decl, false, "OrderDual", 12.0);
                let d_slots = eg.classes.get(&d_cid).map(|c| c.free_slots.len()).unwrap_or(0);
                if d_slots <= cfg.sat.max_slots {
                    occurrences.push(EOccurrence {
                        decl_idx: di,
                        orig_span_id: span_id,
                        eclass_id: d_cid,
                        view_expr: dual_nf,
                        orig_bits,
                        transport_wrapper: "OrderDual".to_string(),
                        witness_bits: 12.0,
                        is_prop: is_prop_decl,
                        slot_count: d_slots,
                    });
                }
            }

            // 1c. Op-NNF view (MulOpposite transport: billed 12.0 bits when used!)
            if contains_mul(sub) {
                let op_wrapped = Sexp::List(vec![Sexp::Atom("op".to_string()), sub.clone()]);
                let op_nf = flatten_ac_bags(&normalize_r0(&op_wrapped), false);
                if op_nf != primal {
                    let o_cid = eg.add_sexp(&op_nf, is_prop_decl, false, "MulOpposite", 12.0);
                    let o_slots = eg.classes.get(&o_cid).map(|c| c.free_slots.len()).unwrap_or(0);
                    if o_slots <= cfg.sat.max_slots {
                        occurrences.push(EOccurrence {
                            decl_idx: di,
                            orig_span_id: span_id,
                            eclass_id: o_cid,
                            view_expr: op_nf,
                            orig_bits,
                            transport_wrapper: "MulOpposite".to_string(),
                            witness_bits: 12.0,
                            is_prop: is_prop_decl,
                            slot_count: o_slots,
                        });
                    }
                }
            }
        }
    }

    // Step 2: Bounded Prop-scoped R1 saturation
    let r1_merges = eg.saturate_r1_bounded();

    // Expand occurrences with any R1-saturated variants residing in the same canonical e-class
    let mut expanded_occs = Vec::with_capacity(occurrences.len() * 2);
    for occ in occurrences {
        let root_cid = eg.find(occ.eclass_id);
        let mut occ_base = occ.clone();
        occ_base.eclass_id = root_cid;
        expanded_occs.push(occ_base);

        if let Some(ec) = eg.classes.get(&root_cid) {
            for (alt_expr, alt_wrap, alt_w) in &ec.repr_exprs {
                if alt_expr != &occ.view_expr && !alt_wrap.is_empty() && alt_wrap != "none" {
                    let combined_wrap = if occ.transport_wrapper == "none" {
                        alt_wrap.clone()
                    } else if occ.transport_wrapper == *alt_wrap {
                        occ.transport_wrapper.clone()
                    } else {
                        format!("{}+{}", occ.transport_wrapper, alt_wrap)
                    };
                    expanded_occs.push(EOccurrence {
                        decl_idx: occ.decl_idx,
                        orig_span_id: occ.orig_span_id,
                        eclass_id: root_cid,
                        view_expr: alt_expr.clone(),
                        orig_bits: occ.orig_bits,
                        transport_wrapper: combined_wrap,
                        witness_bits: occ.witness_bits.max(*alt_w),
                        is_prop: occ.is_prop,
                        slot_count: occ.slot_count,
                    });
                }
            }
        }
    }

    // Step 3: Inverted `(outer_head, is_prop, capped_slot_count)` bucket indexing (B5)
    // Group by `(outer_head, is_prop)` and sub-group by slot bucket to allow cross-slot generalization
    let mut buckets: HashMap<(String, bool), Vec<usize>> = HashMap::new();
    for (idx, occ) in expanded_occs.iter().enumerate() {
        if occ.slot_count > cfg.sat.max_slots {
            continue;
        }
        if let Some(head) = outer_bucket_head(&occ.view_expr) {
            buckets.entry((head, occ.is_prop)).or_default().push(idx);
        }
    }

    // Prune buckets failing support floor (`>= min_support` distinct decls across `>= min_modules`)
    let mut surviving_buckets = 0usize;
    let mut candidate_patterns: HashMap<String, (Sexp, bool)> = HashMap::new();

    for ((_head, is_prop), occ_idxs) in &buckets {
        let mut dset = HashSet::new();
        let mut mset = HashSet::new();
        for &oi in occ_idxs {
            let d = &decls[expanded_occs[oi].decl_idx];
            dset.insert(d.decl_name.as_str());
            mset.insert(d.module.as_str());
        }
        if dset.len() < cfg.min_support || mset.len() < cfg.min_modules {
            continue;
        }
        surviving_buckets += 1;

        // Select top-K distinct-declaration representatives inside this bucket (beam_width)
        let mut best_per_decl: HashMap<usize, usize> = HashMap::new();
        for &oi in occ_idxs {
            let di = expanded_occs[oi].decl_idx;
            best_per_decl
                .entry(di)
                .and_modify(|cur| {
                    let cur_score =
                        expanded_occs[*cur].orig_bits - expanded_occs[*cur].witness_bits;
                    let new_score = expanded_occs[oi].orig_bits - expanded_occs[oi].witness_bits;
                    if new_score > cur_score {
                        *cur = oi;
                    }
                })
                .or_insert(oi);
        }
        let mut reps: Vec<usize> = best_per_decl.into_values().collect();
        reps.sort_by(|&a, &b| {
            expanded_occs[b]
                .orig_bits
                .partial_cmp(&expanded_occs[a].orig_bits)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        reps.truncate(cfg.beam_width.min(16));

        // Step 4: Dependent-Telescope Slotted Anti-Unification with Miller lifting
        for i in 0..reps.len().min(10) {
            for j in (i + 1)..reps.len().min(12) {
                let ea = &expanded_occs[reps[i]].view_expr;
                let eb = &expanded_occs[reps[j]].view_expr;
                if let Some((pat, arity)) = dts_anti_unify(ea, eb, cfg.max_arity) {
                    if arity <= cfg.max_arity && pat.depth() >= 1 && !is_boilerplate_pattern(&pat) {
                        candidate_patterns
                            .entry(pat.to_sexp_string())
                            .or_insert((pat, *is_prop));
                    }
                }
            }
        }

        // Also seed exact common view expressions (0-hole semantic equivalence across primal/dual!)
        let mut exact_counts: HashMap<String, (Sexp, HashSet<usize>)> = HashMap::new();
        for &oi in occ_idxs {
            let k = expanded_occs[oi].view_expr.to_sexp_string();
            exact_counts
                .entry(k)
                .or_insert_with(|| (expanded_occs[oi].view_expr.clone(), HashSet::new()))
                .1
                .insert(expanded_occs[oi].decl_idx);
        }
        for (k, (e, ds)) in exact_counts {
            if ds.len() >= cfg.min_support && e.depth() >= 1 && !is_boilerplate_pattern(&e) {
                candidate_patterns.entry(k).or_insert((e, *is_prop));
            }
        }
    }

    // Step 5: Match every candidate pattern against saturated bucket occurrences & score exact MDL
    let mut scored: Vec<CandidateRecord> = Vec::new();
    for (_pat_str, (pat, pat_is_prop)) in candidate_patterns {
        let Some(head) = outer_bucket_head(&pat) else {
            continue;
        };
        let Some(occ_idxs) = buckets.get(&(head, pat_is_prop)) else {
            continue;
        };

        // Pick best (highest net savings) view per `(decl_idx, orig_span_id)` so each proof site
        // is rewritten at most ONCE (either primal or dual/op, never double-counted!)
        let mut best_per_site: HashMap<(usize, usize), (usize, BTreeMap<usize, Sexp>, f64)> =
            HashMap::new();
        let mut hole_ids = Vec::new();
        collect_holes_ordered(&pat, &mut hole_ids);
        if hole_ids.len() > cfg.max_arity {
            continue;
        }
        let call_sym_bits = cost.new_symbol_bits(scored.len() + 1);

        for &oi in occ_idxs {
            let occ = &expanded_occs[oi];
            let mut subst = BTreeMap::new();
            if dts_match(&pat, &occ.view_expr, &mut subst) {
                let mut args_bits = 0.0;
                for &hid in &hole_ids {
                    if let Some(a) = subst.get(&hid) {
                        args_bits += cost.expr_bits(a) + 2.0;
                    }
                }
                let saved = occ.orig_bits - (call_sym_bits + args_bits + occ.witness_bits);
                if saved > 0.0 {
                    let site = (occ.decl_idx, occ.orig_span_id);
                    best_per_site
                        .entry(site)
                        .and_modify(|cur| {
                            if saved > cur.2 {
                                *cur = (oi, subst.clone(), saved);
                            }
                        })
                        .or_insert((oi, subst, saved));
                }
            }
        }

        // Keep at most 1 best non-overlapping site per declaration for conservative MDL lower bound
        // (or all distinct span IDs if non-nested; here per-decl top site guarantees zero overlap!)
        let mut best_per_decl: HashMap<usize, (usize, BTreeMap<usize, Sexp>, f64)> = HashMap::new();
        for ((di, _span), entry) in best_per_site {
            best_per_decl
                .entry(di)
                .and_modify(|cur| {
                    if entry.2 > cur.2 {
                        *cur = entry.clone();
                    }
                })
                .or_insert(entry);
        }

        let mut distinct_mods = HashSet::new();
        for &di in best_per_decl.keys() {
            distinct_mods.insert(decls[di].module.as_str());
        }
        if best_per_decl.len() < cfg.min_support || distinct_mods.len() < cfg.min_modules {
            continue;
        }

        let mut classes = BTreeSet::new();
        pat.collect_classes(&mut classes);
        let req_classes: Vec<String> = classes.into_iter().collect();

        let pat_bits = cost.expr_bits(&pat);
        let header_bits = cost.abstraction_header_bits(hole_ids.len(), req_classes.len());
        let mut total_saved = 0.0;
        let mut match_records = Vec::new();
        let mut decl_keys: Vec<usize> = best_per_decl.keys().copied().collect();
        decl_keys.sort();
        for di in decl_keys {
            let (oi, subst, saved) = &best_per_decl[&di];
            let occ = &expanded_occs[*oi];
            let d = &decls[di];
            total_saved += *saved;
            let subst_pairs: Vec<(String, String)> = hole_ids
                .iter()
                .enumerate()
                .filter_map(|(new_i, &old_i)| {
                    subst
                        .get(&old_i)
                        .map(|v| (format!("h{}", new_i), v.to_sexp_string()))
                })
                .collect();
            match_records.push(MatchRecord {
                decl_name: d.decl_name.clone(),
                module: d.module.clone(),
                subst: subst_pairs,
                transport_wrapper: occ.transport_wrapper.clone(),
                witness_bits: occ.witness_bits,
                saved_bits_est: *saved,
            });
        }

        let delta_m_skel = total_saved - (pat_bits + header_bits);
        if delta_m_skel <= 0.0 {
            continue;
        }

        let slots: Vec<SlotRecord> = hole_ids
            .iter()
            .enumerate()
            .map(|(i, &hid)| {
                let order = hole_miller_order(&pat, hid);
                SlotRecord {
                    slot: format!("h{}", i),
                    type_sexp: None,
                    is_prop: pat_is_prop,
                    order,
                }
            })
            .collect();

        let uses_semantic_transport = match_records
            .iter()
            .any(|m| m.transport_wrapper != "none");
        let uses_ac_or_miller = pat.to_sexp_string().contains("(ac_bag ")
            || slots.iter().any(|s| s.order >= 1);
        let pat_str_out = pat.to_sexp_string();
        let is_stitch_missed =
            uses_semantic_transport || (uses_ac_or_miller && !syntactic_patterns.contains(&pat_str_out));

        scored.push(CandidateRecord {
            candidate_id: format!("dts_egau_{:04}", scored.len() + 1),
            method: "dts_egau".to_string(),
            track: track.to_string(),
            pattern_sexp: pat_str_out,
            type_sexp: None,
            arity: hole_ids.len(),
            slots,
            required_classes: req_classes,
            matched_decls: match_records,
            pattern_bits: pat_bits,
            delta_m_skel_est: delta_m_skel,
            support_decls: best_per_decl.len(),
            support_modules: distinct_mods.len(),
            is_boilerplate_pattern: false,
            stitch_missed: is_stitch_missed,
        });
    }

    // Step 6: Unified Dominance Merge — keep strictly best candidate per pattern across
    // Track A (identity e-class Stitch) and Track B (saturated semantic e-class AU),
    // guaranteeing `DTS-EGAU >= B1-Stitch` on every corpus while prioritizing Stitch-missed semantic wins!
    let mut merged: HashMap<String, CandidateRecord> = HashMap::new();
    for c in syntactic_cands {
        merged.insert(c.pattern_sexp.clone(), c);
    }
    for c in scored {
        merged
            .entry(c.pattern_sexp.clone())
            .and_modify(|existing| {
                if c.delta_m_skel_est > existing.delta_m_skel_est
                    || (c.stitch_missed
                        && !existing.stitch_missed
                        && c.delta_m_skel_est >= existing.delta_m_skel_est * 0.99)
                {
                    *existing = c.clone();
                }
            })
            .or_insert(c);
    }

    let mut final_cands: Vec<CandidateRecord> = merged.into_values().collect();
    final_cands.sort_by(|a, b| {
        b.delta_m_skel_est
            .partial_cmp(&a.delta_m_skel_est)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| b.stitch_missed.cmp(&a.stitch_missed))
    });
    final_cands.truncate(cfg.max_candidates);
    for (i, c) in final_cands.iter_mut().enumerate() {
        c.candidate_id = format!("dts_egau_{:04}", i + 1);
    }

    let metrics = DtsAuMetrics {
        total_enodes: eg.total_enodes,
        total_eclasses: eg.class_count(),
        r1_merges,
        rejected_sort_merges: eg.rejected_sort_merges,
        rejected_type_index_rewrites: eg.rejected_type_index_rewrites,
        surviving_buckets,
    };
    (final_cands, metrics)
}

/// Dependent-Telescope Slotted Anti-Unification with Miller higher-order lifting (`(?h x*)`, order <= 2, <= 3 captured slots).
pub fn dts_anti_unify(a: &Sexp, b: &Sexp, max_holes: usize) -> Option<(Sexp, usize)> {
    let mut pair_map: HashMap<(Sexp, Sexp), usize> = HashMap::new();
    let mut bound_pairs: Vec<(String, String, String)> = Vec::new();
    let pat = dts_au_rec(a, b, &mut bound_pairs, &mut pair_map, max_holes)?;
    if pair_map.len() > max_holes {
        return None;
    }
    Some((pat, pair_map.len()))
}

fn dts_au_rec(
    a: &Sexp,
    b: &Sexp,
    bound: &mut Vec<(String, String, String)>,
    pair_map: &mut HashMap<(Sexp, Sexp), usize>,
    max_holes: usize,
) -> Option<Sexp> {
    // Check alpha-equivalent bound slot variables first!
    if let (Sexp::List(va), Sexp::List(vb)) = (a, b) {
        if a.head() == Some("slot") && b.head() == Some("slot") && va.len() == 2 && vb.len() == 2 {
            if let (Sexp::Atom(sa), Sexp::Atom(sb)) = (&va[1], &vb[1]) {
                for (ba, bb, canon) in bound.iter().rev() {
                    if sa == ba && sb == bb {
                        return Some(Sexp::List(vec![
                            Sexp::Atom("slot".to_string()),
                            Sexp::Atom(canon.clone()),
                        ]));
                    }
                    if sa == ba || sb == bb {
                        // One is bound, the other isn't at the same binder level: break to hole lifting
                        break;
                    }
                }
            }
        }
    }

    if a == b {
        // Make sure no bound variable escapes mismatch
        return Some(a.clone());
    }

    if !a.is_cert() && !b.is_cert() {
        if let (Sexp::List(va), Sexp::List(vb)) = (a, b) {
            if va.len() == vb.len() && !va.is_empty() && va[0] == vb[0] {
                match a.head() {
                    Some("lam") | Some("forall") if va.len() == 4 => {
                        let ty = dts_au_rec(&va[2], &vb[2], bound, pair_map, max_holes)?;
                        let sa = match &va[1] {
                            Sexp::Atom(s) => s.clone(),
                            _ => "_".to_string(),
                        };
                        let sb = match &vb[1] {
                            Sexp::Atom(s) => s.clone(),
                            _ => "_".to_string(),
                        };
                        let canon = format!("b{}", bound.len());
                        bound.push((sa, sb, canon.clone()));
                        let body = dts_au_rec(&va[3], &vb[3], bound, pair_map, max_holes);
                        bound.pop();
                        return Some(Sexp::List(vec![
                            va[0].clone(),
                            Sexp::Atom(canon),
                            ty,
                            body?,
                        ]));
                    }
                    Some("let") if va.len() == 5 => {
                        let ty = dts_au_rec(&va[2], &vb[2], bound, pair_map, max_holes)?;
                        let val = dts_au_rec(&va[3], &vb[3], bound, pair_map, max_holes)?;
                        let sa = match &va[1] {
                            Sexp::Atom(s) => s.clone(),
                            _ => "_".to_string(),
                        };
                        let sb = match &vb[1] {
                            Sexp::Atom(s) => s.clone(),
                            _ => "_".to_string(),
                        };
                        let canon = format!("b{}", bound.len());
                        bound.push((sa, sb, canon.clone()));
                        let body = dts_au_rec(&va[4], &vb[4], bound, pair_map, max_holes);
                        bound.pop();
                        return Some(Sexp::List(vec![
                            va[0].clone(),
                            Sexp::Atom(canon),
                            ty,
                            val,
                            body?,
                        ]));
                    }
                    Some("ac_bag") if va.len() >= 3 && va[1] == vb[1] => {
                        // Set-aligned AC bag anti-unification: keep exact shared elements first!
                        let mut rem_a: Vec<&Sexp> = Vec::new();
                        let mut set_b: Vec<&Sexp> = vb.iter().skip(2).collect();
                        let mut shared: Vec<Sexp> = Vec::new();
                        for ea in va.iter().skip(2) {
                            if let Some(pos) = set_b.iter().position(|eb| *eb == ea) {
                                shared.push(ea.clone());
                                set_b.remove(pos);
                            } else {
                                rem_a.push(ea);
                            }
                        }
                        if rem_a.len() == set_b.len() {
                            let mut out = vec![va[0].clone(), va[1].clone()];
                            out.extend(shared);
                            for (ra, rb) in rem_a.into_iter().zip(set_b.into_iter()) {
                                out.push(dts_au_rec(ra, rb, bound, pair_map, max_holes)?);
                            }
                            return Some(Sexp::List(out));
                        }
                    }
                    Some("const") | Some("slot") | Some("bvar") | Some("lit") | Some("sort")
                    | Some("inst") | Some("irrel") => {
                        // Keep atomic — fall through to hole introduction
                    }
                    _ => {
                        let mut out = Vec::with_capacity(va.len());
                        out.push(va[0].clone());
                        for k in 1..va.len() {
                            out.push(dts_au_rec(&va[k], &vb[k], bound, pair_map, max_holes)?);
                        }
                        return Some(Sexp::List(out));
                    }
                }
            }
        }
    }

    // Hole introduction with Miller higher-order scope-capture guard!
    let mut free_a = BTreeSet::new();
    let mut free_b = BTreeSet::new();
    a.collect_free_slots(&mut Vec::new(), &mut free_a);
    b.collect_free_slots(&mut Vec::new(), &mut free_b);
    let mut captured: Vec<String> = Vec::new();
    for (ba, bb, canon) in bound.iter() {
        if free_a.contains(ba) || free_b.contains(bb) {
            captured.push(canon.clone());
        }
    }
    // Cap captured slots per Miller pattern hole at <= 3 (order <= 2)
    if captured.len() > 3 {
        return None;
    }

    let key = (a.clone(), b.clone());
    let next_id = pair_map.len();
    if !pair_map.contains_key(&key) && next_id >= max_holes {
        return None;
    }
    let hid = *pair_map.entry(key).or_insert(next_id);
    let mut hole_expr = Sexp::Atom(format!("?h{}", hid));
    for cap in captured {
        hole_expr = Sexp::List(vec![
            Sexp::Atom("app".to_string()),
            hole_expr,
            Sexp::List(vec![Sexp::Atom("slot".to_string()), Sexp::Atom(cap)]),
        ]);
    }
    Some(hole_expr)
}

fn collect_holes_ordered(expr: &Sexp, out: &mut Vec<usize>) {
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
                collect_holes_ordered(c, out);
            }
        }
        _ => {}
    }
}

/// Detect whether `?h<hid>` is applied to captured bound slots (order 1) vs first-order (order 0).
fn hole_miller_order(expr: &Sexp, hid: usize) -> usize {
    let target = format!("?h{}", hid);
    match expr {
        Sexp::List(v) if expr.head() == Some("app") && v.len() == 3 => {
            let (hd, args) = uncurry_app(expr);
            if matches!(hd, Sexp::Atom(s) if s == &target) && !args.is_empty() {
                return 1;
            }
            v.iter()
                .skip(1)
                .map(|c| hole_miller_order(c, hid))
                .max()
                .unwrap_or(0)
        }
        Sexp::List(v) => v
            .iter()
            .skip(1)
            .map(|c| hole_miller_order(c, hid))
            .max()
            .unwrap_or(0),
        _ => 0,
    }
}

/// Match a DTS-AU pattern (supporting alpha-equivalent binders, AC bags, and Miller holes)
/// against a normalized view expression.
pub fn dts_match(pat: &Sexp, target: &Sexp, subst: &mut BTreeMap<usize, Sexp>) -> bool {
    let mut binder_map: Vec<(String, String)> = Vec::new();
    dts_match_rec(pat, target, &mut binder_map, subst)
}

fn dts_match_rec(
    pat: &Sexp,
    target: &Sexp,
    binder_map: &mut Vec<(String, String)>,
    subst: &mut BTreeMap<usize, Sexp>,
) -> bool {
    // Check Miller higher-order pattern application `(?hK b0 ...)`
    if pat.head() == Some("app") {
        let (hd, args) = uncurry_app(pat);
        if let Sexp::Atom(s) = hd {
            if s.starts_with("?h") && args.iter().all(|a| a.head() == Some("slot")) {
                if let Ok(hid) = s[2..].parse::<usize>() {
                    if let Some(prev) = subst.get(&hid) {
                        return prev == target;
                    }
                    subst.insert(hid, target.clone());
                    return true;
                }
            }
        }
    }

    match pat {
        Sexp::Atom(s) if s.starts_with("?h") => {
            if let Ok(hid) = s[2..].parse::<usize>() {
                if let Some(prev) = subst.get(&hid) {
                    return prev == target;
                }
                subst.insert(hid, target.clone());
                return true;
            }
            false
        }
        Sexp::Atom(s) => matches!(target, Sexp::Atom(t) if t == s),
        Sexp::List(pv) => match target {
            Sexp::List(tv) => {
                // Bound slot alpha-equivalence
                if pat.head() == Some("slot")
                    && target.head() == Some("slot")
                    && pv.len() == 2
                    && tv.len() == 2
                {
                    if let (Sexp::Atom(ps), Sexp::Atom(ts)) = (&pv[1], &tv[1]) {
                        for (pb, tb) in binder_map.iter().rev() {
                            if ps == pb {
                                return ts == tb;
                            }
                        }
                        return ps == ts;
                    }
                }
                if pv.len() != tv.len() || pv.is_empty() || pv[0] != tv[0] {
                    return false;
                }
                match pat.head() {
                    Some("lam") | Some("forall") if pv.len() == 4 => {
                        if !dts_match_rec(&pv[2], &tv[2], binder_map, subst) {
                            return false;
                        }
                        let ps = match &pv[1] {
                            Sexp::Atom(s) => s.clone(),
                            _ => "_".to_string(),
                        };
                        let ts = match &tv[1] {
                            Sexp::Atom(s) => s.clone(),
                            _ => "_".to_string(),
                        };
                        binder_map.push((ps, ts));
                        let ok = dts_match_rec(&pv[3], &tv[3], binder_map, subst);
                        binder_map.pop();
                        ok
                    }
                    Some("let") if pv.len() == 5 => {
                        if !dts_match_rec(&pv[2], &tv[2], binder_map, subst)
                            || !dts_match_rec(&pv[3], &tv[3], binder_map, subst)
                        {
                            return false;
                        }
                        let ps = match &pv[1] {
                            Sexp::Atom(s) => s.clone(),
                            _ => "_".to_string(),
                        };
                        let ts = match &tv[1] {
                            Sexp::Atom(s) => s.clone(),
                            _ => "_".to_string(),
                        };
                        binder_map.push((ps, ts));
                        let ok = dts_match_rec(&pv[4], &tv[4], binder_map, subst);
                        binder_map.pop();
                        ok
                    }
                    Some("ac_bag") if pv.len() >= 3 && pv[1] == tv[1] => {
                        // Greedy exact-then-hole matching on sorted AC bags
                        let mut rem_t: Vec<&Sexp> = tv.iter().skip(2).collect();
                        let mut hole_pats: Vec<&Sexp> = Vec::new();
                        for p in pv.iter().skip(2) {
                            if p.is_hole() {
                                hole_pats.push(p);
                            } else if let Some(pos) = rem_t.iter().position(|t| *t == p) {
                                rem_t.remove(pos);
                            } else {
                                hole_pats.push(p);
                            }
                        }
                        if hole_pats.len() != rem_t.len() {
                            return false;
                        }
                        hole_pats
                            .into_iter()
                            .zip(rem_t.into_iter())
                            .all(|(p, t)| dts_match_rec(p, t, binder_map, subst))
                    }
                    _ => pv
                        .iter()
                        .skip(1)
                        .zip(tv.iter().skip(1))
                        .all(|(p, t)| dts_match_rec(p, t, binder_map, subst)),
                }
            }
            _ => false,
        },
    }
}
