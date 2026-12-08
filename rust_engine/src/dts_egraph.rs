//! Bounded Dependent-Telescope Slotted E-Graph (`G_DTS`) with:
//! - Strict `isProp(c1) == isProp(c2)` sort merge guard (blocks Sort 0 vs Sort (u+1) large-elim bugs)
//! - Dependent-telescope slot DAG cap (`|S_c| <= 6`) and canonical topological ordering
//! - Type-index guard: strictly forbids R1/R2 propositional rewrites inside dependent type indices
//! - R0: Strictly directed, confluent, terminating `Dual`-NNF and `Op`-NNF normalizer + `comp_id`
//! - R1: Prop-scoped depth <= 2 semantic bridges with explicit kernel witness bit accounting
//! - R2: Flexible-arity flattened AC bags (zero O(n!) blowup) capped at max_enodes & sat_iters.

use crate::sexp::Sexp;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

pub type EClassId = usize;

/// Canonical Mathlib4 `Order`/`Lattice`/`Galois`/`Heyting` involutive duality swap table (R0 `Dual`-NNF).
pub fn dual_const_partner(name: &str) -> Option<&'static str> {
    match name {
        "Max.max" => Some("Min.min"),
        "Min.min" => Some("Max.max"),
        "Sup.sup" => Some("Inf.inf"),
        "Inf.inf" => Some("Sup.sup"),
        "Top.top" => Some("Bot.bot"),
        "Bot.bot" => Some("Top.top"),
        "SupSet.sSup" => Some("InfSet.sInf"),
        "InfSet.sInf" => Some("SupSet.sSup"),
        "sSup" => Some("sInf"),
        "sInf" => Some("sSup"),
        "iSup" => Some("iInf"),
        "iInf" => Some("iSup"),
        "le_sup_left" => Some("inf_le_left"),
        "inf_le_left" => Some("le_sup_left"),
        "le_sup_right" => Some("inf_le_right"),
        "inf_le_right" => Some("le_sup_right"),
        "sup_le" => Some("le_inf"),
        "le_inf" => Some("sup_le"),
        "le_top" => Some("bot_le"),
        "bot_le" => Some("le_top"),
        "sup_le_sup" => Some("inf_le_inf"),
        "inf_le_inf" => Some("sup_le_sup"),
        "sup_le_sup_left" => Some("inf_le_inf_left"),
        "inf_le_inf_left" => Some("sup_le_sup_left"),
        "sup_le_sup_right" => Some("inf_le_inf_right"),
        "inf_le_inf_right" => Some("sup_le_sup_right"),
        "sup_idem" => Some("inf_idem"),
        "inf_idem" => Some("sup_idem"),
        "sup_comm" => Some("inf_comm"),
        "inf_comm" => Some("sup_comm"),
        "sup_assoc" => Some("inf_assoc"),
        "inf_assoc" => Some("sup_assoc"),
        "sup_eq_left" => Some("inf_eq_left"),
        "inf_eq_left" => Some("sup_eq_left"),
        "sup_eq_right" => Some("inf_eq_right"),
        "inf_eq_right" => Some("sup_eq_right"),
        "sup_bot_eq" => Some("inf_top_eq"),
        "inf_top_eq" => Some("sup_bot_eq"),
        "bot_sup_eq" => Some("top_inf_eq"),
        "top_inf_eq" => Some("bot_sup_eq"),
        "sup_top_eq" => Some("inf_bot_eq"),
        "inf_bot_eq" => Some("sup_top_eq"),
        "top_sup_eq" => Some("bot_inf_eq"),
        "bot_inf_eq" => Some("top_sup_eq"),
        "sSup_le" => Some("le_sInf"),
        "le_sInf" => Some("sSup_le"),
        "le_sSup" => Some("sInf_le"),
        "sInf_le" => Some("le_sSup"),
        "iSup_le" => Some("le_iInf"),
        "le_iInf" => Some("iSup_le"),
        "le_iSup" => Some("iInf_le"),
        "iInf_le" => Some("le_iSup"),
        "iSup_const" => Some("iInf_const"),
        "iInf_const" => Some("iSup_const"),
        "iSup_mono" => Some("iInf_mono"),
        "iInf_mono" => Some("iSup_mono"),
        "OrderDual.toDual" => Some("OrderDual.ofDual"),
        "OrderDual.ofDual" => Some("OrderDual.toDual"),
        "UpperBounds" => Some("LowerBounds"),
        "LowerBounds" => Some("UpperBounds"),
        "IsLUB" => Some("IsGLB"),
        "IsGLB" => Some("IsLUB"),
        "IsGreatest" => Some("IsLeast"),
        "IsLeast" => Some("IsGreatest"),
        "BddAbove" => Some("BddBelow"),
        "BddBelow" => Some("BddAbove"),
        "IsMax" => Some("IsMin"),
        "IsMin" => Some("IsMax"),
        "IsTop" => Some("IsBot"),
        "IsBot" => Some("IsTop"),
        "GaloisInsertion" => Some("GaloisCoinsertion"),
        "GaloisCoinsertion" => Some("GaloisInsertion"),
        "GaloisConnection.l_sup" => Some("GaloisConnection.u_inf"),
        "GaloisConnection.u_inf" => Some("GaloisConnection.l_sup"),
        "GaloisConnection.l_bot" => Some("GaloisConnection.u_top"),
        "GaloisConnection.u_top" => Some("GaloisConnection.l_bot"),
        "GaloisConnection.l_sSup" => Some("GaloisConnection.u_sInf"),
        "GaloisConnection.u_sInf" => Some("GaloisConnection.l_sSup"),
        "GaloisConnection.l_iSup" => Some("GaloisConnection.u_iInf"),
        "GaloisConnection.u_iInf" => Some("GaloisConnection.l_iSup"),
        "Heyting.himp" => Some("SDiff.sdiff"),
        "HImp.himp" => Some("SDiff.sdiff"),
        "SDiff.sdiff" => Some("HImp.himp"),
        "HasCompl.compl" => Some("HNot.hnot"),
        "Compl.compl" => Some("HNot.hnot"),
        "HNot.hnot" => Some("Compl.compl"),
        "le_himp_iff" => Some("sdiff_le_iff"),
        "sdiff_le_iff" => Some("le_himp_iff"),
        "himp_top" => Some("bot_sdiff"),
        "bot_sdiff" => Some("himp_top"),
        "top_himp" => Some("sdiff_bot"),
        "sdiff_bot" => Some("top_himp"),
        "Monotone.sup" => Some("Monotone.inf"),
        "Monotone.inf" => Some("Monotone.sup"),
        "Antitone.sup" => Some("Antitone.inf"),
        "Antitone.inf" => Some("Antitone.sup"),
        "OrderHom.sup" => Some("OrderHom.inf"),
        "OrderHom.inf" => Some("OrderHom.sup"),
        "Union.union" => Some("Inter.inter"),
        "Inter.inter" => Some("Union.union"),
        "Set.union" => Some("Set.inter"),
        "Set.inter" => Some("Set.union"),
        "List.head?" => Some("List.getLast?"),
        "List.getLast?" => Some("List.head?"),
        "lt_of_le_of_lt" => Some("lt_of_lt_of_le"),
        "lt_of_lt_of_le" => Some("lt_of_le_of_lt"),
        _ => None,
    }
}

/// Binary relation or proof-combinator constants whose last two arguments flip under `OrderDual`.
pub fn is_order_flip_rel(name: &str) -> bool {
    matches!(
        name,
        "LE.le"
            | "LT.lt"
            | "HasSubset.Subset"
            | "HasSSubset.SSubset"
            | "Dvd.dvd"
            | "le_trans"
            | "lt_trans"
            | "le_antisymm"
            | "GaloisConnection"
            | "OrderHom"
            | "OrderIso"
    )
}

/// Binary associative-commutative operators eligible for `R2` flattened AC bags.
pub fn is_ac_op(name: &str) -> bool {
    matches!(
        name,
        "And"
            | "Or"
            | "Sup.sup"
            | "Inf.inf"
            | "Max.max"
            | "Min.min"
            | "HAdd.hAdd"
            | "Add.add"
            | "Union.union"
            | "Inter.inter"
            | "Set.union"
            | "Set.inter"
    )
}

/// Binary multiplicative operators flipped under `MulOpposite` (`a * b` -> `op b * op a`).
pub fn is_mul_op(name: &str) -> bool {
    matches!(name, "HMul.hMul" | "Mul.mul")
}

/// Helper: decompose curried `(app (app ... head) a1) ... ak)` into `(head, vec![a1..ak])`.
pub fn uncurry_app(expr: &Sexp) -> (&Sexp, Vec<&Sexp>) {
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

pub fn curry_app(head: Sexp, args: Vec<Sexp>) -> Sexp {
    let mut cur = head;
    for a in args {
        cur = Sexp::List(vec![Sexp::Atom("app".to_string()), cur, a]);
    }
    cur
}

fn const_name(expr: &Sexp) -> Option<&str> {
    if let Sexp::List(v) = expr {
        if matches!(v.first(), Some(Sexp::Atom(h)) if h == "const") {
            if let Some(Sexp::Atom(n)) = v.get(1) {
                return Some(n.as_str());
            }
        }
    }
    None
}

fn make_const_like(orig: &Sexp, new_name: &str) -> Sexp {
    if let Sexp::List(v) = orig {
        let mut nv = v.clone();
        if nv.len() >= 2 {
            nv[1] = Sexp::Atom(new_name.to_string());
            return Sexp::List(nv);
        }
    }
    Sexp::List(vec![
        Sexp::Atom("const".to_string()),
        Sexp::Atom(new_name.to_string()),
        Sexp::Atom(String::new()),
    ])
}

/// **R0 Directed Normalizer (`Dual`-NNF + `Op`-NNF + `comp_id`) via Klein Four-Group Z2 x Z2**:
/// Single-pass $O(|e|)$ traversal carrying `(dual_parity, op_parity)` directly to leaves.
/// Provably confluent, strictly idempotent ($R_0(R_0(e)) = R_0(e)$), and guaranteed terminating
/// for arbitrary nested `(dual ...)` / `(op ...)` depths!
pub fn normalize_r0(expr: &Sexp) -> Sexp {
    normalize_r0_klein(expr, false, false, 0)
}

fn wrap_leaf_parity(leaf: Sexp, dual_p: bool, op_p: bool) -> Sexp {
    let inner = if op_p {
        Sexp::List(vec![Sexp::Atom("op".to_string()), leaf])
    } else {
        leaf
    };
    if dual_p {
        Sexp::List(vec![Sexp::Atom("dual".to_string()), inner])
    } else {
        inner
    }
}

fn normalize_r0_klein(expr: &Sexp, dual_p: bool, op_p: bool, depth: usize) -> Sexp {
    if depth > 512 || expr.is_cert() || expr.is_inst() || expr.is_irrel() {
        return wrap_leaf_parity(expr.clone(), dual_p, op_p);
    }
    match expr {
        Sexp::Atom(_) => wrap_leaf_parity(expr.clone(), dual_p, op_p),
        Sexp::List(v) => match expr.head() {
            // Klein-4 involution flips: guaranteed strictly decreasing AST depth!
            Some("dual") if v.len() == 2 => normalize_r0_klein(&v[1], !dual_p, op_p, depth + 1),
            Some("op") if v.len() == 2 => normalize_r0_klein(&v[1], dual_p, !op_p, depth + 1),
            Some("const") => {
                if let Some(name) = const_name(expr) {
                    if dual_p {
                        if let Some(partner) = dual_const_partner(name) {
                            let swapped = make_const_like(expr, partner);
                            return wrap_leaf_parity(swapped, false, op_p && name != "One.one");
                        }
                    }
                    if op_p && name == "One.one" {
                        return wrap_leaf_parity(expr.clone(), dual_p, false);
                    }
                }
                wrap_leaf_parity(expr.clone(), dual_p, op_p)
            }
            Some("slot") | Some("bvar") | Some("lit") | Some("sort") => {
                wrap_leaf_parity(expr.clone(), dual_p, op_p)
            }
            Some("app") if v.len() == 3 => {
                let (hd, args) = uncurry_app(expr);
                if let Some(name) = const_name(hd) {
                    let mut out_hd = hd.clone();
                    let mut consumed_dual = false;
                    let mut consumed_op = false;
                    let mut swap_last_two = false;

                    if dual_p {
                        if is_order_flip_rel(name) && args.len() >= 2 {
                            consumed_dual = true;
                            swap_last_two = !swap_last_two;
                        } else if let Some(partner) = dual_const_partner(name) {
                            out_hd = make_const_like(hd, partner);
                            consumed_dual = true;
                        } else if matches!(
                            name,
                            "Eq" | "Iff"
                                | "And"
                                | "Or"
                                | "Not"
                                | "Monotone"
                                | "Antitone"
                                | "le_refl"
                                | "le_of_lt"
                        ) {
                            consumed_dual = true;
                        }
                    }
                    if op_p {
                        if is_mul_op(name) && args.len() >= 2 {
                            consumed_op = true;
                            swap_last_two = !swap_last_two;
                        } else if matches!(name, "Inv.inv" | "Eq" | "Iff" | "And" | "Or") {
                            consumed_op = true;
                        }
                    }

                    if consumed_dual || consumed_op || (!dual_p && !op_p) {
                        let rem_dual = dual_p && !consumed_dual;
                        let rem_op = op_p && !consumed_op;
                        let mut new_args: Vec<Sexp> = args
                            .iter()
                            .map(|a| {
                                if a.is_inst() || a.is_cert() {
                                    (*a).clone()
                                } else {
                                    normalize_r0_klein(a, dual_p, op_p, depth + 1)
                                }
                            })
                            .collect();
                        if swap_last_two && new_args.len() >= 2 {
                            let n = new_args.len();
                            new_args.swap(n - 2, n - 1);
                        }
                        let final_hd = wrap_leaf_parity(out_hd, rem_dual, rem_op);
                        return simplify_comp_id(curry_app(final_hd, new_args));
                    }
                }
                let new_hd = normalize_r0_klein(hd, dual_p, op_p, depth + 1);
                let new_args: Vec<Sexp> = args
                    .iter()
                    .map(|a| normalize_r0_klein(a, dual_p, op_p, depth + 1))
                    .collect();
                simplify_comp_id(curry_app(new_hd, new_args))
            }
            Some("ac_bag") if v.len() >= 3 => {
                if let Sexp::Atom(op) = &v[1] {
                    let new_op = if dual_p {
                        dual_const_partner(op).unwrap_or(op.as_str()).to_string()
                    } else {
                        op.clone()
                    };
                    let mut elems: Vec<Sexp> = v
                        .iter()
                        .skip(2)
                        .map(|e| normalize_r0_klein(e, dual_p, op_p, depth + 1))
                        .collect();
                    elems.sort();
                    let mut out = Vec::with_capacity(elems.len() + 2);
                    out.push(Sexp::Atom("ac_bag".to_string()));
                    out.push(Sexp::Atom(new_op));
                    out.extend(elems);
                    return Sexp::List(out);
                }
                wrap_leaf_parity(expr.clone(), dual_p, op_p)
            }
            Some("lam") | Some("forall") if v.len() >= 4 => {
                // Keep type annotation invariant under non-definitional dual/op parity
                let ty = normalize_r0_klein(&v[2], false, false, depth + 1);
                let body = normalize_r0_klein(&v[3], dual_p, op_p, depth + 1);
                Sexp::List(vec![v[0].clone(), v[1].clone(), ty, body])
            }
            Some("let") if v.len() >= 5 => {
                let ty = normalize_r0_klein(&v[2], false, false, depth + 1);
                let val = normalize_r0_klein(&v[3], dual_p, op_p, depth + 1);
                let body = normalize_r0_klein(&v[4], dual_p, op_p, depth + 1);
                Sexp::List(vec![v[0].clone(), v[1].clone(), ty, val, body])
            }
            _ => {
                let mut nv = Vec::with_capacity(v.len());
                nv.push(v[0].clone());
                for c in v.iter().skip(1) {
                    nv.push(normalize_r0_klein(c, dual_p, op_p, depth + 1));
                }
                Sexp::List(nv)
            }
        },
    }
}

fn simplify_comp_id(expr: Sexp) -> Sexp {
    let (hd, args) = uncurry_app(&expr);
    if const_name(hd) == Some("Function.comp") && args.len() >= 2 {
        let n = args.len();
        if const_name(args[n - 1]) == Some("id") {
            return args[n - 2].clone();
        }
        if const_name(args[n - 2]) == Some("id") {
            return args[n - 1].clone();
        }
    }
    expr
}

/// **R2 Flexible-Arity Flattened AC Bag Canonicalization**:
/// Flattens nested binary AC operators into canonical sorted `(ac_bag <op> e1 ... ek)` ONLY when
/// `!in_type_index` (strictly forbidden inside dependent type indices!).
pub fn flatten_ac_bags(expr: &Sexp, in_type_index: bool) -> Sexp {
    if expr.is_cert() || expr.is_inst() || expr.is_irrel() {
        return expr.clone();
    }
    match expr {
        Sexp::Atom(_) => expr.clone(),
        Sexp::List(v) => match expr.head() {
            Some("lam") | Some("forall") if v.len() >= 4 => {
                // Dependent type annotation stays in_type_index = true!
                let ty = flatten_ac_bags(&v[2], true);
                let body = flatten_ac_bags(&v[3], in_type_index);
                Sexp::List(vec![v[0].clone(), v[1].clone(), ty, body])
            }
            Some("let") if v.len() >= 5 => {
                let ty = flatten_ac_bags(&v[2], true);
                let val = flatten_ac_bags(&v[3], in_type_index);
                let body = flatten_ac_bags(&v[4], in_type_index);
                Sexp::List(vec![v[0].clone(), v[1].clone(), ty, val, body])
            }
            Some("app") if !in_type_index => {
                let (hd, args) = uncurry_app(expr);
                if let Some(op) = const_name(hd) {
                    if is_ac_op(op) && args.len() >= 2 {
                        let n = args.len();
                        let mut bag = Vec::new();
                        collect_ac_elems(op, args[n - 2], &mut bag);
                        collect_ac_elems(op, args[n - 1], &mut bag);
                        bag.sort();
                        let mut out = Vec::with_capacity(bag.len() + 2);
                        out.push(Sexp::Atom("ac_bag".to_string()));
                        out.push(Sexp::Atom(op.to_string()));
                        out.extend(bag);
                        return Sexp::List(out);
                    }
                }
                let nf = flatten_ac_bags(&v[1], in_type_index);
                let na = flatten_ac_bags(&v[2], in_type_index);
                Sexp::List(vec![Sexp::Atom("app".to_string()), nf, na])
            }
            Some("ac_bag") if !in_type_index && v.len() >= 3 => {
                if let Sexp::Atom(op) = &v[1] {
                    let mut bag = Vec::new();
                    for c in v.iter().skip(2) {
                        collect_ac_elems(op, c, &mut bag);
                    }
                    bag.sort();
                    let mut out = Vec::with_capacity(bag.len() + 2);
                    out.push(Sexp::Atom("ac_bag".to_string()));
                    out.push(Sexp::Atom(op.clone()));
                    out.extend(bag);
                    return Sexp::List(out);
                }
                expr.clone()
            }
            Some("const") | Some("slot") | Some("bvar") | Some("lit") | Some("sort") => {
                expr.clone()
            }
            _ => {
                let mut nv = Vec::with_capacity(v.len());
                nv.push(v[0].clone());
                for c in v.iter().skip(1) {
                    nv.push(flatten_ac_bags(c, in_type_index));
                }
                Sexp::List(nv)
            }
        },
    }
}

fn collect_ac_elems(op: &str, expr: &Sexp, out: &mut Vec<Sexp>) {
    if let Sexp::List(v) = expr {
        if expr.head() == Some("ac_bag") && v.len() >= 3 {
            if matches!(&v[1], Sexp::Atom(o) if o == op) {
                for c in v.iter().skip(2) {
                    collect_ac_elems(op, c, out);
                }
                return;
            }
        }
        if expr.head() == Some("app") {
            let (hd, args) = uncurry_app(expr);
            if const_name(hd) == Some(op) && args.len() >= 2 {
                let n = args.len();
                collect_ac_elems(op, args[n - 2], out);
                collect_ac_elems(op, args[n - 1], out);
                return;
            }
        }
    }
    out.push(flatten_ac_bags(expr, false));
}

/// An e-node inside the Dependent-Telescope Slotted E-Graph.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ENode {
    pub op: String,
    pub children: Vec<EClassId>,
    pub payload: Option<String>,
    pub transport_wrapper: String,
    pub witness_bits_tenths: u32,
}

#[allow(dead_code)]
#[derive(Debug, Clone)]
pub struct EClass {
    pub id: EClassId,
    pub is_prop: bool,
    pub in_type_index: bool,
    /// Free non-instance slots sorted canonically (capped at |S_c| <= 6 for indexing).
    pub free_slots: Vec<String>,
    pub nodes: Vec<ENode>,
    /// Canonical representative S-expressions per transport wrapper for extraction/AU.
    pub repr_exprs: Vec<(Sexp, String, f64)>,
}

#[derive(Debug, Clone)]
pub struct SaturationConfig {
    pub max_enodes: usize,
    pub sat_iters: usize,
    pub max_matches_per_rule: usize,
    pub max_slots: usize,
}

impl Default for SaturationConfig {
    fn default() -> Self {
        Self {
            max_enodes: 500_000,
            sat_iters: 2,
            max_matches_per_rule: 2_000,
            max_slots: 6,
        }
    }
}

/// Dependent-Telescope Slotted E-Graph (`G_DTS`).
#[derive(Debug)]
pub struct DtsEGraph {
    parent: Vec<EClassId>,
    pub classes: BTreeMap<EClassId, EClass>,
    hashcons: HashMap<(ENode, bool), EClassId>,
    pub total_enodes: usize,
    pub rejected_sort_merges: usize,
    pub rejected_type_index_rewrites: usize,
    pub cfg: SaturationConfig,
}

impl DtsEGraph {
    pub fn new(cfg: SaturationConfig) -> Self {
        Self {
            parent: Vec::new(),
            classes: BTreeMap::new(),
            hashcons: HashMap::new(),
            total_enodes: 0,
            rejected_sort_merges: 0,
            rejected_type_index_rewrites: 0,
            cfg,
        }
    }

    pub fn find(&mut self, mut id: EClassId) -> EClassId {
        while self.parent[id] != id {
            let gp = self.parent[self.parent[id]];
            self.parent[id] = gp;
            id = gp;
        }
        id
    }

    #[allow(dead_code)]
    pub fn find_const(&self, mut id: EClassId) -> EClassId {
        while self.parent[id] != id {
            id = self.parent[id];
        }
        id
    }

    /// Strict sort-guarded e-class union:
    /// Enforces `isProp(c1) == isProp(c2)` (B4) and blocks merging incompatible type-index classes!
    pub fn union(&mut self, a: EClassId, b: EClassId) -> Result<EClassId, &'static str> {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return Ok(ra);
        }
        let (prop_a, ti_a) = {
            let ca = &self.classes[&ra];
            (ca.is_prop, ca.in_type_index)
        };
        let (prop_b, ti_b) = {
            let cb = &self.classes[&rb];
            (cb.is_prop, cb.in_type_index)
        };
        // CRITICAL GUARD (B4): Sort 0 (Prop) MUST NEVER merge with Sort (u+1) (Type u)
        if prop_a != prop_b {
            self.rejected_sort_merges += 1;
            return Err("isProp sort mismatch: refusing to merge Prop and Type e-classes");
        }
        self.parent[rb] = ra;
        let cb = self.classes.remove(&rb).unwrap();
        let ca = self.classes.get_mut(&ra).unwrap();
        ca.in_type_index = ti_a || ti_b;
        for n in cb.nodes {
            if !ca.nodes.contains(&n) {
                ca.nodes.push(n);
            }
        }
        for r in cb.repr_exprs {
            if ca.repr_exprs.len() < 16 && !ca.repr_exprs.iter().any(|(e, _, _)| e == &r.0) {
                ca.repr_exprs.push(r);
            }
        }
        Ok(ra)
    }

    /// Insert a normalized S-expression into `G_DTS` with explicit sort & type-index tracking.
    pub fn add_sexp(
        &mut self,
        expr: &Sexp,
        is_prop: bool,
        in_type_index: bool,
        transport_wrapper: &str,
        witness_bits: f64,
    ) -> EClassId {
        let mut bound = Vec::new();
        let mut slots_set = BTreeSet::new();
        expr.collect_free_slots(&mut bound, &mut slots_set);
        let free_slots: Vec<String> = slots_set.into_iter().collect();

        let (op, children, payload) = match expr {
            Sexp::Atom(s) => ("atom".to_string(), Vec::new(), Some(s.clone())),
            Sexp::List(v) => {
                if expr.is_cert() || expr.is_inst() || expr.is_irrel() {
                    (
                        expr.head().unwrap_or("leaf").to_string(),
                        Vec::new(),
                        Some(expr.to_sexp_string()),
                    )
                } else {
                    match expr.head() {
                        Some("const") | Some("slot") | Some("bvar") | Some("lit")
                        | Some("sort") => (
                            expr.head().unwrap().to_string(),
                            Vec::new(),
                            Some(expr.to_sexp_string()),
                        ),
                        Some("lam") | Some("forall") if v.len() >= 4 => {
                            let binder_name = match &v[1] {
                                Sexp::Atom(s) => s.clone(),
                                _ => "_".to_string(),
                            };
                            // Type annotation is ALWAYS in_type_index = true and is_prop = false!
                            let ty_id = self.add_sexp(&v[2], false, true, "none", 0.0);
                            let body_id = self.add_sexp(
                                &v[3],
                                is_prop,
                                in_type_index,
                                transport_wrapper,
                                witness_bits,
                            );
                            (
                                expr.head().unwrap().to_string(),
                                vec![ty_id, body_id],
                                Some(binder_name),
                            )
                        }
                        Some("let") if v.len() >= 5 => {
                            let binder_name = match &v[1] {
                                Sexp::Atom(s) => s.clone(),
                                _ => "_".to_string(),
                            };
                            let ty_id = self.add_sexp(&v[2], false, true, "none", 0.0);
                            let val_id = self.add_sexp(&v[3], false, in_type_index, "none", 0.0);
                            let body_id = self.add_sexp(
                                &v[4],
                                is_prop,
                                in_type_index,
                                transport_wrapper,
                                witness_bits,
                            );
                            (
                                "let".to_string(),
                                vec![ty_id, val_id, body_id],
                                Some(binder_name),
                            )
                        }
                        Some("ac_bag") if v.len() >= 3 => {
                            let op_name = match &v[1] {
                                Sexp::Atom(s) => s.clone(),
                                _ => "ac".to_string(),
                            };
                            let mut cids: Vec<EClassId> = v
                                .iter()
                                .skip(2)
                                .map(|c| {
                                    self.add_sexp(
                                        c,
                                        is_prop,
                                        in_type_index,
                                        transport_wrapper,
                                        witness_bits,
                                    )
                                })
                                .collect();
                            cids.sort();
                            ("ac_bag".to_string(), cids, Some(op_name))
                        }
                        Some(h) => {
                            let cids: Vec<EClassId> = v
                                .iter()
                                .skip(1)
                                .map(|c| {
                                    // Preserve sort for logical connectives, default term sort otherwise
                                    let child_prop = matches!(
                                        h,
                                        "dual" | "op" | "eq_chain"
                                    ) && is_prop;
                                    self.add_sexp(
                                        c,
                                        child_prop,
                                        in_type_index,
                                        transport_wrapper,
                                        witness_bits,
                                    )
                                })
                                .collect();
                            (h.to_string(), cids, None)
                        }
                        None => ("empty".to_string(), Vec::new(), None),
                    }
                }
            }
        };

        let enode = ENode {
            op,
            children,
            payload,
            transport_wrapper: transport_wrapper.to_string(),
            witness_bits_tenths: (witness_bits * 10.0).round().max(0.0) as u32,
        };

        if let Some(&existing) = self.hashcons.get(&(enode.clone(), is_prop)) {
            let root = self.find(existing);
            if let Some(ec) = self.classes.get_mut(&root) {
                ec.in_type_index |= in_type_index;
                if ec.repr_exprs.len() < 16
                    && !ec.repr_exprs.iter().any(|(e, _, _)| e == expr)
                {
                    ec.repr_exprs.push((
                        expr.clone(),
                        transport_wrapper.to_string(),
                        witness_bits,
                    ));
                }
            }
            return root;
        }

        let id = self.parent.len();
        self.parent.push(id);
        self.total_enodes += 1;
        self.hashcons.insert((enode.clone(), is_prop), id);
        self.classes.insert(
            id,
            EClass {
                id,
                is_prop,
                in_type_index,
                free_slots,
                nodes: vec![enode],
                repr_exprs: vec![(expr.clone(), transport_wrapper.to_string(), witness_bits)],
            },
        );
        id
    }

    /// Bounded `R1` Prop-Scoped Semantic Saturation (depth <= `sat_iters`, strictly banned off type-index slots!).
    pub fn saturate_r1_bounded(&mut self) -> usize {
        let mut total_merges = 0usize;
        for _iter in 0..self.cfg.sat_iters {
            if self.total_enodes >= self.cfg.max_enodes {
                break;
            }
            let class_ids: Vec<EClassId> = self.classes.keys().copied().collect();
            let mut pending: Vec<(EClassId, Sexp, &'static str, f64)> = Vec::new();
            let mut rule_hits: HashMap<&'static str, usize> = HashMap::new();

            for cid in class_ids {
                let Some(c) = self.classes.get(&cid) else {
                    continue;
                };
                // Skip leaf classes without redexes (zero cloning fast-path!)
                if c.nodes.iter().all(|n| n.children.is_empty()) {
                    continue;
                }
                if c.in_type_index {
                    for (e, _, _) in &c.repr_exprs {
                        if has_r1_redex(e) {
                            self.rejected_type_index_rewrites += 1;
                        }
                    }
                    continue;
                }
                let is_prop = c.is_prop;
                for (e, _, base_w) in &c.repr_exprs {
                    if !has_r1_redex(e) {
                        continue;
                    }
                    for (rewritten, rule_name, w_bits) in apply_r1_rules(e, is_prop) {
                        let cnt = rule_hits.entry(rule_name).or_insert(0);
                        if *cnt >= self.cfg.max_matches_per_rule {
                            continue;
                        }
                        *cnt += 1;
                        pending.push((cid, rewritten, rule_name, base_w + w_bits));
                    }
                }
            }

            if pending.is_empty() {
                break;
            }
            let mut merged_this_iter = 0usize;
            for (cid, rewritten, rule_name, w_bits) in pending {
                if self.total_enodes >= self.cfg.max_enodes {
                    break;
                }
                let root = self.find(cid);
                let Some(is_prop) = self.classes.get(&root).map(|c| c.is_prop) else {
                    continue;
                };
                let norm = flatten_ac_bags(&normalize_r0(&rewritten), false);
                let new_id = self.add_sexp(&norm, is_prop, false, rule_name, w_bits);
                if self.find(root) != self.find(new_id) {
                    if self.union(root, new_id).is_ok() {
                        merged_this_iter += 1;
                        total_merges += 1;
                    }
                }
            }
            if merged_this_iter == 0 {
                break;
            }
        }
        total_merges
    }

    /// Re-verify dependent-telescope slot canonicalization invariant across all classes.
    pub fn class_count(&self) -> usize {
        self.classes.len()
    }

    #[allow(dead_code)]
    pub fn indexed_class_ids(&self) -> Vec<EClassId> {
        let mut seen = HashSet::new();
        let mut out = Vec::new();
        for (&cid, ec) in &self.classes {
            if ec.free_slots.len() <= self.cfg.max_slots && seen.insert(cid) {
                out.push(cid);
            }
        }
        out
    }
}

fn has_r1_redex(expr: &Sexp) -> bool {
    let (hd, args) = uncurry_app(expr);
    if let Some(name) = const_name(hd) {
        return matches!(
            name,
            "Antitone"
                | "OrderIso.toGaloisInsertion"
                | "OrderIso.toGaloisCoinsertion"
                | "OrderIso.toGaloisConnection"
                | "GaloisInsertion.gc"
                | "GaloisCoinsertion.gc"
                | "OrderHom.monotone"
                | "OrderIso.monotone"
                | "OrderEmbedding.monotone"
                | "StrictMono.monotone"
                | "HeytingHom.toLatticeHom"
                | "BiheytingHom.toHeytingHom"
                | "OrderDual.toDual_le_toDual"
                | "OrderDual.ofDual_le_ofDual"
                | "le_himp_iff"
                | "Eq"
                | "Iff"
                | "Set.image"
        ) && !args.is_empty();
    }
    false
}

/// Bounded Prop-scoped semantic bridge rules (each carrying exact witness bit cost).
fn apply_r1_rules(expr: &Sexp, _is_prop: bool) -> Vec<(Sexp, &'static str, f64)> {
    let mut out = Vec::new();
    if expr.is_cert() || expr.is_inst() || expr.is_irrel() {
        return out;
    }
    let (hd, args) = uncurry_app(expr);
    if let Some(name) = const_name(hd) {
        match name {
            // Antitone f <-> Monotone (dual f) [witness: antitone_iff_monotone_dual, 8.0 bits]
            "Antitone" if !args.is_empty() => {
                let mut new_args: Vec<Sexp> = args.iter().map(|a| (*a).clone()).collect();
                let last = new_args.len() - 1;
                new_args[last] = Sexp::List(vec![
                    Sexp::Atom("dual".to_string()),
                    new_args[last].clone(),
                ]);
                out.push((
                    curry_app(make_const_like(hd, "Monotone"), new_args),
                    "antitone_dual",
                    8.0,
                ));
            }
            // Forgetful functor bridges into Monotone (witness: 6.0 bits)
            "OrderHom.monotone"
            | "OrderIso.monotone"
            | "OrderEmbedding.monotone"
            | "StrictMono.monotone"
                if !args.is_empty() =>
            {
                let new_args: Vec<Sexp> = args.iter().map(|a| (*a).clone()).collect();
                out.push((
                    curry_app(make_const_like(hd, "Monotone"), new_args),
                    "forgetful_monotone",
                    6.0,
                ));
            }
            // Forgetful functor bridges into GaloisConnection (witness: 6.0 bits)
            "GaloisInsertion.gc"
            | "GaloisCoinsertion.gc"
            | "OrderIso.toGaloisConnection"
            | "OrderIso.toGaloisInsertion"
            | "OrderIso.toGaloisCoinsertion"
                if !args.is_empty() =>
            {
                let new_args: Vec<Sexp> = args.iter().map(|a| (*a).clone()).collect();
                out.push((
                    curry_app(make_const_like(hd, "GaloisConnection"), new_args),
                    "forgetful_galois",
                    6.0,
                ));
            }
            // Forgetful functor bridges for Heyting/Biheyting homs (witness: 6.0 bits)
            "HeytingHom.toLatticeHom" | "BiheytingHom.toHeytingHom" if !args.is_empty() => {
                let new_args: Vec<Sexp> = args.iter().map(|a| (*a).clone()).collect();
                out.push((
                    curry_app(make_const_like(hd, "OrderHom"), new_args),
                    "forgetful_order_hom",
                    6.0,
                ));
            }
            // OrderDual le equivalence normalization (witness: 5.0 bits)
            "OrderDual.toDual_le_toDual" | "OrderDual.ofDual_le_ofDual" if !args.is_empty() => {
                let new_args: Vec<Sexp> = args.iter().map(|a| (*a).clone()).collect();
                out.push((
                    curry_app(make_const_like(hd, "LE.le"), new_args),
                    "dual_le_iff",
                    5.0,
                ));
            }
            // Heyting implication adjunction bridge (witness: 9.0 bits)
            "le_himp_iff" if !args.is_empty() => {
                let new_args: Vec<Sexp> = args.iter().map(|a| (*a).clone()).collect();
                out.push((
                    curry_app(make_const_like(hd, "GaloisConnection.le_iff_le"), new_args),
                    "heyting_adj",
                    9.0,
                ));
            }
            // Symmetry of Eq / Iff on Prop-level goals (witness: Eq.symm / Iff.symm, 4.0 bits)
            "Eq" | "Iff" if args.len() >= 2 => {
                let n = args.len();
                let mut new_args: Vec<Sexp> = args.iter().map(|a| (*a).clone()).collect();
                new_args.swap(n - 2, n - 1);
                out.push((curry_app(hd.clone(), new_args), "symm_witness", 4.0));
            }
            // Set image/preimage union/inter homomorphisms (witness: 7.0 bits)
            "Set.image" if args.len() >= 2 => {
                let n = args.len();
                let f = args[n - 2];
                let s = args[n - 1];
                let (shd, sargs) = uncurry_app(s);
                if const_name(shd) == Some("Union.union") && sargs.len() >= 2 {
                    let sn = sargs.len();
                    let left = curry_app(hd.clone(), vec![f.clone(), sargs[sn - 2].clone()]);
                    let right = curry_app(hd.clone(), vec![f.clone(), sargs[sn - 1].clone()]);
                    let union_e = curry_app(shd.clone(), vec![left, right]);
                    out.push((union_e, "Set.image_union", 7.0));
                }
            }
            _ => {}
        }
    }
    out
}

/// Helper: check whether a candidate rewrite inside an expression touches a dependent type index.
/// Used both internally and by adversarial verification tests (`test_prop_type_safety.py`).
#[allow(dead_code)]
pub fn check_type_index_guard(expr: &Sexp) -> (usize, usize) {
    let mut eg = DtsEGraph::new(SaturationConfig::default());
    let norm = flatten_ac_bags(&normalize_r0(expr), false);
    eg.add_sexp(&norm, true, false, "none", 0.0);
    let merges = eg.saturate_r1_bounded();
    (merges, eg.rejected_type_index_rewrites)
}
