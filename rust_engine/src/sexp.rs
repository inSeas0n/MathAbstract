//! Canonical S-expression AST, parser, printer, and frozen empirical bit-cost table P_0.
//! Implements `contracts/ir_schema.md` §2 exactly.

use std::collections::{BTreeSet, HashMap};

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Sexp {
    Atom(String),
    List(Vec<Sexp>),
}

impl Sexp {
    pub fn head(&self) -> Option<&str> {
        match self {
            Sexp::Atom(s) => Some(s.as_str()),
            Sexp::List(v) => v.first().and_then(|x| match x {
                Sexp::Atom(h) => Some(h.as_str()),
                _ => None,
            }),
        }
    }

    pub fn is_cert(&self) -> bool {
        matches!(self.head(), Some("cert"))
    }

    pub fn is_irrel(&self) -> bool {
        matches!(self.head(), Some("irrel"))
    }

    pub fn is_inst(&self) -> bool {
        matches!(self.head(), Some("inst"))
    }

    pub fn is_hole(&self) -> bool {
        match self {
            Sexp::Atom(s) => s.starts_with("?h"),
            Sexp::List(v) if v.len() == 2 => {
                matches!(&v[0], Sexp::Atom(a) if a == "hole")
            }
            _ => false,
        }
    }

    pub fn irrel_cut_bits(&self) -> Option<f64> {
        if let Sexp::List(v) = self {
            if v.len() == 3 && matches!(&v[0], Sexp::Atom(h) if h == "irrel") {
                if let Sexp::Atom(bits_s) = &v[2] {
                    return bits_s.parse::<f64>().ok();
                }
            }
        }
        None
    }

    #[allow(dead_code)]
    pub fn node_count(&self) -> usize {
        match self {
            Sexp::Atom(_) => 1,
            Sexp::List(v) => {
                if self.is_cert() || self.is_inst() {
                    1
                } else {
                    1 + v.iter().skip(1).map(|c| c.node_count()).sum::<usize>()
                }
            }
        }
    }

    pub fn depth(&self) -> usize {
        match self {
            Sexp::Atom(_) => 0,
            Sexp::List(v) => {
                if self.is_cert() || self.is_inst() || v.len() <= 1 {
                    0
                } else {
                    1 + v.iter().skip(1).map(|c| c.depth()).max().unwrap_or(0)
                }
            }
        }
    }

    pub fn symbol_key(&self) -> String {
        match self {
            Sexp::Atom(s) => s.clone(),
            Sexp::List(v) => match v.first() {
                Some(Sexp::Atom(h)) => match h.as_str() {
                    "const" => {
                        if let Some(Sexp::Atom(name)) = v.get(1) {
                            format!("const:{}", name)
                        } else {
                            "const".to_string()
                        }
                    }
                    "inst" => {
                        if let Some(Sexp::Atom(cls)) = v.get(1) {
                            format!("inst:{}", cls)
                        } else {
                            "inst".to_string()
                        }
                    }
                    "cert" => {
                        if let Some(Sexp::Atom(fam)) = v.get(1) {
                            format!("cert:{}", fam)
                        } else {
                            "cert".to_string()
                        }
                    }
                    "ac_bag" => {
                        if let Some(Sexp::Atom(op)) = v.get(1) {
                            format!("ac_bag:{}", op)
                        } else {
                            "ac_bag".to_string()
                        }
                    }
                    other => other.to_string(),
                },
                _ => "list".to_string(),
            },
        }
    }

    pub fn to_sexp_string(&self) -> String {
        let mut out = String::new();
        self.write_sexp(&mut out);
        out
    }

    fn write_sexp(&self, out: &mut String) {
        match self {
            Sexp::Atom(s) => {
                if s.is_empty()
                    || s.chars()
                        .any(|c| c.is_whitespace() || matches!(c, '(' | ')' | '"'))
                {
                    out.push('"');
                    for ch in s.chars() {
                        if ch == '"' || ch == '\\' {
                            out.push('\\');
                        }
                        out.push(ch);
                    }
                    out.push('"');
                } else {
                    out.push_str(s);
                }
            }
            Sexp::List(items) => {
                out.push('(');
                for (i, it) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(' ');
                    }
                    it.write_sexp(out);
                }
                out.push(')');
            }
        }
    }

    /// Collect all `const` names appearing in this S-expression (excluding opaque `cert` interiors).
    pub fn collect_consts(&self, out: &mut BTreeSet<String>) {
        if self.is_cert() {
            return;
        }
        if let Sexp::List(v) = self {
            if matches!(v.first(), Some(Sexp::Atom(h)) if h == "const") {
                if let Some(Sexp::Atom(name)) = v.get(1) {
                    out.insert(name.clone());
                }
                return;
            }
            for child in v.iter().skip(1) {
                child.collect_consts(out);
            }
        }
    }

    /// Collect all `(inst ClassHead shared_id)` class heads.
    pub fn collect_classes(&self, out: &mut BTreeSet<String>) {
        if self.is_cert() {
            return;
        }
        if let Sexp::List(v) = self {
            if matches!(v.first(), Some(Sexp::Atom(h)) if h == "inst") {
                if let Some(Sexp::Atom(cls)) = v.get(1) {
                    out.insert(cls.clone());
                }
                return;
            }
            for child in v.iter().skip(1) {
                child.collect_classes(out);
            }
        }
    }

    /// Collect free `(slot sK)` names (not shadowed by `lam`/`forall`/`let`).
    pub fn collect_free_slots(&self, bound: &mut Vec<String>, out: &mut BTreeSet<String>) {
        if self.is_cert() {
            return;
        }
        if let Sexp::List(v) = self {
            match self.head() {
                Some("slot") => {
                    if let Some(Sexp::Atom(s)) = v.get(1) {
                        if !bound.contains(s) {
                            out.insert(s.clone());
                        }
                    }
                }
                Some("lam") | Some("forall") if v.len() >= 4 => {
                    v[2].collect_free_slots(bound, out);
                    let binder = match &v[1] {
                        Sexp::Atom(s) => s.clone(),
                        _ => String::new(),
                    };
                    bound.push(binder);
                    v[3].collect_free_slots(bound, out);
                    bound.pop();
                }
                Some("let") if v.len() >= 5 => {
                    v[2].collect_free_slots(bound, out);
                    v[3].collect_free_slots(bound, out);
                    let binder = match &v[1] {
                        Sexp::Atom(s) => s.clone(),
                        _ => String::new(),
                    };
                    bound.push(binder);
                    v[4].collect_free_slots(bound, out);
                    bound.pop();
                }
                _ => {
                    for child in v.iter().skip(1) {
                        child.collect_free_slots(bound, out);
                    }
                }
            }
        }
    }
}

pub fn parse_sexp(input: &str) -> Result<Sexp, String> {
    let bytes = input.as_bytes();
    let mut pos = 0usize;
    let res = parse_one(bytes, &mut pos)?;
    skip_ws(bytes, &mut pos);
    if pos != bytes.len() {
        return Err(format!("Trailing tokens in sexp at byte {}", pos));
    }
    Ok(res)
}

fn skip_ws(bytes: &[u8], pos: &mut usize) {
    while *pos < bytes.len() && bytes[*pos].is_ascii_whitespace() {
        *pos += 1;
    }
}

fn parse_one(bytes: &[u8], pos: &mut usize) -> Result<Sexp, String> {
    skip_ws(bytes, pos);
    if *pos >= bytes.len() {
        return Err("Unexpected EOF in sexp".to_string());
    }
    match bytes[*pos] {
        b'(' => {
            *pos += 1;
            let mut list = Vec::new();
            loop {
                skip_ws(bytes, pos);
                if *pos >= bytes.len() {
                    return Err("Unclosed '(' in sexp".to_string());
                }
                if bytes[*pos] == b')' {
                    *pos += 1;
                    return Ok(Sexp::List(list));
                }
                list.push(parse_one(bytes, pos)?);
            }
        }
        b')' => Err(format!("Unexpected ')' at byte {}", *pos)),
        b'"' => {
            *pos += 1;
            let mut s = String::new();
            while *pos < bytes.len() {
                let b = bytes[*pos];
                if b == b'"' {
                    *pos += 1;
                    return Ok(Sexp::Atom(s));
                } else if b == b'\\' {
                    *pos += 1;
                    if *pos < bytes.len() {
                        s.push(bytes[*pos] as char);
                        *pos += 1;
                    }
                } else {
                    let start = *pos;
                    while *pos < bytes.len() && bytes[*pos] != b'"' && bytes[*pos] != b'\\' {
                        *pos += 1;
                    }
                    let chunk = std::str::from_utf8(&bytes[start..*pos])
                        .map_err(|e| e.to_string())?;
                    s.push_str(chunk);
                }
            }
            Err("Unterminated quoted atom in sexp".to_string())
        }
        _ => {
            let start = *pos;
            while *pos < bytes.len()
                && !bytes[*pos].is_ascii_whitespace()
                && bytes[*pos] != b'('
                && bytes[*pos] != b')'
            {
                *pos += 1;
            }
            let atom = std::str::from_utf8(&bytes[start..*pos]).map_err(|e| e.to_string())?;
            Ok(Sexp::Atom(atom.to_string()))
        }
    }
}

/// Boilerplate elaboration/glue constants collapsed by (C1.5).
pub const BOILERPLATE_CONSTS: &[&str] = &[
    "of_eq_true",
    "eq_true",
    "Eq.trans",
    "Eq.mpr",
    "Eq.mp",
    "Eq.ndrec",
    "Eq.rec",
    "Eq.refl",
    "Eq.symm",
    "congrArg",
    "congrFun",
    "congrFun'",
    "congr",
    "eq_self",
    "iff_self",
    "id",
    "rfl",
    "trivial",
    "True.intro",
    "propext",
    "funext",
];

pub fn is_boilerplate_const(name: &str) -> bool {
    BOILERPLATE_CONSTS.contains(&name)
        || name.starts_with("Lean.Grind.")
        || name.starts_with("Int.Linear.")
        || name.starts_with("Lean.Omega.")
        || name.starts_with("Mathlib.Tactic.")
        || name.starts_with("Aesop.")
        || name.contains("._proof_")
}

/// Returns true iff a pattern has fewer than 2 non-boilerplate mathematical constants/operators
/// (e.g., pure `of_eq_true`/`Eq.trans`/`congrArg` glue or a single opaque `cert`).
pub fn is_boilerplate_pattern(sexp: &Sexp) -> bool {
    if sexp.is_cert() || sexp.is_inst() || sexp.is_irrel() {
        return true;
    }
    let mut consts = BTreeSet::new();
    sexp.collect_consts(&mut consts);
    let semantic_count = consts.iter().filter(|c| !is_boilerplate_const(c)).count();
    if semantic_count == 0 {
        return true;
    }
    // Check if total semantic occurrences (counting multiplicity) < 2
    let occs = count_semantic_const_occurrences(sexp);
    occs < 2
}

pub fn count_semantic_const_occurrences(sexp: &Sexp) -> usize {
    if sexp.is_cert() || sexp.is_inst() || sexp.is_irrel() || sexp.is_hole() {
        return 0;
    }
    match sexp {
        Sexp::Atom(_) => 0,
        Sexp::List(v) => match sexp.head() {
            Some("const") => {
                if let Some(Sexp::Atom(name)) = v.get(1) {
                    if is_boilerplate_const(name) {
                        0
                    } else {
                        1
                    }
                } else {
                    0
                }
            }
            Some("ac_bag") => {
                let op_score = match v.get(1) {
                    Some(Sexp::Atom(op)) if !is_boilerplate_const(op) => 1,
                    _ => 0,
                };
                op_score
                    + v.iter()
                        .skip(2)
                        .map(count_semantic_const_occurrences)
                        .sum::<usize>()
            }
            _ => v
                .iter()
                .skip(1)
                .map(count_semantic_const_occurrences)
                .sum::<usize>(),
        },
    }
}

/// Frozen empirical Shannon bit-cost table P_0 built ONCE before extraction.
#[derive(Debug, Clone)]
pub struct FrozenCostModel {
    pub symbol_bits: HashMap<String, f64>,
    pub vocab_size: usize,
    pub default_bits: f64,
    pub num_decls: usize,
}

impl FrozenCostModel {
    pub fn build(corpus: &[Sexp]) -> Self {
        let mut counts: HashMap<String, usize> = HashMap::new();
        let mut total: usize = 0;
        for expr in corpus {
            count_symbols(expr, &mut counts, &mut total);
        }
        let total_f = (total.max(1)) as f64;
        let mut symbol_bits = HashMap::with_capacity(counts.len());
        for (k, c) in &counts {
            let p = (*c as f64) / total_f;
            let bits = (-p.log2()).clamp(0.5, 24.0);
            symbol_bits.insert(k.clone(), bits);
        }
        let vocab_size = counts.len().max(16);
        let default_bits = (vocab_size as f64).log2().max(4.0);
        Self {
            symbol_bits,
            vocab_size,
            default_bits,
            num_decls: corpus.len().max(1),
        }
    }

    pub fn sym_bits(&self, key: &str) -> f64 {
        *self.symbol_bits.get(key).unwrap_or(&self.default_bits)
    }

    /// Conservative new-symbol pointer cost: log2(|Sigma_base| + k).
    pub fn new_symbol_bits(&self, k_index: usize) -> f64 {
        ((self.vocab_size + k_index.max(1)) as f64).log2()
    }

    /// Header overhead: declaration metadata + arity + typeclass binder cost.
    pub fn abstraction_header_bits(&self, arity: usize, num_classes: usize) -> f64 {
        let decl_meta = (self.num_decls.max(2) as f64).log2() + 16.0;
        decl_meta + 4.0 * (arity as f64) + 6.0 * (num_classes as f64)
    }

    /// Exact prefix-free skeleton bit length of an S-expression under frozen P_0.
    /// Enforces:
    /// - `(cert fam prop)` -> opaque leaf constant cost (immune to certificate-bloat gaming)
    /// - `(irrel prop cut_bits)` -> explicitly retains `cut_bits` (C3 anti-hallucination guard!)
    /// - `(inst ClassHead shared_id)` -> compact instance placeholder cost
    pub fn expr_bits(&self, expr: &Sexp) -> f64 {
        match expr {
            Sexp::Atom(s) => {
                if s.starts_with("?h") {
                    2.5 // hole reference slot
                } else {
                    self.sym_bits(s)
                }
            }
            Sexp::List(v) => {
                if expr.is_cert() {
                    return self.sym_bits(&expr.symbol_key()) + 4.0;
                }
                if let Some(cut_bits) = expr.irrel_cut_bits() {
                    return self.sym_bits("irrel") + cut_bits.max(0.0);
                }
                if expr.is_inst() {
                    return self.sym_bits(&expr.symbol_key()) + 2.0;
                }
                if expr.is_hole() {
                    return 2.5;
                }
                match expr.head() {
                    Some("const") | Some("slot") | Some("bvar") | Some("lit") | Some("sort") => {
                        self.sym_bits(&expr.symbol_key())
                    }
                    Some("ac_bag") => {
                        let base = self.sym_bits(&expr.symbol_key());
                        base + v
                            .iter()
                            .skip(2)
                            .map(|c| self.expr_bits(c) + 1.5)
                            .sum::<f64>()
                    }
                    _ => {
                        let base = self.sym_bits(&expr.symbol_key());
                        base + v
                            .iter()
                            .skip(1)
                            .map(|c| self.expr_bits(c) + 1.0)
                            .sum::<f64>()
                    }
                }
            }
        }
    }
}

fn count_symbols(expr: &Sexp, counts: &mut HashMap<String, usize>, total: &mut usize) {
    *counts.entry(expr.symbol_key()).or_insert(0) += 1;
    *total += 1;
    if expr.is_cert() || expr.is_inst() || expr.is_irrel() {
        return;
    }
    if let Sexp::List(v) = expr {
        match expr.head() {
            Some("const") | Some("slot") | Some("bvar") | Some("lit") | Some("sort") => {}
            Some("ac_bag") => {
                for c in v.iter().skip(2) {
                    count_symbols(c, counts, total);
                }
            }
            _ => {
                for c in v.iter().skip(1) {
                    count_symbols(c, counts, total);
                }
            }
        }
    }
}

/// Exported declaration record matching `contracts/ir_schema.md` §4.
#[allow(dead_code)]
#[derive(Debug, Clone)]
pub struct ExportDecl {
    pub decl_name: String,
    pub module: String,
    pub kind: String,
    pub is_prop: bool,
    pub is_private: bool,
    pub is_to_dual_or_additive_twin: bool,
    pub twin_source: Option<String>,
    pub level_params: Vec<String>,
    pub stmt_norm_sexp: Option<Sexp>,
    pub proof_c0_c4_sexp: Option<Sexp>,
    pub proof_no_c15_sexp: Option<Sexp>,
    pub proof_raw_dag_nodes: usize,
    pub proof_c0_c4_dag_nodes: usize,
    pub proof_no_c15_dag_nodes: usize,
    pub boilerplate_collapsed_nodes: usize,
}

#[derive(Debug, Clone)]
pub struct SlotRecord {
    pub slot: String,
    pub type_sexp: Option<String>,
    pub is_prop: bool,
    pub order: usize,
}

#[derive(Debug, Clone)]
pub struct MatchRecord {
    pub decl_name: String,
    pub module: String,
    pub subst: Vec<(String, String)>,
    pub transport_wrapper: String,
    pub witness_bits: f64,
    pub saved_bits_est: f64,
}

#[derive(Debug, Clone)]
pub struct CandidateRecord {
    pub candidate_id: String,
    pub method: String,
    pub track: String,
    pub pattern_sexp: String,
    pub type_sexp: Option<String>,
    pub arity: usize,
    pub slots: Vec<SlotRecord>,
    pub required_classes: Vec<String>,
    pub matched_decls: Vec<MatchRecord>,
    pub pattern_bits: f64,
    pub delta_m_skel_est: f64,
    pub support_decls: usize,
    pub support_modules: usize,
    pub is_boilerplate_pattern: bool,
    pub stitch_missed: bool,
}
