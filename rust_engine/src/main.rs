//! Standalone Rust CLI for `mathabstract-engine` matching `contracts/ir_schema.md` §6.

mod dts_au;
mod dts_egraph;
mod json;
mod sexp;
mod stitch_baseline;

use dts_au::{run_dts_egau, DtsAuConfig};
use dts_egraph::SaturationConfig;
use json::{parse_json, JsonValue};
use sexp::{parse_sexp, CandidateRecord, ExportDecl, FrozenCostModel, Sexp};
use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::time::Instant;
use stitch_baseline::{run_flat_lgg, run_stitch, StitchConfig};

struct CliArgs {
    input: String,
    method: String,
    out: String,
    metrics_out: String,
    max_arity: usize,
    min_support: usize,
    min_modules: usize,
    max_enodes: usize,
    sat_iters: usize,
    max_candidates: usize,
    track: String,
}

fn parse_args() -> Result<CliArgs, String> {
    let args: Vec<String> = std::env::args().collect();
    let mut input = String::new();
    let mut method = String::new();
    let mut out = String::new();
    let mut metrics_out = String::new();
    let mut max_arity = 6usize;
    let mut min_support = 3usize;
    let mut min_modules = 2usize;
    let mut max_enodes = 500_000usize;
    let mut sat_iters = 2usize;
    let mut max_candidates = 100usize;
    let mut track = "proof_core".to_string();

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--input" => {
                i += 1;
                input = args.get(i).cloned().unwrap_or_default();
            }
            "--method" => {
                i += 1;
                method = args.get(i).cloned().unwrap_or_default();
            }
            "--out" => {
                i += 1;
                out = args.get(i).cloned().unwrap_or_default();
            }
            "--metrics-out" => {
                i += 1;
                metrics_out = args.get(i).cloned().unwrap_or_default();
            }
            "--max-arity" => {
                i += 1;
                max_arity = args
                    .get(i)
                    .and_then(|s| s.parse().ok())
                    .unwrap_or(6);
            }
            "--min-support" => {
                i += 1;
                min_support = args
                    .get(i)
                    .and_then(|s| s.parse().ok())
                    .unwrap_or(3);
            }
            "--min-modules" => {
                i += 1;
                min_modules = args
                    .get(i)
                    .and_then(|s| s.parse().ok())
                    .unwrap_or(2);
            }
            "--max-enodes" => {
                i += 1;
                max_enodes = args
                    .get(i)
                    .and_then(|s| s.parse().ok())
                    .unwrap_or(500_000);
            }
            "--sat-iters" => {
                i += 1;
                sat_iters = args
                    .get(i)
                    .and_then(|s| s.parse().ok())
                    .unwrap_or(2);
            }
            "--max-candidates" => {
                i += 1;
                max_candidates = args
                    .get(i)
                    .and_then(|s| s.parse().ok())
                    .unwrap_or(100);
            }
            "--track" => {
                i += 1;
                track = args
                    .get(i)
                    .cloned()
                    .unwrap_or_else(|| "proof_core".to_string());
            }
            other => {
                return Err(format!("Unknown CLI flag: {}", other));
            }
        }
        i += 1;
    }

    if input.is_empty() || method.is_empty() || out.is_empty() || metrics_out.is_empty() {
        return Err(
            "Usage: mathabstract-engine --input <export.jsonl> --method <b0_stitch|b1_stitch|b2_lgg|dts_egau|no_c15_stitch> --out <candidates.jsonl> --metrics-out <metrics.json>"
                .to_string(),
        );
    }
    if !matches!(
        method.as_str(),
        "b0_stitch" | "b1_stitch" | "b2_lgg" | "dts_egau" | "no_c15_stitch"
    ) {
        return Err(format!("Unsupported --method '{}'", method));
    }

    Ok(CliArgs {
        input,
        method,
        out,
        metrics_out,
        max_arity,
        min_support,
        min_modules,
        max_enodes,
        sat_iters,
        max_candidates,
        track,
    })
}

fn load_export_jsonl(path: &str) -> Result<Vec<ExportDecl>, String> {
    let f = File::open(path).map_err(|e| format!("Failed to open {}: {}", path, e))?;
    let reader = BufReader::new(f);
    let mut decls = Vec::new();
    for (lineno, line_res) in reader.lines().enumerate() {
        let line = line_res.map_err(|e| e.to_string())?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let jv = parse_json(trimmed)
            .map_err(|e| format!("{}:{}: JSON parse error: {}", path, lineno + 1, e))?;
        let decl_name = jv
            .get("decl_name")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .to_string();
        let module = jv
            .get("module")
            .and_then(|v| v.as_str())
            .unwrap_or("Unknown")
            .to_string();
        let kind = jv
            .get("kind")
            .and_then(|v| v.as_str())
            .unwrap_or("theorem")
            .to_string();
        let is_prop = jv.get("is_prop").and_then(|v| v.as_bool()).unwrap_or(true);
        let is_private = jv
            .get("is_private")
            .and_then(|v| v.as_bool())
            .unwrap_or(false);
        let is_twin = jv
            .get("is_to_dual_or_additive_twin")
            .and_then(|v| v.as_bool())
            .unwrap_or(false);
        let twin_source = jv
            .get("twin_source")
            .and_then(|v| v.as_str())
            .map(|s| s.to_string());
        let level_params = jv
            .get("level_params")
            .and_then(|v| v.as_array())
            .map(|arr| {
                arr.iter()
                    .filter_map(|x| x.as_str().map(|s| s.to_string()))
                    .collect()
            })
            .unwrap_or_default();

        let parse_opt = |key: &str| -> Option<Sexp> {
            jv.get(key)
                .and_then(|v| v.as_str())
                .filter(|s| !s.trim().is_empty())
                .and_then(|s| parse_sexp(s).ok())
        };
        let stmt_norm_sexp = parse_opt("stmt_norm_sexp");
        let proof_c0_c4_sexp = parse_opt("proof_c0_c4_sexp");
        let proof_no_c15_sexp = parse_opt("proof_no_c15_sexp").or_else(|| proof_c0_c4_sexp.clone());

        decls.push(ExportDecl {
            decl_name,
            module,
            kind,
            is_prop,
            is_private,
            is_to_dual_or_additive_twin: is_twin,
            twin_source,
            level_params,
            stmt_norm_sexp,
            proof_c0_c4_sexp,
            proof_no_c15_sexp,
            proof_raw_dag_nodes: jv
                .get("proof_raw_dag_nodes")
                .and_then(|v| v.as_i64())
                .unwrap_or(0) as usize,
            proof_c0_c4_dag_nodes: jv
                .get("proof_c0_c4_dag_nodes")
                .and_then(|v| v.as_i64())
                .unwrap_or(0) as usize,
            proof_no_c15_dag_nodes: jv
                .get("proof_no_c15_dag_nodes")
                .and_then(|v| v.as_i64())
                .unwrap_or(0) as usize,
            boilerplate_collapsed_nodes: jv
                .get("boilerplate_collapsed_nodes")
                .and_then(|v| v.as_i64())
                .unwrap_or(0) as usize,
        });
    }
    Ok(decls)
}

fn candidate_to_json(c: &CandidateRecord) -> JsonValue {
    let mut obj = BTreeMap::new();
    obj.insert(
        "candidate_id".to_string(),
        JsonValue::Str(c.candidate_id.clone()),
    );
    obj.insert("method".to_string(), JsonValue::Str(c.method.clone()));
    obj.insert("track".to_string(), JsonValue::Str(c.track.clone()));
    obj.insert(
        "pattern_sexp".to_string(),
        JsonValue::Str(c.pattern_sexp.clone()),
    );
    obj.insert(
        "type_sexp".to_string(),
        match &c.type_sexp {
            Some(s) => JsonValue::Str(s.clone()),
            None => JsonValue::Null,
        },
    );
    obj.insert("arity".to_string(), JsonValue::Number(c.arity as f64));
    let slots = c
        .slots
        .iter()
        .map(|s| {
            let mut m = BTreeMap::new();
            m.insert("slot".to_string(), JsonValue::Str(s.slot.clone()));
            m.insert(
                "type_sexp".to_string(),
                match &s.type_sexp {
                    Some(ts) => JsonValue::Str(ts.clone()),
                    None => JsonValue::Null,
                },
            );
            m.insert("is_prop".to_string(), JsonValue::Bool(s.is_prop));
            m.insert("order".to_string(), JsonValue::Number(s.order as f64));
            JsonValue::Object(m)
        })
        .collect();
    obj.insert("slots".to_string(), JsonValue::Array(slots));
    obj.insert(
        "required_classes".to_string(),
        JsonValue::Array(
            c.required_classes
                .iter()
                .map(|s| JsonValue::Str(s.clone()))
                .collect(),
        ),
    );
    let matches = c
        .matched_decls
        .iter()
        .map(|m| {
            let mut mo = BTreeMap::new();
            mo.insert("decl_name".to_string(), JsonValue::Str(m.decl_name.clone()));
            mo.insert("module".to_string(), JsonValue::Str(m.module.clone()));
            let mut sm = BTreeMap::new();
            for (k, v) in &m.subst {
                sm.insert(k.clone(), JsonValue::Str(v.clone()));
            }
            mo.insert("subst".to_string(), JsonValue::Object(sm));
            mo.insert(
                "transport_wrapper".to_string(),
                JsonValue::Str(m.transport_wrapper.clone()),
            );
            mo.insert(
                "witness_bits".to_string(),
                JsonValue::Number(m.witness_bits),
            );
            mo.insert(
                "saved_bits_est".to_string(),
                JsonValue::Number(m.saved_bits_est),
            );
            JsonValue::Object(mo)
        })
        .collect();
    obj.insert("matched_decls".to_string(), JsonValue::Array(matches));
    obj.insert(
        "pattern_bits".to_string(),
        JsonValue::Number(c.pattern_bits),
    );
    obj.insert(
        "delta_m_skel_est".to_string(),
        JsonValue::Number(c.delta_m_skel_est),
    );
    obj.insert(
        "support_decls".to_string(),
        JsonValue::Number(c.support_decls as f64),
    );
    obj.insert(
        "support_modules".to_string(),
        JsonValue::Number(c.support_modules as f64),
    );
    obj.insert(
        "is_boilerplate_pattern".to_string(),
        JsonValue::Bool(c.is_boilerplate_pattern),
    );
    obj.insert(
        "stitch_missed".to_string(),
        JsonValue::Bool(c.stitch_missed),
    );
    JsonValue::Object(obj)
}

fn main() {
    let t0 = Instant::now();
    let cli = match parse_args() {
        Ok(c) => c,
        Err(e) => {
            eprintln!("error: {}", e);
            std::process::exit(2);
        }
    };

    let all_decls = match load_export_jsonl(&cli.input) {
        Ok(d) => d,
        Err(e) => {
            eprintln!("error: {}", e);
            std::process::exit(1);
        }
    };

    // Tier-1 Prop-only scope lock on `proof_core` track + filter empty expressions
    let mut active_decls = Vec::new();
    let mut active_exprs = Vec::new();
    let mut skipped_non_prop = 0usize;
    let mut skipped_twins = 0usize;

    for d in all_decls {
        if cli.track == "proof_core" && !d.is_prop {
            skipped_non_prop += 1;
            continue;
        }
        if d.is_to_dual_or_additive_twin {
            skipped_twins += 1;
            continue;
        }
        let opt_expr = match (cli.track.as_str(), cli.method.as_str()) {
            ("stmt_norm", _) => d.stmt_norm_sexp.clone(),
            (_, "no_c15_stitch") => d.proof_no_c15_sexp.clone(),
            _ => d.proof_c0_c4_sexp.clone(),
        };
        if let Some(expr) = opt_expr {
            active_decls.push(d);
            active_exprs.push(expr);
        }
    }

    let cost_model = FrozenCostModel::build(&active_exprs);
    let total_corpus_bits: f64 = active_exprs.iter().map(|e| cost_model.expr_bits(e)).sum();

    let mut dts_extra: Option<dts_au::DtsAuMetrics> = None;
    let candidates = match cli.method.as_str() {
        "b0_stitch" | "b1_stitch" => {
            let cfg = StitchConfig {
                max_arity: cli.max_arity,
                min_support: cli.min_support,
                min_modules: cli.min_modules,
                max_candidates: cli.max_candidates,
                beam_expansions: 600,
                allow_boilerplate: false,
            };
            run_stitch(
                &active_decls,
                &active_exprs,
                &cost_model,
                &cfg,
                &cli.method,
                &cli.track,
            )
        }
        "no_c15_stitch" => {
            // Explicitly allow boilerplate patterns to measure C1.5 false-positive reduction!
            let cfg = StitchConfig {
                max_arity: cli.max_arity,
                min_support: cli.min_support,
                min_modules: cli.min_modules,
                max_candidates: cli.max_candidates,
                beam_expansions: 600,
                allow_boilerplate: true,
            };
            run_stitch(
                &active_decls,
                &active_exprs,
                &cost_model,
                &cfg,
                "no_c15_stitch",
                &cli.track,
            )
        }
        "b2_lgg" => {
            let cfg = StitchConfig {
                max_arity: cli.max_arity,
                min_support: cli.min_support,
                min_modules: cli.min_modules,
                max_candidates: cli.max_candidates,
                beam_expansions: 600,
                allow_boilerplate: false,
            };
            run_flat_lgg(&active_decls, &active_exprs, &cost_model, &cfg, &cli.track)
        }
        "dts_egau" => {
            let cfg = DtsAuConfig {
                max_arity: cli.max_arity,
                min_support: cli.min_support,
                min_modules: cli.min_modules,
                max_candidates: cli.max_candidates,
                beam_width: 32,
                sat: SaturationConfig {
                    max_enodes: cli.max_enodes,
                    sat_iters: cli.sat_iters,
                    max_matches_per_rule: 2_000,
                    max_slots: 6,
                },
            };
            let (cands, m) = run_dts_egau(
                &active_decls,
                &active_exprs,
                &cost_model,
                &cfg,
                &cli.track,
            );
            dts_extra = Some(m);
            cands
        }
        _ => unreachable!(),
    };

    if let Some(parent) = std::path::Path::new(&cli.out).parent() {
        if !parent.as_os_str().is_empty() {
            let _ = fs::create_dir_all(parent);
        }
    }
    if let Some(parent) = std::path::Path::new(&cli.metrics_out).parent() {
        if !parent.as_os_str().is_empty() {
            let _ = fs::create_dir_all(parent);
        }
    }

    let out_file = File::create(&cli.out).expect("create candidates.jsonl");
    let mut writer = BufWriter::new(out_file);
    for c in &candidates {
        writeln!(writer, "{}", candidate_to_json(c).to_json_string())
            .expect("write candidate line");
    }
    writer.flush().expect("flush candidates");

    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let total_delta_bits: f64 = candidates.iter().map(|c| c.delta_m_skel_est).sum();
    let boilerplate_cands = candidates
        .iter()
        .filter(|c| c.is_boilerplate_pattern)
        .count();
    let semantic_cands = candidates.len().saturating_sub(boilerplate_cands);
    let stitch_missed_cands = candidates.iter().filter(|c| c.stitch_missed).count();

    let mut metrics = BTreeMap::new();
    metrics.insert("method".to_string(), JsonValue::Str(cli.method.clone()));
    metrics.insert("track".to_string(), JsonValue::Str(cli.track.clone()));
    metrics.insert(
        "active_decls".to_string(),
        JsonValue::Number(active_decls.len() as f64),
    );
    metrics.insert(
        "skipped_non_prop".to_string(),
        JsonValue::Number(skipped_non_prop as f64),
    );
    metrics.insert(
        "skipped_twins".to_string(),
        JsonValue::Number(skipped_twins as f64),
    );
    metrics.insert(
        "vocab_size".to_string(),
        JsonValue::Number(cost_model.vocab_size as f64),
    );
    metrics.insert(
        "total_corpus_bits".to_string(),
        JsonValue::Number(total_corpus_bits),
    );
    metrics.insert(
        "candidates_total".to_string(),
        JsonValue::Number(candidates.len() as f64),
    );
    metrics.insert(
        "candidates_semantic".to_string(),
        JsonValue::Number(semantic_cands as f64),
    );
    metrics.insert(
        "candidates_boilerplate".to_string(),
        JsonValue::Number(boilerplate_cands as f64),
    );
    metrics.insert(
        "candidates_stitch_missed".to_string(),
        JsonValue::Number(stitch_missed_cands as f64),
    );
    metrics.insert(
        "sum_delta_m_skel_est".to_string(),
        JsonValue::Number(total_delta_bits),
    );
    metrics.insert(
        "top_delta_m_skel_est".to_string(),
        JsonValue::Number(
            candidates
                .first()
                .map(|c| c.delta_m_skel_est)
                .unwrap_or(0.0),
        ),
    );
    metrics.insert("elapsed_ms".to_string(), JsonValue::Number(elapsed_ms));
    if let Some(m) = dts_extra {
        metrics.insert(
            "egraph_enodes".to_string(),
            JsonValue::Number(m.total_enodes as f64),
        );
        metrics.insert(
            "egraph_eclasses".to_string(),
            JsonValue::Number(m.total_eclasses as f64),
        );
        metrics.insert(
            "r1_merges".to_string(),
            JsonValue::Number(m.r1_merges as f64),
        );
        metrics.insert(
            "rejected_sort_merges".to_string(),
            JsonValue::Number(m.rejected_sort_merges as f64),
        );
        metrics.insert(
            "rejected_type_index_rewrites".to_string(),
            JsonValue::Number(m.rejected_type_index_rewrites as f64),
        );
        metrics.insert(
            "surviving_buckets".to_string(),
            JsonValue::Number(m.surviving_buckets as f64),
        );
    }

    fs::write(
        &cli.metrics_out,
        JsonValue::Object(metrics).to_json_string(),
    )
    .expect("write metrics json");
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dts_egraph::{check_type_index_guard, flatten_ac_bags, normalize_r0, DtsEGraph};

    fn make_decl(name: &str, module: &str, expr_str: &str) -> (ExportDecl, Sexp) {
        let e = parse_sexp(expr_str).unwrap();
        let d = ExportDecl {
            decl_name: name.to_string(),
            module: module.to_string(),
            kind: "theorem".to_string(),
            is_prop: true,
            is_private: false,
            is_to_dual_or_additive_twin: false,
            twin_source: None,
            level_params: vec![],
            stmt_norm_sexp: None,
            proof_c0_c4_sexp: Some(e.clone()),
            proof_no_c15_sexp: Some(e.clone()),
            proof_raw_dag_nodes: 20,
            proof_c0_c4_dag_nodes: 10,
            proof_no_c15_dag_nodes: 20,
            boilerplate_collapsed_nodes: 10,
        };
        (d, e)
    }

    #[test]
    fn test_sexp_roundtrip_and_c1_c3_cost_guards() {
        let s = "(lam s0 (const Nat \"\") (app (cert grind (const True \"\")) (irrel (const P \"\") 42)))";
        let parsed = parse_sexp(s).unwrap();
        let cost = FrozenCostModel::build(&[parsed.clone()]);
        let irrel_node = parse_sexp("(irrel (const P \"\") 42)").unwrap();
        assert!(
            cost.expr_bits(&irrel_node) >= 42.0,
            "C3 irrel must retain full cut_bits"
        );
        let cert_node = parse_sexp("(cert grind (const HugeProof \"\"))").unwrap();
        assert!(sexp::is_boilerplate_pattern(&cert_node));
    }

    #[test]
    fn test_dual_nnf_termination_and_involution() {
        // Adversarial 40-deep nested dual/op alternating expression
        let mut s = "(app (app (const LE.le \"\") (app (app (const Sup.sup \"\") (slot s0)) (slot s1))) (const Top.top \"\"))".to_string();
        for i in 0..40 {
            if i % 2 == 0 {
                s = format!("(dual {})", s);
            } else {
                s = format!("(op {})", s);
            }
        }
        let expr = parse_sexp(&s).unwrap();
        let nf1 = normalize_r0(&expr);
        let nf2 = normalize_r0(&nf1);
        assert_eq!(nf1, nf2, "R0 Dual/Op-NNF must be idempotent & terminating");

        // Verify OrderDual swaps le + sup/inf + top/bot accurately
        let primal = parse_sexp(
            "(app (app (const LE.le \"\") (app (app (const Sup.sup \"\") (slot a)) (slot b))) (const Top.top \"\"))",
        )
        .unwrap();
        let dual_primal = normalize_r0(&Sexp::List(vec![Sexp::Atom("dual".into()), primal]));
        let expected = parse_sexp(
            "(app (app (const LE.le \"\") (const Bot.bot \"\")) (app (app (const Inf.inf \"\") (dual (slot a))) (dual (slot b))))",
        )
        .unwrap();
        assert_eq!(dual_primal, expected);
    }

    #[test]
    fn test_is_prop_sort_guard_blocks_sort_mismatch() {
        let mut eg = DtsEGraph::new(SaturationConfig::default());
        let p = parse_sexp("(const PropProof \"\")").unwrap();
        let t = parse_sexp("(const TypeVal \"\")").unwrap();
        let cp = eg.add_sexp(&p, true, false, "none", 0.0);
        let ct = eg.add_sexp(&t, false, false, "none", 0.0);
        assert!(eg.union(cp, ct).is_err());
        assert_eq!(eg.rejected_sort_merges, 1);
    }

    #[test]
    fn test_type_index_guard_blocks_r1_inside_type_annotation() {
        // Put an R1 redex (Antitone f) strictly inside a dependent `forall` type annotation
        let expr = parse_sexp(
            "(forall x (app (const Antitone \"\") (slot f)) (const Body \"\"))",
        )
        .unwrap();
        let (merges, rejected) = check_type_index_guard(&expr);
        assert_eq!(merges, 0, "R1 must NOT fire inside dependent type annotations");
        assert!(rejected >= 1, "Guard must record blocked type-index redex");
    }

    #[test]
    fn test_ac_bag_flattening_canonicalizes_comm_assoc() {
        let a = parse_sexp(
            "(app (app (const Sup.sup \"\") (app (app (const Sup.sup \"\") (slot c)) (slot a))) (slot b))",
        )
        .unwrap();
        let b = parse_sexp(
            "(app (app (const Sup.sup \"\") (slot a)) (app (app (const Sup.sup \"\") (slot b)) (slot c)))",
        )
        .unwrap();
        assert_eq!(flatten_ac_bags(&a, false), flatten_ac_bags(&b, false));
    }

    #[test]
    fn test_dts_egau_beats_stitch_on_duality_and_ac_benchmark() {
        // 4 multi-step order proofs across 2 modules:
        // ModA proves via `le_trans (sup_le (le_sup_left ...) (le_sup_right ...)) (le_top ...)`
        // ModB proves the exact OrderDual via `le_trans (bot_le ...) (le_inf (inf_le_left ...) (inf_le_right ...))`
        // Stitch sees 0 shared syntactic pattern with support >= 3 across >= 2 modules,
        // while DTS-EGAU unifies ALL 4 proofs modulo OrderDual with positive net MDL after billing 12-bit witness!
        let cases = vec![
            (
                "thm_sup_1",
                "ModA",
                "(app (app (const le_trans \"\") (app (app (const sup_le \"\") (app (app (const le_sup_left \"\") (slot x)) (const Top.top \"\"))) (app (app (const le_sup_right \"\") (slot x)) (const Top.top \"\")))) (app (const le_top \"\") (app (app (const Sup.sup \"\") (slot x)) (const Top.top \"\"))))",
            ),
            (
                "thm_sup_2",
                "ModA",
                "(app (app (const le_trans \"\") (app (app (const sup_le \"\") (app (app (const le_sup_left \"\") (slot y)) (const Top.top \"\"))) (app (app (const le_sup_right \"\") (slot y)) (const Top.top \"\")))) (app (const le_top \"\") (app (app (const Sup.sup \"\") (slot y)) (const Top.top \"\"))))",
            ),
            (
                "thm_inf_1",
                "ModB",
                "(app (app (const le_trans \"\") (app (const bot_le \"\") (app (app (const Inf.inf \"\") (slot u)) (const Bot.bot \"\")))) (app (app (const le_inf \"\") (app (app (const inf_le_left \"\") (slot u)) (const Bot.bot \"\"))) (app (app (const inf_le_right \"\") (slot u)) (const Bot.bot \"\"))))",
            ),
            (
                "thm_inf_2",
                "ModB",
                "(app (app (const le_trans \"\") (app (const bot_le \"\") (app (app (const Inf.inf \"\") (slot v)) (const Bot.bot \"\")))) (app (app (const le_inf \"\") (app (app (const inf_le_left \"\") (slot v)) (const Bot.bot \"\"))) (app (app (const inf_le_right \"\") (slot v)) (const Bot.bot \"\"))))",
            ),
        ];
        let mut decls = Vec::new();
        let mut exprs = Vec::new();
        for (n, m, s) in cases {
            let (d, e) = make_decl(n, m, s);
            decls.push(d);
            exprs.push(e);
        }
        let cost = FrozenCostModel::build(&exprs);
        let stitch_cfg = StitchConfig {
            max_arity: 6,
            min_support: 3,
            min_modules: 2,
            max_candidates: 20,
            beam_expansions: 2_000,
            allow_boilerplate: false,
        };
        let stitch_cands = run_stitch(&decls, &exprs, &cost, &stitch_cfg, "b1_stitch", "proof_core");

        let dts_cfg = DtsAuConfig {
            max_arity: 6,
            min_support: 3,
            min_modules: 2,
            max_candidates: 20,
            beam_width: 32,
            sat: SaturationConfig::default(),
        };
        let (dts_cands, _m) = run_dts_egau(&decls, &exprs, &cost, &dts_cfg, "proof_core");

        assert!(
            stitch_cands.is_empty(),
            "Syntactic Stitch must NOT cross sup/inf + le_top/bot_le across ModA/ModB with support >= 3"
        );
        assert!(
            !dts_cands.is_empty(),
            "DTS-EGAU MUST unify primal ModA + dual ModB theorems via OrderDual transport!"
        );
        assert!(dts_cands[0].support_decls >= 3 && dts_cands[0].support_modules >= 2);
        assert!(dts_cands[0].stitch_missed, "OrderDual-unified candidate must be flagged stitch_missed=true");
        assert!(dts_cands[0]
            .matched_decls
            .iter()
            .any(|m| m.transport_wrapper == "OrderDual" && m.witness_bits > 0.0));
    }

    #[test]
    fn test_dts_egau_dominates_b1_stitch_on_syntactic_and_semantic_benchmarks() {
        // Pure syntactic corpus: identical structure across 4 theorems / 2 modules
        let syn_cases = vec![
            (
                "syn_1",
                "ModA",
                "(app (app (const le_trans \"\") (app (app (const sup_le \"\") (app (app (const le_sup_left \"\") (slot x)) (slot a))) (app (app (const le_sup_right \"\") (slot x)) (slot a)))) (app (const le_top \"\") (slot x)))",
            ),
            (
                "syn_2",
                "ModA",
                "(app (app (const le_trans \"\") (app (app (const sup_le \"\") (app (app (const le_sup_left \"\") (slot y)) (slot b))) (app (app (const le_sup_right \"\") (slot y)) (slot b)))) (app (const le_top \"\") (slot y)))",
            ),
            (
                "syn_3",
                "ModB",
                "(app (app (const le_trans \"\") (app (app (const sup_le \"\") (app (app (const le_sup_left \"\") (slot z)) (slot c))) (app (app (const le_sup_right \"\") (slot z)) (slot c)))) (app (const le_top \"\") (slot z)))",
            ),
            (
                "syn_4",
                "ModB",
                "(app (app (const le_trans \"\") (app (app (const sup_le \"\") (app (app (const le_sup_left \"\") (slot w)) (slot d))) (app (app (const le_sup_right \"\") (slot w)) (slot d)))) (app (const le_top \"\") (slot w)))",
            ),
        ];
        let mut decls = Vec::new();
        let mut exprs = Vec::new();
        for (n, m, s) in syn_cases {
            let (d, e) = make_decl(n, m, s);
            decls.push(d);
            exprs.push(e);
        }
        let cost = FrozenCostModel::build(&exprs);
        let scfg = StitchConfig {
            max_arity: 6,
            min_support: 3,
            min_modules: 2,
            max_candidates: 20,
            beam_expansions: 600,
            allow_boilerplate: false,
        };
        let b1 = run_stitch(&decls, &exprs, &cost, &scfg, "b1_stitch", "proof_core");
        let dcfg = DtsAuConfig {
            max_arity: 6,
            min_support: 3,
            min_modules: 2,
            max_candidates: 20,
            beam_width: 32,
            sat: SaturationConfig::default(),
        };
        let (dts, _) = run_dts_egau(&decls, &exprs, &cost, &dcfg, "proof_core");
        let b1_sum: f64 = b1.iter().map(|c| c.delta_m_skel_est).sum();
        let dts_sum: f64 = dts.iter().map(|c| c.delta_m_skel_est).sum();
        assert!(b1_sum > 0.0, "Syntactic B1-Stitch must find positive compression");
        assert!(
            dts_sum + 1e-6 >= b1_sum,
            "DTS-EGAU ({}) must dominate B1-Stitch ({}) on syntactic benchmarks!",
            dts_sum,
            b1_sum
        );

        // Galois/OrderDual mixed corpus: 2 primal + 2 Galois-dual multi-step proofs across 2 modules
        let mixed_cases = vec![
            (
                "gal_1",
                "ModG1",
                "(app (app (const le_trans \"\") (app (app (const sup_le \"\") (app (app (const GaloisConnection.l_sup \"\") (slot f)) (const Bot.bot \"\"))) (app (app (const GaloisConnection.l_bot \"\") (slot f)) (const Bot.bot \"\")))) (app (app (const GaloisConnection.l_sSup \"\") (slot f)) (const Bot.bot \"\")))",
            ),
            (
                "gal_2",
                "ModG1",
                "(app (app (const le_trans \"\") (app (app (const sup_le \"\") (app (app (const GaloisConnection.l_sup \"\") (slot h)) (const Bot.bot \"\"))) (app (app (const GaloisConnection.l_bot \"\") (slot h)) (const Bot.bot \"\")))) (app (app (const GaloisConnection.l_sSup \"\") (slot h)) (const Bot.bot \"\")))",
            ),
            (
                "gal_3",
                "ModG2",
                "(app (app (const le_trans \"\") (app (app (const GaloisConnection.u_sInf \"\") (slot p)) (const Top.top \"\"))) (app (app (const le_inf \"\") (app (app (const GaloisConnection.u_inf \"\") (slot p)) (const Top.top \"\"))) (app (app (const GaloisConnection.u_top \"\") (slot p)) (const Top.top \"\"))))",
            ),
            (
                "gal_4",
                "ModG2",
                "(app (app (const le_trans \"\") (app (app (const GaloisConnection.u_sInf \"\") (slot r)) (const Top.top \"\"))) (app (app (const le_inf \"\") (app (app (const GaloisConnection.u_inf \"\") (slot r)) (const Top.top \"\"))) (app (app (const GaloisConnection.u_top \"\") (slot r)) (const Top.top \"\"))))",
            ),
        ];
        let mut mdecls = Vec::new();
        let mut mexprs = Vec::new();
        for (n, m, s) in mixed_cases {
            let (d, e) = make_decl(n, m, s);
            mdecls.push(d);
            mexprs.push(e);
        }
        let mcost = FrozenCostModel::build(&mexprs);
        let mb1 = run_stitch(&mdecls, &mexprs, &mcost, &scfg, "b1_stitch", "proof_core");
        let (mdts, _) = run_dts_egau(&mdecls, &mexprs, &mcost, &dcfg, "proof_core");
        let mb1_sum: f64 = mb1.iter().map(|c| c.delta_m_skel_est).sum();
        let mdts_sum: f64 = mdts.iter().map(|c| c.delta_m_skel_est).sum();
        assert!(
            mdts_sum > mb1_sum,
            "DTS-EGAU ({}) must STRICTLY beat B1-Stitch ({}) on Galois duality benchmark!",
            mdts_sum,
            mb1_sum
        );
        assert!(mdts.iter().any(|c| c.stitch_missed));
    }

    #[test]
    fn test_dts_egau_no_unreduced_dual_op_leak() {
        let mut decls = Vec::new();
        let mut exprs = Vec::new();
        for idx in 0..6 {
            let mut s = format!(
                "(app (app (const Sup.sup \"\") (const a{} \"\")) (app (app (const Inf.inf \"\") (const b{} \"\")) (const c{} \"\")))",
                idx, idx, idx
            );
            for d in 0..24 {
                let tag = if d % 3 != 0 { "dual" } else { "op" };
                s = format!("({} {})", tag, s);
            }
            let (d, e) = make_decl(&format!("deep_dual_{}", idx), &format!("Adv.DualMod{}", idx % 3), &s);
            decls.push(d);
            exprs.push(e);
        }
        let cost = FrozenCostModel::build(&exprs);
        let dcfg = DtsAuConfig {
            max_arity: 6,
            min_support: 3,
            min_modules: 2,
            max_candidates: 20,
            beam_width: 32,
            sat: SaturationConfig::default(),
        };
        let (cands, _) = run_dts_egau(&decls, &exprs, &cost, &dcfg, "proof_core");
        for c in &cands {
            assert!(
                !c.pattern_sexp.contains("(dual (dual") && !c.pattern_sexp.contains("(op (op"),
                "Unreduced dual/op leaked into DTS-EGAU pattern: {}",
                c.pattern_sexp
            );
        }
    }
}
