import Lean
import MathAbstract.Exporter
import Mathlib.Tactic.Translate.ToDual
import Mathlib.Tactic.Translate.ToAdditive

open Lean

/-- Extract authoritative `@[to_dual]` and `@[to_additive]` twin maps directly from Mathlib4 `v4.36.0` env extensions. -/
def extractMathlibTwins (env : Environment) : (Array (String × String) × Array (String × String)) := Id.run do
  let mut dualPairs : Array (String × String) := #[]
  let mut addPairs : Array (String × String) := #[]
  let numMods := env.header.moduleNames.size
  for modIdx in [0:numMods] do
    for (src, info) in Mathlib.Tactic.ToDual.translations.getModuleEntries env modIdx do
      if src != info.translation then
        dualPairs := dualPairs.push (info.translation.toString, src.toString)
    for (src, info) in Mathlib.Tactic.ToAdditive.translations.getModuleEntries env modIdx do
      if src != info.translation then
        addPairs := addPairs.push (info.translation.toString, src.toString)
  return (dualPairs, addPairs)

def main (args : List String) : IO UInt32 := do
  match MathAbstract.Exporter.parseArgs args with
  | .error msg =>
    IO.eprintln s!"exporter usage error: {msg}"
    IO.eprintln "Usage: exporter --modules-file <path.txt> --out <export.jsonl> --class-dag-out <class_dag.json> [--max-decls N] [--include-private false]"
    return 2
  | .ok cfg =>
    MathAbstract.Exporter.runExporter cfg extractMathlibTwins
