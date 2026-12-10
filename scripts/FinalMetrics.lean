import Main
import Lean
open Lean Elab Command
set_option maxHeartbeats 4000000
partial def syntaxNodes : Expr → Nat
  | .app f a => 1 + syntaxNodes f + syntaxNodes a
  | .lam _ t b _ | .forallE _ t b _ => 1 + syntaxNodes t + syntaxNodes b
  | .letE _ t v b _ => 1 + syntaxNodes t + syntaxNodes v + syntaxNodes b
  | .mdata _ e | .proj _ _ e => 1 + syntaxNodes e
  | _ => 1
run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let roots := [`riemannHypothesis,`riemannZeta_eq_zero_re,
    `LFunction_ne_zero_of_half_lt_re,`LFunction_eq_zero_re,`LFunction_eq_zero_re_of_isPrimitive]
  let start ← IO.monoNanosNow
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[]
  for n in roots do
    seen := seen.insert n
    pending := pending.push n
  let mut i : Nat := 0
  let mut counts : Std.HashMap Name Nat := {}
  let mut rows : Array String := #[]
  let mut axioms : NameSet := {}
  while i < pending.size do
    let n := pending[i]!
    i := i+1
    let some ci := env.find? n | throwError "missing declaration {n}"
    if let .axiomInfo _ := ci then axioms := axioms.insert n
    let m := (env.getModuleIdxFor? n).map (fun j => names[j.toNat]!) |>.getD `Unknown
    counts := counts.insert m ((counts[m]?).getD 0 + 1)
    rows := rows.push (toString m ++ "\t" ++ toString n)
    for dep in ci.getUsedConstantsAsSet.toArray do
      if !seen.contains dep then
        seen := seen.insert dep
        pending := pending.push dep
  let elapsed := (← IO.monoNanosNow) - start
  let original := seen.contains `New.star_inequality
  let variant := seen.contains `New.Data.rpd_star_inequality
  unless original != variant do throwError "ambiguous baseline"
  let arm := if original then "baseline" else "final-variant"
  let p := "./" ++ arm ++ "/"
  for a in axioms.toArray do
    unless [`propext,`Classical.choice,`Quot.sound].contains a do throwError "unexpected axiom {a}"
  logInfo m!"FINAL_METRICS arm={arm} roots=5 declarations={seen.toArray.size} imported_modules={names.size} reached_modules={counts.size} missing=0 axioms={axioms.toArray} traversal_ns={elapsed}"
  logInfo m!"ORIGINAL_STAR={original} VARIANT_STAR={variant}"
  for n in [`New.exists_elementary_divisors_mod_summand,`New.card_add_card_le_mul_finrank,
    `New.card_le_mul_finrank_of_dual_rows,`New.exists_mul_inv_eq_mul_diagonal,
    `New.prod_dvd_pow_sum_card,`New.FrobeniusCycle.dvd_of_forall_dvd_mul_inv_apply] do
    logInfo m!"EDGE_HELPER {n}: {seen.contains n}"
  IO.FS.writeFile (p ++ "declarations.tsv") (String.intercalate "\n" rows.toList ++ "\n")
  IO.FS.writeFile (p ++ "modules.tsv") (String.intercalate "\n" (names.toList.map (fun m => toString m ++ "\t" ++ toString ((counts[m]?).getD 0))) ++ "\n")
  let mut ts : Array TheoremVal := #[]
  for root in roots do
    let some (.thmInfo th) := env.find? root | throwError "missing theorem {root}"
    ts := ts.push th
    logInfo m!"ROOT {root} type={th.type} tree_nodes={syntaxNodes th.value}"
  for trial in ([1,2,3] : List Nat) do
    let t ← IO.monoNanosNow
    for j in [:ts.size] do
      let th := ts[j]!
      match env.unlockAsync.addDeclCore 4000000 2000 (.thmDecl {th with name := Name.mkSimple s!"rpdFinalReplay_{trial}_{j}"}) none true with
      | .ok _ => pure ()
      | .error _ => throwError "kernel check failed {th.name}"
    logInfo m!"FINAL_KERNEL_ROOTS trial={trial} ns={(← IO.monoNanosNow)-t} checked={ts.size}"
  logInfo "FINAL_METRICS_PASS"
