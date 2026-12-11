import CoefficientField
import Lean
open Lean Elab Command
set_option pp.proofs true
set_option pp.explicit true
set_option pp.universes true
set_option pp.fullNames true
set_option pp.maxSteps 1000000
set_option maxHeartbeats 4000000
run_cmd do
  let env ← getEnv
  let ns := env.constants.toList.filter (fun (n, _) => (`RPD.rpdCoefficientField).isPrefixOf n)
  for (n,c) in ns do
    logInfo m!"DECL {n} TYPE {c.type}"
    logInfo m!"DEPS {n} {c.getUsedConstantsAsSet.toArray}"
    if let some v := c.value? then
      logInfo m!"VALUE {n} {v}"
    let a ← Lean.collectAxioms n
    logInfo m!"AXIOMS {n} {a}"
  logInfo "COEFFICIENT_AUDIT_PASS"
