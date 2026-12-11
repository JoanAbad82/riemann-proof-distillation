import CoefficientField
import Lean
open Lean Elab Command Meta
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace RPD
theorem coefficientField_formula_check {E : Type} [Field E] [NumberField E]
    (τ : E →+* ℂ) (ξ : ℂ) :
    rpdCoefficientField τ ξ =
      (IntermediateField.adjoin τ.toRatAlgHom.fieldRange {ξ}).restrictScalars ℚ := rfl
#print axioms coefficientField_formula_check
end RPD
run_cmd liftTermElabM do
  let env ← getEnv
  for i in [1,2,3,4,5] do
    let n := Name.mkStr `RPD.rpdCoefficientField s!"_proof_{i}"
    match env.find? n with
    | none => logInfo m!"AUX {n}: absent"
    | some c =>
      unless ← isProp c.type do throwError "not a proposition: {n}"
      let a ← Lean.collectAxioms n
      for ax in a do
        unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
      logInfo m!"AUX {n}: proposition=true axioms={a}"
  logInfo "SEMANTIC_CHECK_PASS"
