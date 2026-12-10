import New.OneLift.TestedForms
import KernelProjection

/- F03 candidate. Not accepted until compiled against the pinned upstream imports. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

open Polynomial Module LinearMap Submodule MonoidHom NumberField
open scoped Polynomial InnerProductSpace

namespace New.DescentPair

open Gf

variable {E r n : Type} [Field E] [CMType E]
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  (O : DescentPair E r n)

/-- Candidate: the actual Hecke operator commutes with the finite chosen-place action.
    Proof pattern: SelmerHypotheses.lean, range_typeProjection_mem_invtSubmodule. -/
theorem rpd_hecke_commute_formAction {w : FinPlace E} (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure) (X : ℂ) (g : O.ChosenGL r) :
    Commute (O.heckePolyOnForms hw hS X) (O.formAction g) := by
  refine LinearMap.ext fun y ↦ Subtype.ext ?_
  have h_off : ↑(liftResidue (firstBlockHom O.toLevelPlaces O.incl g)) ∈
      trivialOn n {w} := by
    grind [liftResidue, mem_trivialOn, mem_supportedOn]
  have h_comm (u : Gf E n) (hu : u ∈ supportedOn n {w}) :
      Commute u ↑(liftResidue (firstBlockHom O.toLevelPlaces O.incl g)) :=
    commute_supportedOn_trivialOn hu h_off
  refine (map_smul ..).trans (congrArg _ (map_heckePolyOp (algFormRep _ _ _) X
    fun u hu ↦ ?_).symm)
  rw [← Module.End.mul_apply, ← (h_comm u hu).map, Module.End.mul_apply]

/-- Candidate: extension from group elements to the original group-algebra action. -/
theorem rpd_groupAlgAction_hecke_comm {w : FinPlace E} (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure) (X : ℂ)
    (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (y : O.FormV) :
    O.groupAlgAction e₀ (O.heckePolyOnForms hw hS X y) =
      O.heckePolyOnForms hw hS X (O.groupAlgAction e₀ y) := by
  let f := O.heckePolyOnForms hw hS X
  have : Fintype (O.ChosenGL r) := Fintype.ofFinite _
  have h_apply (g : O.ChosenGL r) : f (O.formAction g y) = O.formAction g (f y) :=
    LinearMap.congr_fun (O.rpd_hecke_commute_formAction hw hS X g).eq y
  change O.groupAlgAction e₀ (f y) = f (O.groupAlgAction e₀ y)
  simp [asAlgebraHom_eq_sum, h_apply]

variable [WeilData E]

/-- Candidate: section 7 identity on the original tested forms, not all forms. -/
theorem rpd_actual_projection {w : FinPlace E} (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure)
    {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)} (he : IsCentralProj e₀)
    (Z : Submodule ℂ O.FormV)
    (hZ : Z ≤ (O.groupAlgAction e₀).range ⊓
      (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).ker)
    (y : O.FormV) (hy : O.IsOrthogonalToFalseLifts e₀ Zᗮ y)
    (d : ℕ) (Q : ℂ[X])
    (hfactor : (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).charpoly =
      Polynomial.X ^ d * Q) (hq : Q.eval 0 ≠ 0) :
    Z.starProjection y = RPD.kernelPoly (O.heckePolyOnForms hw hS
      (O.liftHeckeRoot w)) Q (O.groupAlgAction e₀ y) := by
  let A := O.heckePolyOnForms hw hS (O.liftHeckeRoot w)
  let P := O.groupAlgAction e₀
  have horth : ∀ z : O.FormV, A z = 0 → ∀ v : O.FormV, inner ℂ (A v) z = 0 :=
    fun z hz v ↦ O.innerAt_heckePolyOnForms_eq_zero hw hS _ 1 hz v
  have hcomm : ∀ v : O.FormV, P (A v) = A (P v) :=
    fun v ↦ O.rpd_groupAlgAction_hecke_comm hw hS (O.liftHeckeRoot w) e₀ v
  have hi : IsIdempotentElem P := he.1.map O.formAction.asAlgebraHom
  have hPidem : ∀ v : O.FormV, P (P v) = P v :=
    fun v ↦ LinearMap.congr_fun hi v
  have hPsymm : P.IsSymmetric := O.innerAt_groupAlgAction he 1
  have htest := O.mem_sup_ker_sup_range_of_isOrthogonalToFalseLifts hw hS he hy
  exact RPD.tested_starProjection_of_idempotent A P Q d hfactor hq horth
    hcomm hPidem hPsymm Z hZ y htest

#print axioms rpd_hecke_commute_formAction
#print axioms rpd_groupAlgAction_hecke_comm
#print axioms rpd_actual_projection

end New.DescentPair
