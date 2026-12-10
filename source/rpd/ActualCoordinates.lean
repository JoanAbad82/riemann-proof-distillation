import FiniteClassModel

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Module LinearMap Submodule Finset Matrix
open scoped Polynomial
namespace New.DescentPair
open LevelPlaces.LevelForm
variable {E r n : Type} [Field E] [CMType E] [WeilData E]
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  (O : DescentPair E r n) (F : IntermediateField ℚ ℂ)

omit [WeilData E] in
theorem rpd_weightRep_preserves_field
    (hE : ∀ (σ : E →+* ℂ) (a : E), σ a ∈ F)
    (γ : U (stdSpace E n).J) (v : WeylIndex n O.columnCount → ℂ)
    (hv : ∀ i, v i ∈ F) (i : WeylIndex n O.columnCount) :
    (stdSpace E n).weightRep O.columnCount O.detExp γ v i ∈ F := by
  rw [stdSpace_weightRep_apply, Matrix.mulVec, dotProduct]
  exact sum_mem fun j _ ↦ mul_mem
    (RPD.rpd_weightMatrix_descends F hE O.columnCount O.detExp γ i j) (hv j)

omit [WeilData E] in
theorem rpd_residueLevelChar_one_of_empty [IsEmpty O.TwistIndex]
    (k : descentResidueLevel O.toLevelPlaces O.incl) :
    O.residueLevelChar k = 1 := by
  rw [O.residueLevelChar_apply]
  exact Fintype.prod_empty _

omit [WeilData E] in
/-- The actual Hecke operator maps forms with values in F to forms with
values in F. This is separate from the spanning/base-change obligation. -/
theorem rpd_hecke_values_mem_field {w : FinPlace E} (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure) (X : ℂ) (hX : X ∈ F)
    (y : O.FormV) (hy : ∀ (g : Gf E n) (i : WeylIndex n O.columnCount), y g i ∈ F)
    (g : Gf E n) (i : WeylIndex n O.columnCount) :
    O.heckePolyOnForms hw hS X y g i ∈ F := by
  classical
  let v : AlgForm (E := E) n O.columnCount O.detExp := y.toSmoothForm
  have hsph : v ∈ sphericalAt (algFormRep O.columnCount O.detExp) w := y.mem_sphericalAt hS
  have hv : ∀ (j : ℕ) (g' : Gf E n) (i' : WeylIndex n O.columnCount),
      (heckeSplit (algFormRep O.columnCount O.detExp) hw j v).val g' i' ∈ F := by
    intro j g' i'
    rw [heckeSplit, heckeGL_eq_sum ((mem_sphericalAt_iff hw).mp hsph)]
    simp only [Submodule.coe_sum, Finset.sum_apply]
    apply sum_mem
    intro U hU
    exact hy _ _
  change (heckePolyOp (algFormRep O.columnCount O.detExp) hw X v).val g i ∈ F
  change ((∑ j ∈ Finset.range (Fintype.card n + 1), ((-X)^j * w.q ^ j.choose 2) •
    heckeSplit (algFormRep O.columnCount O.detExp) hw j) v).val g i ∈ F
  rw [LinearMap.sum_apply]
  simp only [Submodule.coe_sum, Finset.sum_apply, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact sum_mem fun j _ ↦ mul_mem
    (mul_mem (pow_mem (neg_mem hX) _) (pow_mem (natCast_mem _ _) _)) (hv j g i)

#print axioms rpd_weightRep_preserves_field
#print axioms rpd_residueLevelChar_one_of_empty
#print axioms rpd_hecke_values_mem_field
end New.DescentPair

