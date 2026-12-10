import ActualCoordinates
import CoefficientField

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Module LinearMap Submodule Finset
open scoped Polynomial TensorProduct
namespace New.DescentPair
open LevelPlaces.LevelForm
variable {E r n : Type} [Field E] [CMType E] [WeilData E]
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  (O : DescentPair E r n) (F : IntermediateField ℚ ℂ)

/-- F-valued functions in the *original* level space; all equivariance
relations are retained because these are subtypes of the original forms. -/
noncomputable def rpdFormField : Submodule F O.FormV where
  carrier := {y | ∀ (g : Gf E n) (i : WeylIndex n O.columnCount), y g i ∈ F}
  zero_mem' := by intro g i; exact zero_mem _
  add_mem' := by
    intro x y hx hy g i
    exact add_mem (hx g i) (hy g i)
  smul_mem' := by
    intro c y hy g i
    exact mul_mem c.property (hy g i)

omit [WeilData E] in
/-- The actual coordinate delta functions belong to the model. -/
theorem rpd_deltaForm_mem_field
    (hE : ∀ (σ : E →+* ℂ) (a : E), σ a ∈ F)
    (hχ : ∀ k : O.levelGroup, O.levelChar k ∈ F)
    (x : Gf E n) (v : WeylIndex n O.columnCount → ℂ) (hv : ∀ i, v i ∈ F) :
    (deltaForm stdEmbFin ((stdSpace E n).weightRep O.columnCount O.detExp) O.levelChar x v :
      O.FormV) ∈ O.rpdFormField F := by
  classical
  intro g i
  change (deltaForm stdEmbFin ((stdSpace E n).weightRep O.columnCount O.detExp) O.levelChar x v).val.val g i ∈ F
  rw [deltaForm_apply]
  simp only [Finset.sum_apply]
  apply sum_mem
  intro γ hγ
  split
  · rename_i h
    exact mul_mem (hχ _) (O.rpd_weightRep_preserves_field F hE γ⁻¹ v hv i)
  · exact zero_mem _

omit [WeilData E] in
/-- All actual complex forms are in the complex span of the F-valued
forms. The normalized delta reconstruction handles every stabilizer. -/
theorem rpd_formField_spans
    (hE : ∀ (σ : E →+* ℂ) (a : E), σ a ∈ F)
    (hχ : ∀ k : O.levelGroup, O.levelChar k ∈ F) :
    Submodule.span ℂ (O.rpdFormField F : Set O.FormV) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro y hy
  let S := Submodule.span ℂ (O.rpdFormField F : Set O.FormV)
  have he := rpd_normalized_delta_reconstruction stdEmbFin
    ((stdSpace E n).weightRep O.columnCount O.detExp) O.levelChar
    (fun c : StdClasses O.levelGroup ↦ c.out) Quot.out_eq y
  rw [← he]
  apply Submodule.sum_mem
  intro c hc
  apply Submodule.smul_mem
  have hv : y c.out = ∑ i : WeylIndex n O.columnCount,
      (y c.out i) • Pi.single i (1 : ℂ) := by
    funext j
    simp [Pi.single_apply]
  rw [hv, map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [map_smul]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact O.rpd_deltaForm_mem_field F hE hχ c.out (Pi.single i (1 : ℂ)) (by
    intro j
    by_cases h : j = i
    · subst j; simp
    · simp [h])

#print axioms rpd_deltaForm_mem_field
#print axioms rpd_formField_spans
end New.DescentPair

