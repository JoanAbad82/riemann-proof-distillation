import FiniteClassModel

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Module LinearMap Submodule Finset IntermediateField
open scoped Polynomial
namespace RPD

/-- Embedded E enlarged by precisely the one original inverse root. -/
noncomputable def rpdCoefficientField {E : Type} [Field E] [NumberField E]
    (τ : E →+* ℂ) (ξ : ℂ) : IntermediateField ℚ ℂ :=
  (IntermediateField.adjoin τ.toRatAlgHom.fieldRange {ξ}).restrictScalars ℚ

theorem rpd_root_mem_coefficientField {E : Type} [Field E] [NumberField E]
    (τ : E →+* ℂ) (ξ : ℂ) : ξ ∈ rpdCoefficientField τ ξ := by
  change ξ ∈ IntermediateField.adjoin τ.toRatAlgHom.fieldRange {ξ}
  exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton ξ)

theorem rpd_all_embeddings_mem_coefficientField {E : Type} [Field E] [NumberField E]
    [Normal ℚ E] (τ σ : E →+* ℂ) (ξ : ℂ) (a : E) :
    σ a ∈ rpdCoefficientField τ ξ := by
  let f := τ.toRatAlgHom.equivFieldRange
  let : Normal ℚ τ.toRatAlgHom.fieldRange := Normal.of_algEquiv f
  have hh : (σ.toRatAlgHom.comp f.symm.toAlgHom).fieldRange = τ.toRatAlgHom.fieldRange :=
    AlgHom.fieldRange_of_normal _
  have hx : σ a ∈ τ.toRatAlgHom.fieldRange := by
    rw [← hh]
    exact ⟨f a, by simp [f]⟩
  exact IntermediateField.algebraMap_mem _ (⟨σ a,hx⟩ : τ.toRatAlgHom.fieldRange)

theorem rpd_coefficientField_finite {E : Type} [Field E] [NumberField E]
    (τ : E →+* ℂ) (ξ : ℂ) (hξ : IsAlgebraic ℚ ξ) :
    FiniteDimensional ℚ (rpdCoefficientField τ ξ) := by
  let F := τ.toRatAlgHom.fieldRange
  let f := τ.toRatAlgHom.equivFieldRange
  let : FiniteDimensional ℚ F := FiniteDimensional.of_injective f.symm.toLinearMap f.symm.injective
  let L := IntermediateField.adjoin F {ξ}
  let : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional
    (IsIntegral.tower_top (A := F) hξ.isIntegral)
  exact FiniteDimensional.trans ℚ F L

#print axioms rpd_root_mem_coefficientField
#print axioms rpd_all_embeddings_mem_coefficientField
#print axioms rpd_coefficientField_finite
end RPD

