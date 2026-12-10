import HybridConsumer
import New.Determinant.Twist.LongForms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
namespace New.Data

open Submodule Module Real Finset LevelPlaces.LevelForm
variable {P : Parameters} (D : Data P)

/-- The selected-index version of Theorem C, with the original auxiliary
provider discharged. The selected family is fixed for the admissible datum
before the input forms and their index witnesses are chosen. -/
theorem rpd_exists_selected_integral_forms_long_closed :
    ∃ S : Finset ℕ, (∀ l ∈ S, l.Prime) ∧
      ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ ∧
        (∀ κ : PrimePadicIso, (κ.prime : ℕ) ∉ S → θ κ = 1) ∧
        (∀ (ι : PrimePadicIso), (ι.prime : ℕ) ∉ S → ∀ v : D.targetForms,
          v ∈ (D.targetLattice.rpdSelected θ).integralVectors ι ↔
            D.Θ 1 v ∈ integralForms ι.place) ∧
        ∀ {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ},
          LinearIndependent ℂ y →
          (1 - 4 / D.b ^ 2) * D.targetDim ≤ n →
          (D.targetLattice.rpdSelected θ).IndexLe y δ →
          D.targetLattice.CovolumeLe y c →
          D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4)) ≤ c + 2 * δ := by
  obtain ⟨S,hS,θ,hθ,hout,h_integral,hC⟩ := D.rpd_exists_selected_integral_forms_long
  obtain ⟨e, γ, hγ_ne, _, hγ_norm, h_span⟩ := D.exists_span_isAuxiliaryForm_eq_top
  have h_scalar : HeightLe D.b fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹ := by
    have h_cost : 2 * (D.m * D.m * (D.t * D.x₁)) ≤ D.b := D.le_of_hasLogBound
    refine ((hθ.toHasSmallRatios.heightLe_inv_rpow_mul_prod_turnRatio e).pow 2).mono
      (mod_cast h_cost) fun ι ↦ le_of_eq ?_
    rw [hγ_norm, Pi.pow_apply, inv_pow]
  have h_span' : span ℂ {z : D.targetForms | D.RpdSelectedAuxiliary θ γ z} = ⊤ := by
    refine eq_top_mono (span_mono ?_) h_span
    intro z hz
    exact ⟨fun ι ξ hξ ↦ hz.smul_lift_mem_integralForms ι ξ hξ.1,
      fun σ ↦ (normSqAt_targetLattice z σ).trans_le (hz.normSqAt_lift_le σ)⟩
  refine ⟨S,hS,θ,hθ,hout,h_integral,?_⟩
  intro n y δ c hy hn hδ hc
  simpa only [mainAmount] using hC γ hγ_ne h_scalar h_span' hy hn hδ hc

/-- Drop-in replacement with the original C signature, using the stronger
input index only via monotonicity. This proof does not call integral_forms_long. -/
variable {D} in
theorem rpd_integral_forms_long_replacement {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ}
    (hy : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (hδ : D.targetLattice.IndexLe y δ) (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4)) ≤ c + 2 * δ := by
  obtain ⟨_,_,θ,_,_,_,hC⟩ := D.rpd_exists_selected_integral_forms_long_closed
  exact hC hy hn (TwistedLattice.rpd_selected_index_of_index θ hδ) hc

#print axioms rpd_exists_selected_integral_forms_long_closed
#print axioms rpd_integral_forms_long_replacement
end New.Data
