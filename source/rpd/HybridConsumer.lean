import HybridSelected

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
namespace New.Data

open Submodule Module Real Finset LevelPlaces.LevelForm
variable {P : Parameters} (D : Data P)

/-- The auxiliary forms needed by the selected consumer: integrality only
for selected twists at each coefficient prime, with the original size
bound at the trivial twist. -/
def RpdSelectedAuxiliary (θ : PrimePadicIso → D.MFoldTwist)
    (γ : D.MFoldTwist → ℂ) (z : D.targetForms) : Prop :=
  (∀ (ι : PrimePadicIso) (ξ : D.MFoldTwist),
    (D.targetLattice.rpdSelected θ).IsAllowed ι.prime ξ →
      γ ξ • D.Θ ξ z ∈ integralForms ι.place) ∧
  ∀ σ : ℂ ≃+* ℂ, D.targetLattice.normSqAt z σ ≤ exp (2 * D.x₁ ^ 2 * D.b ^ 2)

/-- The actual target-lattice lower bound of Theorem C, with the index
condition and the auxiliary integrality condition restricted to the same
family selected from F04. The auxiliary spanning and scalar-height
provider remains an explicit premise. No uniform bound on the size of
the exceptional set is used or claimed. -/
theorem rpd_exists_selected_integral_forms_long :
    ∃ S : Finset ℕ, (∀ l ∈ S, l.Prime) ∧
      ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ ∧
        (∀ κ : PrimePadicIso, (κ.prime : ℕ) ∉ S → θ κ = 1) ∧
        (∀ (ι : PrimePadicIso), (ι.prime : ℕ) ∉ S → ∀ v : D.targetForms,
          v ∈ (D.targetLattice.rpdSelected θ).integralVectors ι ↔
            D.Θ 1 v ∈ integralForms ι.place) ∧
        ∀ (γ : D.MFoldTwist → ℂ), (∀ ξ, γ ξ ≠ 0) →
          HeightLe D.b (fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹) →
          span ℂ {z : D.targetForms | D.RpdSelectedAuxiliary θ γ z} = ⊤ →
          ∀ {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ},
            LinearIndependent ℂ y →
            (1 - 4 / D.b ^ 2) * D.targetDim ≤ n →
            (D.targetLattice.rpdSelected θ).IndexLe y δ →
            D.targetLattice.CovolumeLe y c →
            D.targetDim * (D.m * D.k * D.directionAmount -
              3 * (D.f * D.a * D.logB ^ 4)) ≤ c + 2 * δ := by
  obtain ⟨S, hS, θ, hθ, hout, h_volume⟩ := D.rpd_exists_selected_volume_height
  refine ⟨S, hS, θ, hθ, hout, ?_, ?_⟩
  · intro ι hι v
    exact TwistedLattice.rpd_selected_integral_iff_one hout hι (by
      change Nat.Coprime ι.prime (1 : D.MFoldTwist).normQ
      rw [D.rpd_normQ_one]
      exact Nat.coprime_one_right _)
  · intro γ hγ_ne h_scalar h_span n y δ c hy hn hδ hc
    obtain ⟨n', z, hz, h_indep, h_card⟩ := exists_extend_basis_of_span_eq_top hy h_span
    let L := D.targetLattice.rpdSelected θ
    have h_allowed (ι : PrimePadicIso) : L.IsAllowed ι.prime (θ ι) :=
      ⟨hθ.coprime ι, ι, rfl, rfl⟩
    have hz_aux (i : Fin n') : D.RpdSelectedAuxiliary θ γ (z i) := hz i
    have hz_int (i : Fin n') (ι : PrimePadicIso) (ξ : D.MFoldTwist)
        (hξ : L.IsAllowed ι.prime ξ) : γ ξ • L.lift ξ (z i) ∈ L.lattice ξ ι :=
      (hz_aux i).1 ι ξ hξ
    have hz_short (i : Fin n') (σ : ℂ ≃+* ℂ) :
        L.normSqAt (z i) σ ≤ exp (2 * D.x₁ ^ 2 * D.b ^ 2) := (hz_aux i).2 σ
    have h_inj (ξ : D.MFoldTwist) : Function.Injective (L.lift ξ) :=
      injective_lift_targetLattice ξ
    have h_volume' : HeightLe
        (D.targetDim * (D.b + D.f * D.a * D.logB ^ 4 -
          D.m * D.k * D.directionAmount))
        (fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι)) := h_volume
    have hc' : L.CovolumeLe y c := hc
    have h_nonneg : 0 ≤ c + 2 * δ + n' * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) +
        D.targetDim * (D.b + D.f * D.a * D.logB ^ 4 -
          D.m * D.k * D.directionAmount) :=
      TwistedLattice.covolume_add_index_nonneg (L := L) h_inj h_indep h_card
        h_allowed hc' hδ hγ_ne hz_int hz_short h_scalar h_volume'
    -- Same completion and absorption bounds as the original LongForms.
    have hb : 0 < D.b := HasLogBound.pos D
    have h_dim : (D.targetDim : ℝ) = n + n' := mod_cast h_card
    have h_few : (n' : ℝ) ≤ 4 / D.b ^ 2 * D.targetDim := by linarith
    have h_cost : 4 * (2 * D.x₁ ^ 2 + D.b⁻¹) ≤ D.b := D.le_of_hasLogBound
    have h_completion : n' * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) ≤ D.targetDim * D.b := by
      calc n' * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b)
        ≤ 4 / D.b ^ 2 * D.targetDim * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) := by gcongr
        _ = D.targetDim * (4 * (2 * D.x₁ ^ 2 + D.b⁻¹)) := by field
        _ ≤ D.targetDim * D.b := by gcongr
    have h_b_le_error : D.targetDim * D.b ≤ D.targetDim * (D.f * D.a * D.logB ^ 4) :=
      mul_le_mul_of_nonneg_left D.le_of_hasLogBound D.targetDim.cast_nonneg
    linarith

#print axioms RpdSelectedAuxiliary
#print axioms rpd_exists_selected_integral_forms_long
end New.Data
