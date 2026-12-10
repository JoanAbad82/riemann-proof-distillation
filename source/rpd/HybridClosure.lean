import HybridFamily
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Finset Real
namespace New.Data
variable {P : Parameters} (D : Data P)

/-- The finite exceptional set is selected independently of the providers,
the allowances, and every coefficient identification. Only this set needs
providers for the regular-family construction. -/
theorem rpd_exists_exceptional_hybrid :
    ∃ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) ∧ D.RpdZeroOutside S ∧
      ∀ e γ : ℕ → ℝ, D.RpdExceptionalProviders S e γ →
        (∀ T : Finset ℕ, T ⊆ S → (∀ ℓ ∈ T, ℓ.Prime) → ∑ ℓ ∈ T, e ℓ ≤ D.x₁) →
        (∀ T : Finset ℕ, T ⊆ S → (∀ ℓ ∈ T, ℓ.Prime) →
          ∑ ℓ ∈ T, γ ℓ ≤ D.denominatorBudget) →
        ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ ∧
          (∀ κ : PrimePadicIso, (κ.prime : ℕ) ∉ S → θ κ = 1) ∧
          ∀ j : D.LiftIndex, D.IsDenominatorBound θ j (RpdTruncate S γ) := by
  obtain ⟨S,hS,hz⟩ := D.rpd_exists_finite_hasDenominatorsLe_zero
  exact ⟨S,hS,hz,fun e γ hp he hγ ↦ D.rpd_hybrid_of_exceptional_providers S e γ hz hp he hγ⟩

/-- Direct bridge for the pointwise provider and the two finite-prime
sum bounds in the original FitTwistsExist argument, parametrized by its
allowances. This theorem does not prove or assume an existing regular family. -/
theorem rpd_hybrid_of_pointwise_bounds (e γ : ℕ → ℝ)
    (hp : ∀ κ : PrimePadicIso,
      ∃ τ : D.MFoldTwist, Nat.Coprime κ.prime τ.normQ ∧
        (∀ (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
          ‖κ.iso (p.ratio (τ.powTwist j) s)⁻¹‖ ≤ exp (e κ.prime)) ∧
        ∀ j : D.LiftIndex, D.HasDenominatorsLe κ.iso (τ.powTwist j) j (γ κ.prime))
    (he : ∀ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) → ∑ ℓ ∈ T, e ℓ ≤ D.x₁)
    (hγ : ∀ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) →
      ∑ ℓ ∈ T, γ ℓ ≤ D.denominatorBudget) :
    ∃ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) ∧ D.RpdZeroOutside S ∧
      ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ ∧
        (∀ κ : PrimePadicIso, (κ.prime : ℕ) ∉ S → θ κ = 1) ∧
        ∀ j : D.LiftIndex, D.IsDenominatorBound θ j (RpdTruncate S γ) := by
  obtain ⟨S,hS,hz,hh⟩ := D.rpd_exists_exceptional_hybrid
  exact ⟨S,hS,hz,hh e γ (fun κ _ ↦ hp κ)
    (fun T _ hT ↦ he T hT) (fun T _ hT ↦ hγ T hT)⟩

#print axioms rpd_exists_exceptional_hybrid
#print axioms rpd_hybrid_of_pointwise_bounds
end New.Data

