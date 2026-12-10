import ZeroConsumer
import New.OneLift.HeckeValues.TwistedRatio

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Finset Real
namespace New.Data
variable {P : Parameters} (D : Data P)

theorem rpd_powTwist_one (j : D.LiftIndex) :
    (1 : D.MFoldTwist).powTwist j = (1 : D.Twist) := by
  cases h : (1 : D.MFoldTwist).powTwist j with
  | mk tc ht =>
    have he : tc = (1 : D.Twist).toTameChar := by
      have he' : ((1 : D.MFoldTwist).powTwist j).toTameChar = (1 : D.Twist).toTameChar := D.mFoldTwist_one_pow j
      rw [h] at he'
      exact he'
    subst tc
    rfl

theorem rpd_normQ_one : (1 : D.MFoldTwist).normQ = 1 := rfl

theorem rpd_ratio_one (p : D.CriticalPair) (s : ℤˣ) :
    p.ratio (1 : D.Twist) s = 1 := by
  have hn := p.ratio_ne_zero (1 : D.Twist) s
  have he : p.ratio (1 : D.Twist) s =
      (‖p.character⁻¹.L {w : FinPlace D.E | D.IsChosen w} p.z‖ : ℂ) /
      (‖p.character⁻¹.L {w : FinPlace D.E | D.IsChosen w} p.z‖ : ℂ) := by
    simp [CriticalPair.ratio, show (1 : D.Twist).toAutChar = 1 from rfl,
      show (1 : D.Twist).Q = ∅ from rfl]
  rw [he] at hn ⊢
  exact div_self (fun hz ↦ hn (by rw [hz, zero_div]))

/-- Provider needed only at exceptional coefficient primes. The two
bounds are the original logarithmic ratio and denominator contracts. -/
def RpdExceptionalProviders (S : Finset ℕ) (e γ : ℕ → ℝ) : Prop :=
  ∀ κ : PrimePadicIso, (κ.prime : ℕ) ∈ S →
    ∃ τ : D.MFoldTwist, Nat.Coprime κ.prime τ.normQ ∧
      (∀ (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
        ‖κ.iso (p.ratio (τ.powTwist j) s)⁻¹‖ ≤ exp (e κ.prime)) ∧
      ∀ j : D.LiftIndex, D.HasDenominatorsLe κ.iso (τ.powTwist j) j (γ κ.prime)

def RpdZeroOutside (S : Finset ℕ) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ), ℓ ∉ S →
    ∀ j : D.LiftIndex, D.HasDenominatorsLe ι (1 : D.Twist) j 0

def RpdTruncate (S : Finset ℕ) (f : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  if ℓ ∈ S then f ℓ else 0

theorem rpd_sum_truncate (S T : Finset ℕ) (f : ℕ → ℝ) :
    ∑ ℓ ∈ T, RpdTruncate S f ℓ = ∑ ℓ ∈ T.filter (· ∈ S), f ℓ := by
  rw [Finset.sum_filter]
  rfl

/-- Only subsets of S need the budget. Outside S the family is trivial
and both logarithmic allowances are exactly zero. -/
theorem rpd_hybrid_of_exceptional_providers (S : Finset ℕ) (e γ : ℕ → ℝ)
    (hz : D.RpdZeroOutside S)
    (hp : D.RpdExceptionalProviders S e γ)
    (he : ∀ T : Finset ℕ, T ⊆ S → (∀ ℓ ∈ T, ℓ.Prime) → ∑ ℓ ∈ T, e ℓ ≤ D.x₁)
    (hγ : ∀ T : Finset ℕ, T ⊆ S → (∀ ℓ ∈ T, ℓ.Prime) →
      ∑ ℓ ∈ T, γ ℓ ≤ D.denominatorBudget) :
    ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ ∧
      (∀ κ : PrimePadicIso, (κ.prime : ℕ) ∉ S → θ κ = 1) ∧
      ∀ j : D.LiftIndex, D.IsDenominatorBound θ j (RpdTruncate S γ) := by
  classical
  let θ (κ : PrimePadicIso) : D.MFoldTwist :=
    if h : (κ.prime : ℕ) ∈ S then Classical.choose (hp κ h) else 1
  have h_in (κ : PrimePadicIso) (h : (κ.prime : ℕ) ∈ S) :
      Nat.Coprime κ.prime (θ κ).normQ ∧
      (∀ (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
        ‖κ.iso (p.ratio ((θ κ).powTwist j) s)⁻¹‖ ≤ exp (e κ.prime)) ∧
      ∀ j : D.LiftIndex, D.HasDenominatorsLe κ.iso ((θ κ).powTwist j) j (γ κ.prime) := by
    dsimp [θ]
    rw [dite_eq_left h]
    exact Classical.choose_spec (hp κ h)
  have h_out (κ : PrimePadicIso) (h : (κ.prime : ℕ) ∉ S) : θ κ = 1 := by
    simp [θ,h]
  have hcop (κ : PrimePadicIso) : Nat.Coprime κ.prime (θ κ).normQ := by
    by_cases h : (κ.prime : ℕ) ∈ S
    · exact (h_in κ h).1
    · rw [h_out κ h, D.rpd_normQ_one]
      exact Nat.coprime_one_right _
  have hratio (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ) (hr : p.IsRamified) :
      HeightLe D.x₁ (fun κ : PrimePadicIso ↦ (p.ratio ((θ κ).powTwist j) s)⁻¹) := by
    apply HeightLe.of_le (e := RpdTruncate S e)
    · intro T hT
      rw [rpd_sum_truncate]
      exact he _ (fun ℓ hℓ ↦ (mem_filter.mp hℓ).2) (fun ℓ hℓ ↦ hT ℓ (mem_filter.mp hℓ).1)
    · intro κ
      by_cases h : (κ.prime : ℕ) ∈ S
      · simpa only [RpdTruncate, ite_eq_left h] using (h_in κ h).2.1 j p s hr
      · rw [h_out κ h, D.rpd_powTwist_one j, D.rpd_ratio_one p s, RpdTruncate, ite_eq_right h]
        simp
  have hden (j : D.LiftIndex) : D.IsDenominatorBound θ j (RpdTruncate S γ) := by
    refine ⟨?_,?_⟩
    · intro T hT
      rw [rpd_sum_truncate]
      exact hγ _ (fun ℓ hℓ ↦ (mem_filter.mp hℓ).2) (fun ℓ hℓ ↦ hT ℓ (mem_filter.mp hℓ).1)
    · intro κ
      by_cases h : (κ.prime : ℕ) ∈ S
      · simpa only [RpdTruncate, ite_eq_left h] using (h_in κ h).2.2 j
      · rw [h_out κ h, D.rpd_powTwist_one j, RpdTruncate, ite_eq_right h]
        exact hz κ.prime κ.iso h j
  exact ⟨θ, {coprime := hcop, height_le := hratio, exists_denominator_bound := fun j ↦
    ⟨RpdTruncate S γ,hden j⟩}, h_out, hden⟩

#print axioms rpd_powTwist_one
#print axioms rpd_normQ_one
#print axioms rpd_ratio_one
#print axioms rpd_sum_truncate
#print axioms rpd_hybrid_of_exceptional_providers
end New.Data

