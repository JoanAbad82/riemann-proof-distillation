import OriginalProviderBridge
import New.Reduction.IntegralTargetForms
import New.OneLift.LiftVolumeHeight

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
namespace New.TwistedLattice
open Finset Matrix Module Real Submodule InnerProductSpace ComplexOrder
variable {V T : Type} [AddCommGroup V] [Module ℂ V] [One T]

/-- Retain exactly those allowed twists which are selected at some coefficient
identification at this prime. All geometric and metric data are unchanged. -/
def rpdSelected (L : TwistedLattice V T) (θ : PrimePadicIso → T) : TwistedLattice V T :=
  { L with
    IsAllowed := fun l ξ ↦ L.IsAllowed l ξ ∧
      ∃ κ : PrimePadicIso, (κ.prime : ℕ) = l ∧ θ κ = ξ
    norm_inner_le_one := fun ι hξ ↦ L.norm_inner_le_one ι hξ.1 }

/-- The original index certificate implies the selected one, without changing
the witness or its cost. -/
theorem rpd_selected_index_of_index {L : TwistedLattice V T} (θ : PrimePadicIso → T)
    {n : ℕ} {y : Fin n → V} {δ : ℝ} (h : L.IndexLe y δ) :
    (L.rpdSelected θ).IndexLe y δ := by
  obtain ⟨e, he, hs, hu⟩ := h
  refine ⟨e, he, hs, fun ι ↦ ?_⟩
  obtain ⟨u, h_u⟩ := hu ι
  refine ⟨u, h_u.le_norm_det, fun i ↦ ?_⟩
  exact mem_integralVectors.2 fun ξ hξ ↦
    mem_integralVectors.1 (h_u.sum_smul_mem i) ξ hξ.1

/-- At every prime outside the exceptional set, integrality for the
selected lattice is precisely integrality of the untwisted image. -/
theorem rpd_selected_integral_iff_one {L : TwistedLattice V T} {θ : PrimePadicIso → T}
    {S : Finset ℕ} (ht : ∀ κ : PrimePadicIso, (κ.prime : ℕ) ∉ S → θ κ = 1)
    {ι : PrimePadicIso} (hι : (ι.prime : ℕ) ∉ S)
    (h_one : L.IsAllowed ι.prime 1) {v : V} :
    v ∈ (L.rpdSelected θ).integralVectors ι ↔ L.lift 1 v ∈ L.lattice 1 ι := by
  rw [mem_integralVectors]
  constructor
  · intro h
    exact h 1 ⟨h_one, ι, rfl, ht ι hι⟩
  · intro h ξ hξ
    obtain ⟨κ, hκ, hθ⟩ := hξ.2
    have hc : (κ.prime : ℕ) ∉ S := by rw [hκ]; exact hι
    change L.lift ξ v ∈ L.lattice ξ ι
    rw [← hθ, ht κ hc]
    exact h

end New.TwistedLattice

namespace New.Data
open Finset Real Module
variable {P : Parameters} (D : Data P)

/-- Actual single-lift height estimates and finite support, supplied by F04.
No new arithmetic hypothesis is imposed. -/
theorem rpd_exists_selected_lift_heights :
    ∃ S : Finset ℕ, (∀ l ∈ S, l.Prime) ∧
      ∃ θ : PrimePadicIso → D.MFoldTwist,
        D.IsRegularFamily θ ∧ (∀ κ : PrimePadicIso, (κ.prime : ℕ) ∉ S → θ κ = 1) ∧
        (∀ j : D.LiftIndex, HeightLe
          (D.targetDim * (D.k * (D.logB * D.denominatorBudget - D.directionAmount)))
          (fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j)) := by
  obtain ⟨S, hS, _, θ, hθ, hout, _⟩ := D.rpd_exists_hybrid_regularFamily
  exact ⟨S, hS, θ, hθ, hout, fun j ↦ heightLe_liftDeterminant_ratio hθ j⟩


section Chain
variable {D : Data P}

/- Exact inversion and height aggregation from the upstream LongForms proof.
These two lemmas are adaptations of the original, not new mathematical
claims; the explicit main term avoids an unrelated module import. -/
lemma rpd_exists_chainDeterminant_one_div_eq :
    ∃ e : ℤ, ∀ ϑ : D.MFoldTwist,
      D.chainDeterminant 1 / D.chainDeterminant ϑ =
        (((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
            ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ : ℝ) : ℂ)⁻¹ ^ D.targetDim *
          ∏ j ∈ Icc 1 D.m, D.liftDeterminant 1 j / D.liftDeterminant ϑ j := by
  obtain ⟨e, h_factor⟩ := D.exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq
  refine ⟨e, fun ϑ ↦ ?_⟩
  obtain ⟨-, -, h_ratio⟩ := h_factor ϑ
  rw [← inv_div, h_ratio, mul_inv, inv_pow, ← prod_inv_distrib]
  simp only [inv_div]

/-- **The inverse ratio.** Let the family of `m`-fold twists `ξ_ι = θ ι`, one for each
`ι : ℂ ≃ ℚ̄_l`, have small ratios, and suppose that for `1 ≤ j ≤ m` the family
`D.liftDeterminant 1 j / D.liftDeterminant ξ_ι j` of quotients of Gram determinants of the `j`-th
single lift has height at most `d (f a log⁴ b / m - k D.directionAmount)`. Then the family
`Z(1) / Z(ξ_ι)` has height at most `d (b + f a log⁴ b - (D.m * D.k * D.directionAmount))`, where
`(D.m * D.k * D.directionAmount) = m k D.directionAmount`. -/
lemma rpd_heightLe_chainDeterminant_one_div {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.HasSmallRatios θ)
    (h_single : ∀ j ∈ Icc 1 D.m,
      HeightLe (D.targetDim * (D.f * D.a * D.logB ^ 4 / D.m - D.k * D.directionAmount))
        fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j) :
    HeightLe (D.targetDim * (D.b + D.f * D.a * D.logB ^ 4 - (D.m * D.k * D.directionAmount)))
      fun ι : PrimePadicIso ↦ D.chainDeterminant (1 : D.MFoldTwist) / D.chainDeterminant (θ ι) := by
  -- Add the heights of the factors of `Z(1) / Z(ξ_ι)`.
  obtain ⟨e, h_factor⟩ := D.rpd_exists_chainDeterminant_one_div_eq
  let scalar (ϑ : D.MFoldTwist) : ℝ := (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
    ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ
  -- The power of `Nm Q` costs nothing, and each of the at most `m² t` inverse ratios of Hecke
  -- values costs `x₁`.
  have h_scalar : HeightLe D.b fun ι : PrimePadicIso ↦ (scalar (θ ι) : ℂ)⁻¹ := by
    have h_cost : D.m * D.m * (D.t * D.x₁) ≤ D.b := D.le_of_hasLogBound
    exact (hθ.heightLe_inv_rpow_mul_prod_quotientRatio e).mono h_cost fun _ ↦ le_rfl
  -- The `m` bounds for the single lifts add up, as `m k D.directionAmount = (D.m * D.k * D.directionAmount)`.
  have h_lifts : HeightLe (D.targetDim * (D.f * D.a * D.logB ^ 4 - (D.m * D.k * D.directionAmount)))
      (∏ j ∈ Icc 1 D.m, fun ι : PrimePadicIso ↦
        D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j) := by
    have hm : (D.m : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
    refine (HeightLe.prod h_single).mono (le_of_eq ?_) fun _ ↦ le_rfl
    rw [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
    field_simp
  refine ((h_scalar.pow D.targetDim).mul h_lifts).mono (le_of_eq (by ring)) fun ι ↦ le_of_eq ?_
  rw [h_factor, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]


end Chain

/-- F04 supplies one selected family for all single lifts and for the
actual target-lattice volume, trivial off a common finite set. -/
theorem rpd_exists_selected_volume_height :
    ∃ S : Finset ℕ, (∀ l ∈ S, l.Prime) ∧
      ∃ θ : PrimePadicIso → D.MFoldTwist,
        D.IsRegularFamily θ ∧ (∀ κ : PrimePadicIso, (κ.prime : ℕ) ∉ S → θ κ = 1) ∧
        HeightLe (D.targetDim * (D.b + D.f * D.a * D.logB ^ 4 -
          D.m * D.k * D.directionAmount))
          (fun ι : PrimePadicIso ↦ D.targetLattice.volume 1 / D.targetLattice.volume (θ ι)) := by
  obtain ⟨S, hS, θ, hθ, hout, h_single⟩ := D.rpd_exists_selected_lift_heights
  have hk : (D.k : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
  have h_budget : D.k * (D.logB * D.denominatorBudget) = D.f * D.a * D.logB ^ 4 / D.m := by
    rw [denominatorBudget, errorUnit]
    field_simp
  have h_single' : ∀ j ∈ Icc 1 D.m,
      HeightLe (D.targetDim * (D.f * D.a * D.logB ^ 4 / D.m - D.k * D.directionAmount))
        (fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j) := by
    intro j hj
    rw [← h_budget, ← mul_sub]
    exact h_single ⟨j, mem_Icc.1 hj⟩
  refine ⟨S,hS,θ,hθ,hout,?_⟩
  simp only [volume_targetLattice]
  exact rpd_heightLe_chainDeterminant_one_div hθ.toHasSmallRatios h_single'

#print axioms rpd_exists_selected_volume_height
#print axioms New.TwistedLattice.rpd_selected_index_of_index
#print axioms New.TwistedLattice.rpd_selected_integral_iff_one
#print axioms rpd_exists_selected_lift_heights
end New.Data
