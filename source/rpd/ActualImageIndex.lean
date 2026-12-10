import HybridClosed
import New.UpperBound.Size.ArchimedeanSize

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section

namespace New.TwistedLattice
open Finset Matrix Module Real Submodule InnerProductSpace ComplexOrder
section Index
variable {V T : Type} [AddCommGroup V] [Module ℂ V] [One T]
  (L : TwistedLattice V T)

/-- Only the image for the actual selected twist at each coefficient
identification and its conjugate is needed. The two matrices are independent. -/
def RpdImageIndexLe (θ : PrimePadicIso → T) {n : ℕ} (y : Fin n → V) (δ : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, (∀ l, 0 ≤ e l) ∧
    (∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, e l * log l ≤ δ) ∧
    ∀ ι : PrimePadicIso,
      (∃ u : Matrix (Fin n) (Fin n) ι.integers,
        ι.Carries u (L.lift (θ ι) ∘ y) (L.lattice (θ ι) ι) (e ι.prime)) ∧
      (∃ u : Matrix (Fin n) (Fin n) ι.conj.integers,
        ι.conj.Carries u (L.lift (θ ι) ∘ y) (L.lattice (θ ι) ι.conj) (e ι.prime))

/-- The selected common-index certificate implies the image certificate,
without increasing its cost. -/
theorem rpd_imageIndex_of_selected {θ : PrimePadicIso → T} {n : ℕ} {y : Fin n → V}
    {δ : ℝ} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    (h : (L.rpdSelected θ).IndexLe y δ) : L.RpdImageIndexLe θ y δ := by
  obtain ⟨e, he, hs, h_carries⟩ := h
  refine ⟨e, he, hs, fun ι ↦ ?_⟩
  obtain ⟨u, hu⟩ := h_carries ι
  obtain ⟨v, hv⟩ := h_carries ι.conj
  refine ⟨⟨u, hu.le_norm_det, fun i ↦ ?_⟩, ⟨v, hv.le_norm_det, fun i ↦ ?_⟩⟩
  · have h_mem := mem_integralVectors.1 (hu.sum_smul_mem i) (θ ι)
      ⟨hθ ι, ι, rfl, rfl⟩
    change L.lift (θ ι) (∑ k, u i k • y k) ∈ L.lattice (θ ι) ι at h_mem
    simpa [Function.comp_def, ← ValuationSubring.algebraMap_apply] using h_mem
  · have h_mem := mem_integralVectors.1 (hv.sum_smul_mem i) (θ ι)
      ⟨hθ ι, ι, rfl, rfl⟩
    change L.lift (θ ι) (∑ k, v i k • y k) ∈ L.lattice (θ ι) ι.conj at h_mem
    simpa [Function.comp_def, ← ValuationSubring.algebraMap_apply] using h_mem

/-- Direct local supplier: an index bound on the actual images of the
finite family suffices; no common preimage lattice is required. -/
theorem rpd_imageIndex_of_colength {θ : PrimePadicIso → T} {n : ℕ} {y : Fin n → V}
    {δ : ℝ} {e : ℕ → ℝ}
    (he : ∀ l, 0 ≤ e l)
    (hs : ∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, e l * log l ≤ δ)
    (h_local : ∀ ι : PrimePadicIso,
      ∃ (j j' : ℕ), j ≤ e ι.prime ∧ j' ≤ e ι.prime ∧
        ColengthDvd (span ι.integers (Set.range (L.lift (θ ι) ∘ y)))
          (L.lattice (θ ι) ι) ((ι.prime : ℕ) ^ j) ∧
        ColengthDvd (span ι.conj.integers (Set.range (L.lift (θ ι) ∘ y)))
          (L.lattice (θ ι) ι.conj) ((ι.prime : ℕ) ^ j')) :
    L.RpdImageIndexLe θ y δ := by
  refine ⟨e, he, hs, fun ι ↦ ?_⟩
  obtain ⟨j, j', hj, hj', h, h'⟩ := h_local ι
  obtain ⟨u, hu, hum⟩ := h n (L.lift (θ ι) ∘ y) fun i ↦ subset_span ⟨i, rfl⟩
  obtain ⟨v, hv, hvm⟩ := h' n (L.lift (θ ι) ∘ y) fun i ↦ subset_span ⟨i, rfl⟩
  refine ⟨⟨u, ?_, hum⟩, ⟨v, ?_, hvm⟩⟩
  · calc ((ι.prime : ℕ) : ℝ) ^ (-e ι.prime)
        ≤ ((ι.prime : ℕ) : ℝ) ^ (-(j : ℝ)) :=
          rpow_le_rpow_of_exponent_le (mod_cast ι.prime.prop.one_le) (neg_le_neg hj)
      _ = (((ι.prime : ℕ) : ℝ) ^ j)⁻¹ := by rw [rpow_neg (by positivity), rpow_natCast]
      _ ≤ ‖ι.iso (u.det : ℂ)‖ := ι.inv_pow_le_norm_of_dvd hu
  · calc ((ι.conj.prime : ℕ) : ℝ) ^ (-e ι.prime)
        ≤ ((ι.conj.prime : ℕ) : ℝ) ^ (-(j' : ℝ)) :=
          rpow_le_rpow_of_exponent_le (mod_cast ι.prime.prop.one_le) (neg_le_neg hj')
      _ = (((ι.conj.prime : ℕ) : ℝ) ^ j')⁻¹ := by rw [rpow_neg (by positivity), rpow_natCast]
      _ ≤ ‖ι.conj.iso (v.det : ℂ)‖ := ι.conj.inv_pow_le_norm_of_dvd hv

end Index

section Twist
variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] [One T]
  (L : TwistedLattice V T)

omit [Module.Finite ℂ V] in
lemma rpd_heightLe_image_pow_mul_det_gram {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V} {δ : ℝ}
    {θ : PrimePadicIso → T} (hδ : L.RpdImageIndexLe θ y δ)
    (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι)) {γ : PrimePadicIso → ℂ}
    (hz : ∀ (ι : PrimePadicIso) (i : Fin n'), γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι)
    (hz' : ∀ (ι : PrimePadicIso) (i : Fin n'), γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι.conj) :
    HeightLe (2 * δ) fun ι : PrimePadicIso ↦
      ((‖γ ι‖ : ℂ) ^ 2) ^ n' * (gram ℂ (L.lift (θ ι) ∘ Sum.elim y z)).det := by
  obtain ⟨e, -, he_sum, h_carries⟩ := hδ
  refine .of_le (e := fun l ↦ 2 * (e l * log l)) (fun U hU ↦ ?_) fun ι ↦ ?_
  · simpa [← mul_sum] using he_sum U hU
  · obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h_carries ι
    let L' := L.rpdSelected (fun _ ↦ θ ι)
    have h_allowed : L'.IsAllowed ι.prime (θ ι) := ⟨hθ ι, ι, rfl, rfl⟩
    have hu' : ι.Carries u y (L'.integralVectors ι) (e ι.prime) := by
      refine ⟨hu.le_norm_det, fun i ↦ mem_integralVectors.2 ?_⟩
      intro ξ hξ
      obtain ⟨κ, _, h_eq⟩ := hξ.2
      change L.lift ξ (∑ k, u i k • y k) ∈ L.lattice ξ ι
      rw [← h_eq]
      simpa [Function.comp_def, ← ValuationSubring.algebraMap_apply] using hu.sum_smul_mem i
    have hv' : ι.conj.Carries v y (L'.integralVectors ι.conj) (e ι.prime) := by
      refine ⟨hv.le_norm_det, fun i ↦ mem_integralVectors.2 ?_⟩
      intro ξ hξ
      obtain ⟨κ, _, h_eq⟩ := hξ.2
      change L.lift ξ (∑ k, v i k • y k) ∈ L.lattice ξ ι.conj
      rw [← h_eq]
      simpa [Function.comp_def, ← ValuationSubring.algebraMap_apply] using hv.sum_smul_mem i
    exact norm_pow_mul_det_gram_le h_allowed hu' hv' (hz ι) (hz' ι)

theorem rpd_covolume_add_image_index_nonneg {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_inj : ∀ ξ : T, Function.Injective (L.lift ξ))
    (h_indep : LinearIndependent ℂ (Sum.elim y z)) (h_card : finrank ℂ V = n + n')
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    {c δ b_volume b_short b_denom : ℝ} (hc : L.CovolumeLe y c) (hδ : L.RpdImageIndexLe θ y δ)
    {γ : T → ℂ} (hγ_ne : ∀ ξ : T, γ ξ ≠ 0)
    (hz_int : ∀ (i : Fin n') (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      γ ξ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz_short : ∀ (i : Fin n') (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp b_short)
    (hγ : HeightLe b_denom fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹)
    (hZ : HeightLe b_volume fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι)) :
    0 ≤ c + 2 * δ + n' * (b_short + b_denom) + b_volume := by
  -- Write `Gram(1)` as a product of three factors, add their heights, and compare with the
  -- conjugates of `Gram(1)` by the product formula.
  let Gram (ξ : T) : ℂ := (gram ℂ (L.lift ξ ∘ Sum.elim y z)).det
  have h_gram (ξ : T) : Gram ξ = L.volume ξ * (gram ℂ (Sum.elim y z)).det :=
    det_gram_comp (L.lift ξ) _ (by simpa using h_card)
  have h_factor (ι : PrimePadicIso) : Gram 1 = ((‖γ (θ ι)‖ : ℂ) ^ 2) ^ n' * Gram (θ ι) *
      ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹ ^ n' * (L.volume 1 / L.volume (θ ι)) := by
    have hγ_norm : (‖γ (θ ι)‖ : ℂ) ≠ 0 := by simpa using hγ_ne (θ ι)
    have hZ_ne : L.volume (θ ι) ≠ 0 := volume_ne_zero (h_inj (θ ι))
    simp [h_gram, field]
  have h_index : HeightLe (2 * δ) fun ι ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2) ^ n' * Gram (θ ι) :=
    L.rpd_heightLe_image_pow_mul_det_gram hδ hθ (fun ι i ↦ hz_int i ι (θ ι) (hθ ι))
      fun ι i ↦ hz_int i ι.conj (θ ι) (hθ ι)
  have h_height : HeightLe (2 * δ + n' * b_denom + b_volume) fun _ ↦ Gram 1 := by
    simpa only [← h_factor, Pi.mul_def, Pi.pow_def] using (h_index.mul (hγ.pow n')).mul hZ
  have h_ne : Gram 1 ≠ 0 :=
    det_gram_ne_zero_iff_linearIndependent.2 (h_indep.map_injOn _ (h_inj 1).injOn)
  have h_conj (σ : ℂ ≃+* ℂ) : ‖σ (Gram 1)‖ ≤ exp (c + n' * b_short) :=
    (hc.sumElim hz_short).norm_map_det_gram_le σ
  linarith [h_height.neg_le_of_norm_map_le h_ne h_conj]

end Twist
end New.TwistedLattice

namespace New.Data

open Submodule Module Real Finset LevelPlaces.LevelForm
variable {P : Parameters} (D : Data P)

/-- The actual target-lattice lower bound of Theorem C, with the index
condition restricted to individual selected images from F04. The original
auxiliary integrality condition is retained. The auxiliary spanning and scalar-height
provider remains an explicit premise. No uniform bound on the size of
the exceptional set is used or claimed. -/
theorem rpd_exists_image_integral_forms_long :
    ∃ S : Finset ℕ, (∀ l ∈ S, l.Prime) ∧
      ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ ∧
        (∀ κ : PrimePadicIso, (κ.prime : ℕ) ∉ S → θ κ = 1) ∧
        (∀ (ι : PrimePadicIso), (ι.prime : ℕ) ∉ S → ∀ v : D.targetForms,
          v ∈ (D.targetLattice.rpdSelected θ).integralVectors ι ↔
            D.Θ 1 v ∈ integralForms ι.place) ∧
        ∀ (γ : D.MFoldTwist → ℂ), (∀ ξ, γ ξ ≠ 0) →
          HeightLe D.b (fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹) →
          span ℂ {z : D.targetForms | D.IsAuxiliaryForm γ z} = ⊤ →
          ∀ {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ},
            LinearIndependent ℂ y →
            (1 - 4 / D.b ^ 2) * D.targetDim ≤ n →
            D.targetLattice.RpdImageIndexLe θ y δ →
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
    let L := D.targetLattice
    have h_allowed (ι : PrimePadicIso) : L.IsAllowed ι.prime (θ ι) :=
      hθ.coprime ι
    have hz_aux (i : Fin n') : D.IsAuxiliaryForm γ (z i) := hz i
    have hz_int (i : Fin n') (ι : PrimePadicIso) (ξ : D.MFoldTwist)
        (hξ : L.IsAllowed ι.prime ξ) : γ ξ • L.lift ξ (z i) ∈ L.lattice ξ ι :=
      (hz_aux i).smul_lift_mem_integralForms ι ξ hξ
    have hz_short (i : Fin n') (σ : ℂ ≃+* ℂ) :
        L.normSqAt (z i) σ ≤ exp (2 * D.x₁ ^ 2 * D.b ^ 2) := (normSqAt_targetLattice (z i) σ).trans_le ((hz_aux i).normSqAt_lift_le σ)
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
      TwistedLattice.rpd_covolume_add_image_index_nonneg (L := L) h_inj h_indep h_card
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


theorem rpd_exists_image_integral_forms_long_closed :
    ∃ S : Finset ℕ, (∀ l ∈ S, l.Prime) ∧
      ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ ∧
        (∀ κ : PrimePadicIso, (κ.prime : ℕ) ∉ S → θ κ = 1) ∧
        (∀ (ι : PrimePadicIso), (ι.prime : ℕ) ∉ S → ∀ v : D.targetForms,
          v ∈ (D.targetLattice.rpdSelected θ).integralVectors ι ↔
            D.Θ 1 v ∈ integralForms ι.place) ∧
        ∀ {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ},
          LinearIndependent ℂ y →
          (1 - 4 / D.b ^ 2) * D.targetDim ≤ n →
          D.targetLattice.RpdImageIndexLe θ y δ →
          D.targetLattice.CovolumeLe y c →
          D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4)) ≤ c + 2 * δ := by
  obtain ⟨S,hS,θ,hθ,hout,h_integral,hC⟩ := D.rpd_exists_image_integral_forms_long
  obtain ⟨e, γ, hγ_ne, _, hγ_norm, h_span⟩ := D.exists_span_isAuxiliaryForm_eq_top
  have h_scalar : HeightLe D.b fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹ := by
    have h_cost : 2 * (D.m * D.m * (D.t * D.x₁)) ≤ D.b := D.le_of_hasLogBound
    refine ((hθ.toHasSmallRatios.heightLe_inv_rpow_mul_prod_turnRatio e).pow 2).mono
      (mod_cast h_cost) fun ι ↦ le_of_eq ?_
    rw [hγ_norm, Pi.pow_apply, inv_pow]
  refine ⟨S,hS,θ,hθ,hout,h_integral,?_⟩
  intro n y δ c hy hn hδ hc
  simpa only [mainAmount] using hC γ hγ_ne h_scalar h_span hy hn hδ hc


#print axioms New.TwistedLattice.rpd_imageIndex_of_selected
#print axioms New.TwistedLattice.rpd_imageIndex_of_colength
#print axioms New.TwistedLattice.rpd_covolume_add_image_index_nonneg
#print axioms rpd_exists_image_integral_forms_long_closed
end New.Data
