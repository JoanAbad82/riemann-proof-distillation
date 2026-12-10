import IntegralLifts

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Module LinearMap Submodule MonoidHom
open scoped Polynomial InnerProductSpace

namespace New.DescentPair
open LevelPlaces.LevelForm
variable {E r n : Type} [Field E] [CMType E]
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  (O : DescentPair E r n) {ℓ : ℕ} [Fact ℓ.Prime]
  (ι : ℂ ≃+* PadicAlgCl ℓ)

/-- The chosen group action is integral at every coefficient place, using the
actual integral lift and the tame character of finite order. -/
theorem rpd_formAction_preserves_integral (g : O.ChosenGL r) :
    O.RpdPreservesIntegral ι (O.formAction g) := by
  intro y hy
  let : PadicPlace ℓ := PadicPlace.ofIso ι
  let k := liftResidue (firstBlockHom O.toLevelPlaces O.incl g)
  let c : ℂ := ∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (g i).val.det
  have hk : (k : Gf E n) ∈ integralAbove n ℓ :=
    stdLevel_le_localLevel k.property
  have hc : ‖(PadicPlace.ofIso ι).ιₚ c‖ = 1 :=
    ((PadicPlace.ofIso ι).ιₚ.isOfFinOrder (O.isOfFinOrder_prod_tamePart_det g)).norm_eq_one
  intro x
  change weylGauge (ι := PadicPlace.ofIso ι) O.columnCount O.detExp x
    (c • y (x * k)) ≤ 1
  rw [weylGauge_smul, hc, one_mul, ← weylGauge_mul_of_mem_integralAbove x hk]
  exact hy (x * k)

/-- Character integrality clears the coefficient denominators of any central
projector, including a sum of the actual good labels. -/
theorem rpd_scaled_groupAlgAction_integral
    (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (he : IsCentralProj e₀)
    (G : ℕ) (hG : Nat.card (O.ChosenGL r) ∣ G)
    (y : O.FormV) (hy : y ∈ O.rpdIntegralForms ι) :
    G • O.groupAlgAction e₀ y ∈ O.rpdIntegralForms ι := by
  classical
  let : Fintype (O.ChosenGL r) := Fintype.ofFinite _
  obtain ⟨t, ht⟩ := hG
  have hcoef (g : O.ChosenGL r) :
      (G : ℂ) * e₀.coeff g ∈ embValRing (ι := PadicPlace.ofIso ι) := by
    have h : (Nat.card (O.ChosenGL r) : ℂ) * e₀.coeff g ∈
        embValRing (ι := PadicPlace.ofIso ι) :=
      norm_le_one_of_isIntegral (PadicPlace.ofIso ι).ιₚ
        (he.isChar_card_mul_coeff.isIntegral g)
    rw [ht, Nat.cast_mul, mul_comm (Nat.card (O.ChosenGL r) : ℂ), mul_assoc]
    exact mul_mem (natCast_mem _ t) h
  have hs : G • O.groupAlgAction e₀ y =
      ∑ g : O.ChosenGL r, ((G : ℂ) * e₀.coeff g) • O.formAction g y := by
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    simp [asAlgebraHom_eq_sum, Finset.smul_sum, smul_smul]
  rw [hs]
  exact Submodule.sum_mem _ fun g _ ↦
    (O.rpdIntegralForms ι).smul_mem ⟨_, hcoef g⟩
      (O.rpd_formAction_preserves_integral ι g y hy)

theorem rpd_groupAlgAction_integral_of_unit
    (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (he : IsCentralProj e₀)
    (G : ℕ) (hG : Nat.card (O.ChosenGL r) ∣ G) (hu : ‖ι (G : ℂ)‖ = 1) :
    O.RpdPreservesIntegral ι (O.groupAlgAction e₀) := by
  intro y hy
  have h := O.rpd_scaled_groupAlgAction_integral ι e₀ he G hG y hy
  have hne : (G : ℂ) ≠ 0 := by
    intro hz
    simp [hz] at hu
  have hc : (G : ℂ)⁻¹ ∈ embValRing (ι := PadicPlace.ofIso ι) := by
    change ‖(PadicPlace.ofIso ι).ιₚ (G : ℂ)⁻¹‖ ≤ 1
    rw [map_inv₀, norm_inv, PadicPlace.ιₚ_ofIso]
    have hn : ‖(algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]) (ι (G : ℂ))‖ = 1 := by
      exact (PadicComplex.norm_extends ℓ _).trans hu
    rw [hn, inv_one]
  have h' := (O.rpdIntegralForms ι).smul_mem ⟨_, hc⟩ h
  change (G : ℂ)⁻¹ • (G • O.groupAlgAction e₀ y) ∈ O.rpdIntegralForms ι at h'
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hne, one_smul] at h'
  exact h'

#print axioms rpd_formAction_preserves_integral
#print axioms rpd_scaled_groupAlgAction_integral
#print axioms rpd_groupAlgAction_integral_of_unit
end New.DescentPair

