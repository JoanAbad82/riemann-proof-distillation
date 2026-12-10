import ExplicitExceptional
import New.OneLift.HeckeValues.CentralAction
import New.Determinant.Twist.FitTwists

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Module Submodule
open scoped Polynomial InnerProductSpace

namespace New.Data
variable {P : Parameters} (D : Data P) {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : ℂ ≃+* PadicAlgCl ℓ)

/-- Zero-specialization of the original DenominatorLe.clearsProjection
consumer, with its exact determinant and test-form conditions. -/
theorem rpd_good_zero_clearsProjection (j : D.LiftIndex)
    (h : D.RpdGoodDenominatorZero j ι) :
    D.ClearsProjection ι (1 : D.Twist) j 0 := by
  obtain ⟨Λ,hdet,hint⟩ := h
  refine ⟨Λ, ?_, fun y hy ht ↦ (hint y hy ht).1⟩
  simpa only [D.card_rowIndex] using hdet

theorem rpd_rankOne_chosenLevel_free :
    ∀ g : Gf D.E Unit, classAut stdRatPoints D.chosenLevel g = ⊥ :=
  D.classAut_eq_bot_of_le_chosenLevel le_rfl
    (Fintype.card_unit.trans_le D.nat_le_of_hasLogBound)

#print axioms rpd_good_zero_clearsProjection
#print axioms rpd_rankOne_chosenLevel_free
end New.Data

namespace New.LValueData
variable {P : Parameters} {D : Data P} {n : Type} [Fintype n] [DecidableEq n]
  (Y : LValueData D.E n) {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ)

theorem rpd_test_pairing_zero
    (h : Y.RpdTrivialDenominatorZero ι)
    (hfree : ∀ g : Gf D.E Unit, classAut stdRatPoints Y.chosenLevel g = ⊥)
    (hclass : padicValNat ℓ (Nat.card (StdClasses Y.chosenLevel)) = 0)
    {Ξ Ξ' : Y.descentPair.FormV} (hΞ : Y.descentPair.IsTestForm ℓ Ξ)
    (hΞ' : Y.descentPair.IsTestForm ℓ Ξ') :
    ‖ι (inner ℂ ((ℂ ∙ Y.trivialLift).starProjection Ξ)
      ((ℂ ∙ Y.trivialLift).starProjection Ξ'))‖ ≤ Real.exp 0 := by
  have hb := (Y.rpd_trivial_denominator_zero_exact ι h).norm_inner_starProjection_le Y hfree hΞ hΞ'
  rw [hclass] at hb
  simpa using hb
#print axioms rpd_test_pairing_zero
end New.LValueData

namespace New.Data
variable {P : Parameters} (D : Data P) {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : ℂ ≃+* PadicAlgCl ℓ)

theorem rpd_hasDenominatorsLe_zero (j : D.LiftIndex)
    (hg : D.RpdGoodDenominatorZero j ι)
    (hm : ∀ p : D.CriticalPair, ∀ hp : p.IsMainPair j,
      D.RpdMainDenominatorZero ⟨(j,p),hp⟩ ι ∧
        padicValNat ℓ (Nat.card (StdClasses
          (p.lValueData hp.hasLiftRank (1 : D.Twist)).chosenLevel)) = 0) :
    D.HasDenominatorsLe ι (1 : D.Twist) j 0 := by
  refine ⟨D.rpd_good_zero_clearsProjection ι j hg, ?_⟩
  intro p hp Ξ Ξ' hΞ hΞ'
  obtain ⟨h,hc⟩ := hm p hp
  exact (p.lValueData hp.hasLiftRank (1 : D.Twist)).rpd_test_pairing_zero ι h
    D.rpd_rankOne_chosenLevel_free hc hΞ hΞ'

theorem rpd_exists_finite_hasDenominatorsLe_zero :
    ∃ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ), ℓ ∉ S →
        ∀ j : D.LiftIndex, D.HasDenominatorsLe ι (1 : D.Twist) j 0 := by
  obtain ⟨S,hS,h⟩ := D.rpd_exists_finite_exceptional_set_explicit
  refine ⟨S,hS,?_⟩
  intro ℓ _ ι hℓ j
  obtain ⟨hg,hm⟩ := (h ℓ ι hℓ).2 j
  exact D.rpd_hasDenominatorsLe_zero ι j hg hm

#print axioms rpd_hasDenominatorsLe_zero
#print axioms rpd_exists_finite_hasDenominatorsLe_zero
end New.Data

