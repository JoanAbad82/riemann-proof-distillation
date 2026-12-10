import CommonExceptional
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Module
open scoped Polynomial

namespace New.LValueData
variable {E n : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] (Y : LValueData E n)
  {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ)

open scoped Classical in
theorem rpd_trivial_denominator_zero_exact (h : Y.RpdTrivialDenominatorZero ι) :
    Selmer.DenominatorLe ι Y.descentPair
      (tupleIdem Unit fun i : Y.descentPair.ChosenIndex ↦
        (Polynomial.X : (ResField (Y.descentPair.chosenPlace i))[X]) - 1)
      (ℂ ∙ Y.trivialLift) 0 :=
  h
#print axioms rpd_trivial_denominator_zero_exact
end New.LValueData

namespace New.Data
variable {P : Parameters} (D : Data P)

theorem rpd_main_classCount_eq (a : D.RpdMainIndex) :
    Nat.card (StdClasses (a.val.2.lValueData a.property.hasLiftRank (1 : D.Twist)).chosenLevel) =
      D.rpdClassCount := rfl

theorem rpd_main_classCount_val_zero (a : D.RpdMainIndex) {ℓ : ℕ}
    (h : padicValNat ℓ D.rpdClassCount = 0) :
    padicValNat ℓ (Nat.card (StdClasses
      (a.val.2.lValueData a.property.hasLiftRank (1 : D.Twist)).chosenLevel)) = 0 := by
  rw [D.rpd_main_classCount_eq a]
  exact h

theorem rpd_exists_finite_exceptional_set_explicit :
    ∃ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ), ℓ ∉ S →
        ¬ ℓ ∣ D.chosenGroupOrder ∧
        ∀ j : D.LiftIndex,
          D.RpdGoodDenominatorZero j ι ∧
          ∀ (p : D.CriticalPair) (hp : p.IsMainPair j),
            D.RpdMainDenominatorZero ⟨(j,p),hp⟩ ι ∧
            padicValNat ℓ (Nat.card (StdClasses
              (p.lValueData hp.hasLiftRank (1 : D.Twist)).chosenLevel)) = 0 := by
  obtain ⟨S,hS,h⟩ := D.rpd_exists_finite_exceptional_set
  refine ⟨S,hS,?_⟩
  intro ℓ _ ι hℓ
  obtain ⟨hg,hm,hG,hC⟩ := h ℓ ι hℓ
  refine ⟨hG,fun j ↦ ⟨hg j,?_⟩⟩
  intro p hp
  let a : D.RpdMainIndex := ⟨(j,p),hp⟩
  exact ⟨hm a,D.rpd_main_classCount_val_zero a hC⟩

#print axioms rpd_main_classCount_eq
#print axioms rpd_main_classCount_val_zero
#print axioms rpd_exists_finite_exceptional_set_explicit
end New.Data

