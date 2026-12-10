import IntegralGroup
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Module LinearMap Submodule
open scoped Polynomial InnerProductSpace

namespace New.DescentPair
variable {P : Parameters} (D : Data P)
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  (O : DescentPair D.E r n) {ℓ : ℕ} [Fact ℓ.Prime]
  (ι : ℂ ≃+* PadicAlgCl ℓ)

omit [DecidableEq n] in
/-- Only the level identification and rank bound used by the original
BaseLevelOfLabel argument; no IsLiftSetting hypothesis. -/
theorem rpd_chosenGroupOrder_dvd_of_level_rank (ϑ : D.Twist)
    (hlevel : O.toLevelPlaces = D.levelPlaces ϑ)
    (hr : Fintype.card r ≤ D.r * D.t) :
    Nat.card (O.ChosenGL r) ∣ D.chosenGroupOrder := by
  rw [hlevel]
  exact D.card_GL_dvd_chosenGroupOrder hr

theorem rpd_chosenGroupOrder_scaled_projector (ϑ : D.Twist)
    (hlevel : O.toLevelPlaces = D.levelPlaces ϑ)
    (hr : Fintype.card r ≤ D.r * D.t)
    (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (he : IsCentralProj e₀)
    (y : O.FormV) (hy : y ∈ O.rpdIntegralForms ι) :
    D.chosenGroupOrder • O.groupAlgAction e₀ y ∈ O.rpdIntegralForms ι :=
  O.rpd_scaled_groupAlgAction_integral ι e₀ he D.chosenGroupOrder
    (rpd_chosenGroupOrder_dvd_of_level_rank D O ϑ hlevel hr) y hy

#print axioms rpd_chosenGroupOrder_dvd_of_level_rank
#print axioms rpd_chosenGroupOrder_scaled_projector
end New.DescentPair

namespace New.Data
variable {P : Parameters} (D : Data P) {ℓ : ℕ} [Fact ℓ.Prime]
  (ι : ℂ ≃+* PadicAlgCl ℓ)

theorem rpd_goodLift_groupOrder_dvd (j : D.LiftIndex) :
    Nat.card ((D.descentPair (1 : D.Twist) j).ChosenGL D.RowIndex) ∣
      D.chosenGroupOrder := by
  apply DescentPair.rpd_chosenGroupOrder_dvd_of_level_rank D _ (1 : D.Twist) rfl
  rw [D.card_rowIndex]
  exact D.nat_le_of_hasLogBound

theorem rpd_goodLift_scaled_projector_untwisted (j : D.LiftIndex)
    (y : (D.descentPair (1 : D.Twist) j).FormV)
    (hy : y ∈ (D.descentPair (1 : D.Twist) j).rpdIntegralForms ι) :
    D.chosenGroupOrder • (D.descentPair (1 : D.Twist) j).groupAlgAction D.e₀ y ∈
      (D.descentPair (1 : D.Twist) j).rpdIntegralForms ι :=
  (D.descentPair (1 : D.Twist) j).rpd_scaled_groupAlgAction_integral ι D.e₀
    D.isCentralProj_e₀ D.chosenGroupOrder (D.rpd_goodLift_groupOrder_dvd j) y hy

theorem rpd_goodLift_projector_integral_untwisted (j : D.LiftIndex)
    (hu : ‖ι (D.chosenGroupOrder : ℂ)‖ = 1) :
    (D.descentPair (1 : D.Twist) j).RpdPreservesIntegral ι
      ((D.descentPair (1 : D.Twist) j).groupAlgAction D.e₀) :=
  (D.descentPair (1 : D.Twist) j).rpd_groupAlgAction_integral_of_unit ι D.e₀
    D.isCentralProj_e₀ D.chosenGroupOrder (D.rpd_goodLift_groupOrder_dvd j) hu

#print axioms rpd_goodLift_groupOrder_dvd
#print axioms rpd_goodLift_scaled_projector_untwisted
#print axioms rpd_goodLift_projector_integral_untwisted
end New.Data

namespace New.LValueData
variable {E n : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] (Y : LValueData E n)
  {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ)

def RpdTrivialGroupOrderDvd (G : ℕ) : Prop :=
  Nat.card (Y.descentPair.ChosenGL Unit) ∣ G

def RpdTrivialScaledProjector (G : ℕ) : Prop :=
  ∀ y ∈ Y.descentPair.rpdIntegralForms ι,
    G • Y.descentPair.groupAlgAction Y.rpdLabelIdem y ∈ Y.descentPair.rpdIntegralForms ι

def RpdTrivialProjectorIntegral : Prop :=
  Y.descentPair.RpdPreservesIntegral ι (Y.descentPair.groupAlgAction Y.rpdLabelIdem)

omit [WeilData E] in
theorem rpd_trivial_scaled_projector (G : ℕ)
    (hG : Y.RpdTrivialGroupOrderDvd G) : Y.RpdTrivialScaledProjector ι G :=
  fun y hy ↦ Y.descentPair.rpd_scaled_groupAlgAction_integral ι Y.rpdLabelIdem
    Y.rpd_label_central G hG y hy

omit [WeilData E] in
theorem rpd_trivial_projector_integral (G : ℕ)
    (hG : Y.RpdTrivialGroupOrderDvd G) (hu : ‖ι (G : ℂ)‖ = 1) :
    Y.RpdTrivialProjectorIntegral ι :=
  Y.descentPair.rpd_groupAlgAction_integral_of_unit ι Y.rpdLabelIdem
    Y.rpd_label_central G hG hu

#print axioms rpd_trivial_scaled_projector
#print axioms rpd_trivial_projector_integral
end New.LValueData

namespace New.Selmer
variable {P : Parameters} {D : Data P} {p : D.CriticalPair} {j : ℕ}
  {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ)

theorem rpd_trivialLift_groupOrder_dvd (hp : p.IsMainPair j) :
    (p.lValueData hp.hasLiftRank (1 : D.Twist)).RpdTrivialGroupOrderDvd D.chosenGroupOrder := by
  change Nat.card (∀ x : (i : Fin 2) × D.ChosenPlace i,
    GL Unit (ResField (D.chosenPlace x))) ∣ D.chosenGroupOrder
  apply D.card_GL_dvd_chosenGroupOrder
  simpa using (D.nat_le_of_hasLogBound : 1 ≤ D.r * D.t)

theorem rpd_trivialLift_scaled_projector_untwisted (hp : p.IsMainPair j) :
    (p.lValueData hp.hasLiftRank (1 : D.Twist)).RpdTrivialScaledProjector ι D.chosenGroupOrder :=
  (p.lValueData hp.hasLiftRank (1 : D.Twist)).rpd_trivial_scaled_projector ι
    D.chosenGroupOrder (rpd_trivialLift_groupOrder_dvd hp)

theorem rpd_trivialLift_projector_integral_untwisted (hp : p.IsMainPair j)
    (hu : ‖ι (D.chosenGroupOrder : ℂ)‖ = 1) :
    (p.lValueData hp.hasLiftRank (1 : D.Twist)).RpdTrivialProjectorIntegral ι :=
  (p.lValueData hp.hasLiftRank (1 : D.Twist)).rpd_trivial_projector_integral ι
    D.chosenGroupOrder (rpd_trivialLift_groupOrder_dvd hp) hu

#print axioms rpd_trivialLift_groupOrder_dvd
#print axioms rpd_trivialLift_scaled_projector_untwisted
#print axioms rpd_trivialLift_projector_integral_untwisted
end New.Selmer

