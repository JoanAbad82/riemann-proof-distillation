import GroupLifts
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Module LinearMap Submodule
open scoped Polynomial InnerProductSpace

namespace New.Data
variable {P : Parameters} (D : Data P) {ℓ : ℕ} [Fact ℓ.Prime]
  (ι : ℂ ≃+* PadicAlgCl ℓ)

/-- A rational prime avoiding the original group order gives a unit at
every coefficient identification. No restriction on the chosen embedding. -/
theorem rpd_chosenGroupOrder_unit_of_not_dvd (h : ¬ ℓ ∣ D.chosenGroupOrder) :
    ‖ι (D.chosenGroupOrder : ℂ)‖ = 1 := by
  rw [map_natCast]
  exact ((Nat.Prime.coprime_iff_not_dvd (Fact.out : ℓ.Prime)).2 h).norm_natCast_eq_one _

theorem rpd_goodLift_projector_integral_outside_groupOrder (j : D.LiftIndex)
    (h : ¬ ℓ ∣ D.chosenGroupOrder) :
    (D.descentPair (1 : D.Twist) j).RpdPreservesIntegral ι
      ((D.descentPair (1 : D.Twist) j).groupAlgAction D.e₀) :=
  D.rpd_goodLift_projector_integral_untwisted ι j (D.rpd_chosenGroupOrder_unit_of_not_dvd ι h)

#print axioms rpd_chosenGroupOrder_unit_of_not_dvd
#print axioms rpd_goodLift_projector_integral_outside_groupOrder
end New.Data

namespace New.Selmer
variable {P : Parameters} {D : Data P} {p : D.CriticalPair} {j : ℕ}
  {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ)

theorem rpd_trivialLift_projector_integral_outside_groupOrder (hp : p.IsMainPair j)
    (h : ¬ ℓ ∣ D.chosenGroupOrder) :
    (p.lValueData hp.hasLiftRank (1 : D.Twist)).RpdTrivialProjectorIntegral ι :=
  rpd_trivialLift_projector_integral_untwisted ι hp
    (D.rpd_chosenGroupOrder_unit_of_not_dvd ι h)
#print axioms rpd_trivialLift_projector_integral_outside_groupOrder
end New.Selmer

