import IntegralHecke
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Module LinearMap Submodule
open scoped Polynomial InnerProductSpace
namespace New.DescentPair
open LevelPlaces.LevelForm
variable {E r n : Type} [Field E] [CMType E] [WeilData E]
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  (O : DescentPair E r n) {ℓ : ℕ} [Fact ℓ.Prime]
  (ι : ℂ ≃+* PadicAlgCl ℓ)

omit [WeilData E] in
/-- A rational prime avoiding q avoids both local supports. -/
theorem rpd_heckePoly_integral_outside_q {w : FinPlace E} (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure) (hl : ¬ ℓ ∣ w.q)
    (X : ℂ) (hX : X ∈ embValRing (ι := PadicPlace.ofIso ι)) :
    O.RpdPreservesIntegral ι (O.heckePolyOnForms hw hS X) := by
  apply O.rpd_heckePoly_integral ι hw hS _ X hX
  intro hp
  exact hl ((w.natCast_mem_iff_dvd hp).mp w.asIdeal.absNorm_mem)

omit [DecidableEq n] in
/-- The original inverse root is integral away from q if the Frobenius
factor has norm at least one; this is a sufficient local condition, not
an assertion of its algebraicity or of the condition at every prime. -/
theorem rpd_liftHeckeRoot_integral_of_frob_norm {w : FinPlace E}
    (hl : ¬ ℓ ∣ w.q) (hf : 1 ≤ ‖ι (O.charW.frobValue r w)‖) :
    O.liftHeckeRoot w ∈ embValRing (ι := PadicPlace.ofIso ι) := by
  have hq : ‖(w.q : PadicAlgCl ℓ)‖ = 1 :=
    ((Nat.Prime.coprime_iff_not_dvd (Fact.out : ℓ.Prime)).2 hl).norm_natCast_eq_one _
  change ‖(PadicPlace.ofIso ι).ιₚ (O.liftHeckeRoot w)‖ ≤ 1
  change ‖(algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]) (ι (O.liftHeckeRoot w))‖ ≤ 1
  calc
    _ = ‖ι (O.liftHeckeRoot w)‖ := PadicComplex.norm_extends ℓ _
    _ ≤ 1 := by
      rw [liftHeckeRoot, map_inv₀, norm_inv, map_mul, norm_mul, map_pow, map_natCast, norm_pow, hq,
        one_pow, mul_one]
      exact inv_le_one_of_one_le₀ hf

theorem rpd_actual_hecke_integral_outside_q {w : FinPlace E} (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure) (hl : ¬ ℓ ∣ w.q)
    (hroot : O.liftHeckeRoot w ∈ embValRing (ι := PadicPlace.ofIso ι)) :
    O.RpdPreservesIntegral ι (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)) :=
  O.rpd_heckePoly_integral_outside_q ι hw hS hl _ hroot

/-- Only the local place, root and normalized characteristic-polynomial
coefficients remain in this contract. The witness precedes tested inputs. -/
def RpdLocalHeckeData : Prop :=
  ∃ (w : FinPlace E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure),
    ¬ ℓ ∣ w.q ∧
    O.liftHeckeRoot w ∈ embValRing (ι := PadicPlace.ofIso ι) ∧
    ∃ (d : ℕ) (Q : ℂ[X]),
      (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).charpoly =
        Polynomial.X ^ d * Q ∧ Q.eval 0 ≠ 0 ∧
      RpdIntegralCoefficients ι (C (Q.eval 0)⁻¹ * Q)

theorem rpd_kernelArithmetic_of_localHecke
    (e₀ : MonoidAlgebra ℂ (O.ChosenGL r))
    (hP : O.RpdPreservesIntegral ι (O.groupAlgAction e₀))
    (G : ℕ) (hG : ∀ g : Gf E n, Nat.card (classAut stdRatPoints O.levelGroup g) ∣ G)
    (hu : ‖ι (G : ℂ)‖ = 1)
    (ha : O.RpdLocalHeckeData ι) :
    O.RpdKernelArithmetic ι e₀ := by
  obtain ⟨w, hw, hS, hl, hroot, d, Q, hf, hq, hcoeff⟩ := ha
  exact ⟨w, hw, hS, d, Q, hf, hq, O.rpd_actual_hecke_integral_outside_q ι hw hS hl hroot,
    hP, hcoeff, G, hG, hu⟩

#print axioms rpd_heckePoly_integral_outside_q
#print axioms rpd_liftHeckeRoot_integral_of_frob_norm
#print axioms rpd_actual_hecke_integral_outside_q
#print axioms rpd_kernelArithmetic_of_localHecke
end New.DescentPair

namespace New.DescentPair
variable {P : Parameters} (D : Data P)
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  (O : DescentPair D.E r n) {ℓ : ℕ} [Fact ℓ.Prime]
  (ι : ℂ ≃+* PadicAlgCl ℓ)

theorem rpd_kernelArithmetic_chosenGroupOrder
    (e₀ : MonoidAlgebra ℂ (O.ChosenGL r))
    (hP : O.RpdPreservesIntegral ι (O.groupAlgAction e₀))
    (hn : Fintype.card n ≤ 2 * D.n D.m) (hl : ¬ ℓ ∣ D.chosenGroupOrder)
    (ha : O.RpdLocalHeckeData ι) :
    O.RpdKernelArithmetic ι e₀ :=
  O.rpd_kernelArithmetic_of_localHecke ι e₀ hP D.chosenGroupOrder
    (D.card_classAut_dvd_chosenGroupOrder hn levelOf_le_stdLevel)
    (D.rpd_chosenGroupOrder_unit_of_not_dvd ι hl) ha
#print axioms rpd_kernelArithmetic_chosenGroupOrder
end New.DescentPair

namespace New.Data
variable {P : Parameters} {D : Data P} {ℓ : ℕ} [Fact ℓ.Prime]
  (ι : ℂ ≃+* PadicAlgCl ℓ)

theorem rpd_goodLift_stabilizer_rank (D : Data P) :
    Fintype.card (D.RowIndex ⊕ Fin D.t) ≤ 2 * D.n D.m := by
  rw [D.card_rowIndex_sum_fin]
  linarith [D.six_mul_r_le_n, D.t_eq_five_mul_r]

theorem rpd_goodLift_arithmetic_of_localHecke (j : D.LiftIndex)
    (hl : ¬ ℓ ∣ D.chosenGroupOrder)
    (ha : (D.descentPair (1 : D.Twist) j).RpdLocalHeckeData ι) :
    (D.descentPair (1 : D.Twist) j).RpdKernelArithmetic ι D.e₀ :=
  @DescentPair.rpd_kernelArithmetic_chosenGroupOrder P D D.RowIndex (D.RowIndex ⊕ Fin D.t)
    _ _ _ _ (D.descentPair (1 : D.Twist) j) ℓ _ ι D.e₀
    (D.rpd_goodLift_projector_integral_outside_groupOrder ι j hl)
    (rpd_goodLift_stabilizer_rank D) hl ha

theorem rpd_goodLift_denominator_zero_of_localHecke (j : D.LiftIndex)
    (hl : ¬ ℓ ∣ D.chosenGroupOrder)
    (ha : (D.descentPair (1 : D.Twist) j).RpdLocalHeckeData ι) :
    Selmer.DenominatorLe ι (D.descentPair (1 : D.Twist) j) D.e₀
      (D.goodLift (1 : D.Twist) j).range 0 :=
  rpd_goodLift_denominator_zero_untwisted (D := D) ι j
    (rpd_goodLift_arithmetic_of_localHecke (D := D) ι j hl ha)
#print axioms rpd_goodLift_stabilizer_rank
#print axioms rpd_goodLift_arithmetic_of_localHecke
#print axioms rpd_goodLift_denominator_zero_of_localHecke
end New.Data

namespace New.LValueData
variable {P : Parameters} (D : Data P)
  {n : Type} [Fintype n] [DecidableEq n] (Y : LValueData D.E n)
  {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ)

def RpdTrivialLocalHeckeData : Prop :=
  Y.descentPair.RpdLocalHeckeData ι

theorem rpd_trivial_arithmetic_of_localHecke
    (hn : Fintype.card n ≤ 2 * D.n D.m)
    (hl : ¬ ℓ ∣ D.chosenGroupOrder)
    (hP : Y.RpdTrivialProjectorIntegral ι)
    (ha : Y.RpdTrivialLocalHeckeData D ι) :
    Y.RpdTrivialArithmetic ι :=
  DescentPair.rpd_kernelArithmetic_chosenGroupOrder D Y.descentPair ι
    Y.rpdLabelIdem hP hn hl ha
#print axioms rpd_trivial_arithmetic_of_localHecke
end New.LValueData

namespace New.Selmer
variable {P : Parameters} {D : Data P} {p : D.CriticalPair} {j : ℕ}
  {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ)

theorem rpd_mainPair_stabilizer_rank (hp : p.IsMainPair j) :
    Fintype.card (Data.RankOneIndex p.z) ≤ 2 * D.n D.m := by
  have hcard : Fintype.card (Data.RankOneIndex p.z) = 2 * p.z := hp.hasLiftRank.1
  have hz : p.z ≤ D.r := hp.z_mem.2
  rw [hcard]
  linarith [D.six_mul_r_le_n]

theorem rpd_trivialLift_denominator_zero_of_localHecke (hp : p.IsMainPair j)
    (hl : ¬ ℓ ∣ D.chosenGroupOrder)
    (ha : (p.lValueData hp.hasLiftRank (1 : D.Twist)).RpdTrivialLocalHeckeData D ι) :
    (p.lValueData hp.hasLiftRank (1 : D.Twist)).RpdTrivialDenominatorZero ι :=
  rpd_trivialLift_denominator_zero_untwisted ι hp
    (LValueData.rpd_trivial_arithmetic_of_localHecke D _ ι
      (rpd_mainPair_stabilizer_rank hp) hl
      (rpd_trivialLift_projector_integral_outside_groupOrder ι hp hl) ha)

#print axioms rpd_mainPair_stabilizer_rank
#print axioms rpd_trivialLift_denominator_zero_of_localHecke
end New.Selmer

