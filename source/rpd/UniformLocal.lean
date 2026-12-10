import AlgebraicDenominators
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Finset Filter
open scoped Polynomial
namespace New.DescentPair
variable {E r n : Type} [Field E] [CMType E] [WeilData E]
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  (O : DescentPair E r n)

def RpdUniformLocalCertificate (B : ℕ) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ),
    ¬ ℓ ∣ B → O.RpdLocalHeckeData ι

/-- All exceptional denominators are chosen from the complex operator
before the coefficient prime or its identification is chosen. -/
theorem rpd_uniformLocal_of_factor (τ : E →+* ℂ) (w : FinPlace E)
    (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (hq : w.q ≠ 0)
    (hf : O.RpdModelFactor τ w) :
    ∃ B : ℕ, B ≠ 0 ∧ w.q ∣ B ∧ O.RpdUniformLocalCertificate B := by
  obtain ⟨d,Q,he,_,hQ,_,_,_,ha⟩ := hf hw hS
  let b := RPD.rpdPolynomialDenominator (C (Q.eval 0)⁻¹ * Q)
  refine ⟨w.q * b, mul_ne_zero hq (RPD.rpd_polynomialDenominator_ne_zero _ ha),
    dvd_mul_right _ _, ?_⟩
  intro ℓ _ ι hl
  have hwq : ¬ ℓ ∣ w.q := fun h ↦ hl (h.trans (dvd_mul_right _ _))
  have hb : ¬ ℓ ∣ b := fun h ↦ hl (h.trans (dvd_mul_left _ _))
  exact ⟨w, hw, hS, hwq, O.rpd_liftHeckeRoot_integral_outside_q ι hwq,
    d,Q,he,hQ,RPD.rpd_polynomial_integral_outside_denominator _ ι hb⟩

#print axioms rpd_uniformLocal_of_factor
end New.DescentPair

namespace New.Data
variable {P : Parameters} (D : Data P)

/-- One auxiliary place for the original common untwisted level. -/
theorem rpd_exists_common_auxiliary :
    ∃ w : FinPlace D.E, w.q.Prime ∧ star w ≠ w ∧
      w ∉ (D.levelPlaces (1 : D.Twist)).places.conjClosure := by
  classical
  have hfin : ((D.levelPlaces (1 : D.Twist)).places).Finite := Set.finite_range _
  have hev := hfin.conjClosure.eventually_cofinite_notMem
  obtain ⟨w,hq,hw⟩ := (frequently_prime_q.and_eventually hev).exists
  exact ⟨w,hq,isSplit_of_q_prime hq,hw⟩

theorem rpd_goodLift_uniformLocal (j : D.LiftIndex)
    (τ : D.E →+* ℂ) (w : FinPlace D.E) (hw : star w ≠ w) (hq : w.q ≠ 0)
    (hS : w ∉ (D.levelPlaces (1 : D.Twist)).places.conjClosure) :
    ∃ B : ℕ, B ≠ 0 ∧ w.q ∣ B ∧
      (D.descentPair (1 : D.Twist) j).RpdUniformLocalCertificate B :=
  (D.descentPair (1 : D.Twist) j).rpd_uniformLocal_of_factor τ w hw hS hq
    (D.rpd_goodLift_model_factor_untwisted j τ w)

#print axioms rpd_exists_common_auxiliary
#print axioms rpd_goodLift_uniformLocal
end New.Data

namespace New.LValueData
variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  (Y : LValueData E n)

def RpdTrivialUniformLocalCertificate (B : ℕ) : Prop :=
  Y.descentPair.RpdUniformLocalCertificate B

theorem rpd_trivial_uniformLocal_of_factor (τ : E →+* ℂ) (w : FinPlace E)
    (hw : star w ≠ w) (hS : w ∉ Y.descentPair.places.conjClosure)
    (hq : w.q ≠ 0) (hf : Y.RpdTrivialModelFactor τ w) :
    ∃ B : ℕ, B ≠ 0 ∧ w.q ∣ B ∧ Y.RpdTrivialUniformLocalCertificate B :=
  Y.descentPair.rpd_uniformLocal_of_factor τ w hw hS hq hf

#print axioms rpd_trivial_uniformLocal_of_factor
end New.LValueData
namespace New.Selmer
variable {P : Parameters} {D : Data P} {p : D.CriticalPair} {j : ℕ}

theorem rpd_trivialLift_uniformLocal (hp : p.IsMainPair j)
    (τ : D.E →+* ℂ) (w : FinPlace D.E) (hw : star w ≠ w) (hq : w.q ≠ 0)
    (hS : w ∉ (D.levelPlaces (1 : D.Twist)).places.conjClosure) :
    ∃ B : ℕ, B ≠ 0 ∧ w.q ∣ B ∧
      (p.lValueData hp.hasLiftRank (1 : D.Twist)).RpdTrivialUniformLocalCertificate B :=
  (p.lValueData hp.hasLiftRank (1 : D.Twist)).rpd_trivial_uniformLocal_of_factor
    τ w hw hS hq (rpd_trivialLift_model_factor_untwisted hp τ w)

#print axioms rpd_trivialLift_uniformLocal
end New.Selmer

