import IntegralKernel

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Module LinearMap Submodule
open scoped Polynomial InnerProductSpace

namespace New.DescentPair
variable {E r n : Type} [Field E] [CMType E] [WeilData E]
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  (O : DescentPair E r n) {ℓ : ℕ} [Fact ℓ.Prime]
  (ι : ℂ ≃+* PadicAlgCl ℓ) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r))

/-- Explicit remaining local arithmetic obligations, chosen independently
of every tested vector. No claim that these hold cofinitely is made. -/
def RpdKernelArithmetic : Prop :=
  ∃ (w : FinPlace E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure)
    (d : ℕ) (Q : ℂ[X]),
    (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).charpoly =
      Polynomial.X ^ d * Q ∧ Q.eval 0 ≠ 0 ∧
    O.RpdPreservesIntegral ι (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)) ∧
    O.RpdPreservesIntegral ι (O.groupAlgAction e₀) ∧
    RpdIntegralCoefficients ι (C (Q.eval 0)⁻¹ * Q) ∧
    ∃ G : ℕ, (∀ g : Gf E n, Nat.card (classAut stdRatPoints O.levelGroup g) ∣ G) ∧
      ‖ι (G : ℂ)‖ = 1

theorem rpd_denominator_zero_of_statement (Z : Submodule ℂ O.FormV)
    (hproj : O.RpdGoodProjectionStatement e₀ Z)
    (ha : O.RpdKernelArithmetic ι e₀) :
    Selmer.DenominatorLe ι O e₀ Z 0 := by
  obtain ⟨w, hw, hS, d, Q, hf, hq, hA, hP, hQ, G, hG, hunit⟩ := ha
  apply O.rpd_denominator_zero_of_projection_integral ι e₀ Z G hG hunit
  intro y hy ht
  rw [hproj hw hS y ht d Q hf hq]
  exact O.rpd_kernel_preserves_integral ι _ _ Q hA hP hQ y hy
#print axioms rpd_denominator_zero_of_statement
end New.DescentPair

namespace New.LValueData
variable {E n : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] (Y : LValueData E n)
  {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ)

def RpdTrivialDenominatorZero : Prop :=
  Selmer.DenominatorLe ι Y.descentPair Y.rpdLabelIdem (ℂ ∙ Y.trivialLift) 0

def RpdTrivialArithmetic : Prop :=
  Y.descentPair.RpdKernelArithmetic ι Y.rpdLabelIdem

theorem rpd_trivial_denominator_zero (hp : Y.RpdProjectionStatement)
    (ha : Y.RpdTrivialArithmetic ι) : Y.RpdTrivialDenominatorZero ι :=
  Y.descentPair.rpd_denominator_zero_of_statement ι Y.rpdLabelIdem
    (ℂ ∙ Y.trivialLift) hp ha
#print axioms rpd_trivial_denominator_zero
end New.LValueData

namespace New.Selmer
variable {P : Parameters} {D : Data P} {p : D.CriticalPair} {j : ℕ}
  {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ)

theorem rpd_trivialLift_denominator_zero_untwisted (hp : p.IsMainPair j)
    (ha : (p.lValueData hp.hasLiftRank (1 : D.Twist)).RpdTrivialArithmetic ι) :
    (p.lValueData hp.hasLiftRank (1 : D.Twist)).RpdTrivialDenominatorZero ι :=
  (p.lValueData hp.hasLiftRank (1 : D.Twist)).rpd_trivial_denominator_zero ι
    (rpd_trivialLift_projection_untwisted hp) ha
#print axioms rpd_trivialLift_denominator_zero_untwisted
end New.Selmer

namespace New.Data
variable {P : Parameters} {D : Data P} {ℓ : ℕ} [Fact ℓ.Prime]
  (ι : ℂ ≃+* PadicAlgCl ℓ)

theorem rpd_goodLift_denominator_zero_untwisted (j : D.LiftIndex)
    (ha : (D.descentPair (1 : D.Twist) j).RpdKernelArithmetic ι D.e₀) :
    Selmer.DenominatorLe ι (D.descentPair (1 : D.Twist) j) D.e₀
      (D.goodLift (1 : D.Twist) j).range 0 :=
  (D.descentPair (1 : D.Twist) j).rpd_denominator_zero_of_statement ι D.e₀
    (D.goodLift (1 : D.Twist) j).range (rpd_goodLift_projection_untwisted j) ha
#print axioms rpd_goodLift_denominator_zero_untwisted
end New.Data

