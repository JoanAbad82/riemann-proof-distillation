import GoodLiftConcrete
import TrivialStatements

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

/-- The original gauge-integral forms, not a replacement lattice. -/
noncomputable abbrev rpdIntegralForms :=
  (integralForms (PadicPlace.ofIso ι) :
    Submodule (embValRing (ι := PadicPlace.ofIso ι)) O.FormV)

def RpdPreservesIntegral (A : Module.End ℂ O.FormV) : Prop :=
  ∀ y ∈ O.rpdIntegralForms ι, A y ∈ O.rpdIntegralForms ι

def RpdIntegralCoefficients (Q : ℂ[X]) : Prop :=
  ∀ i : ℕ, Q.coeff i ∈ embValRing (ι := PadicPlace.ofIso ι)

omit [WeilData E] in
theorem rpd_aeval_preserves_integral (A : Module.End ℂ O.FormV)
    (hA : O.RpdPreservesIntegral ι A) (Q : ℂ[X])
    (hQ : RpdIntegralCoefficients ι Q) :
    O.RpdPreservesIntegral ι (aeval A Q) := by
  intro y hy
  have hp (i : ℕ) : (A ^ i) y ∈ O.rpdIntegralForms ι := by
    induction i with
    | zero => simpa using hy
    | succ i hi =>
      rw [pow_succ', Module.End.mul_apply]
      exact hA _ hi
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i hi
  exact (O.rpdIntegralForms ι).smul_mem ⟨Q.coeff i, hQ i⟩ (hp i)

omit [WeilData E] in
theorem rpd_kernel_preserves_integral (A P : Module.End ℂ O.FormV)
    (Q : ℂ[X]) (hA : O.RpdPreservesIntegral ι A)
    (hP : O.RpdPreservesIntegral ι P)
    (hQ : RpdIntegralCoefficients ι (C (Q.eval 0)⁻¹ * Q))
    (y : O.FormV) (hy : y ∈ O.rpdIntegralForms ι) :
    RPD.kernelPoly A Q (P y) ∈ O.rpdIntegralForms ι := by
  have h := O.rpd_aeval_preserves_integral ι A hA _ hQ (P y) (hP y hy)
  simpa only [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, RPD.kernelPoly] using h

omit [WeilData E] in
/-- The multiplier clears the original stabilizer weights and is a unit at
the coefficient prime. All coefficient places of the first input are retained. -/
theorem rpd_integral_pairing (G : ℕ)
    (hG : ∀ g : Gf E n,
      Nat.card (classAut stdRatPoints O.levelGroup g) ∣ G)
    (hunit : ‖ι (G : ℂ)‖ = 1)
    (x y : O.FormV) (hx : ∀ j : PadicPlace ℓ, x ∈ integralForms j)
    (hy : y ∈ O.rpdIntegralForms ι) :
    ‖ι (inner ℂ x y)‖ ≤ 1 := by
  have h := x.norm_nsmul_inner_le_one y (PadicPlace.ofIso ι) hG (hx _) hy
  have h' : ‖ι (G • inner ℂ x y)‖ ≤ 1 := by
    rw [← PadicComplex.norm_extends ℓ (ι (G • inner ℂ x y))]
    exact h
  simpa only [nsmul_eq_mul, map_mul, norm_mul, hunit, one_mul] using h'

/-- Conditional zero denominator loss, with the original mixed-pairing
requirement and identity determinant, including zero-dimensional Z. -/
theorem rpd_denominator_zero_of_projection_integral
    (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV)
    (G : ℕ) (hG : ∀ g : Gf E n, Nat.card (classAut stdRatPoints O.levelGroup g) ∣ G)
    (hunit : ‖ι (G : ℂ)‖ = 1)
    (hproj : ∀ y ∈ O.rpdIntegralForms ι,
      O.IsOrthogonalToFalseLifts e₀ Zᗮ y →
      Z.starProjection y ∈ O.rpdIntegralForms ι) :
    Selmer.DenominatorLe ι O e₀ Z 0 := by
  refine ⟨LinearMap.id, ?_, ?_⟩
  · simp
  · intro y hy ht
    have hz := hproj y hy ht
    simp only [LinearMap.id_apply, Submodule.coe_orthogonalProjectionOnto_apply]
    exact ⟨hz, fun y' hy' ↦ O.rpd_integral_pairing ι G hG hunit y' _ hy' hz⟩

theorem rpd_denominator_zero_of_integral_kernel
    (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV)
    (he : IsCentralProj e₀) {w : FinPlace E} (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure)
    (hZ : Z ≤ (O.groupAlgAction e₀).range ⊓
      (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).ker)
    (d : ℕ) (Q : ℂ[X])
    (hf : (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).charpoly =
      Polynomial.X ^ d * Q) (hq : Q.eval 0 ≠ 0)
    (hA : O.RpdPreservesIntegral ι (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)))
    (hP : O.RpdPreservesIntegral ι (O.groupAlgAction e₀))
    (hQ : RpdIntegralCoefficients ι (C (Q.eval 0)⁻¹ * Q))
    (G : ℕ) (hG : ∀ g : Gf E n, Nat.card (classAut stdRatPoints O.levelGroup g) ∣ G)
    (hunit : ‖ι (G : ℂ)‖ = 1) :
    Selmer.DenominatorLe ι O e₀ Z 0 := by
  apply O.rpd_denominator_zero_of_projection_integral ι e₀ Z G hG hunit
  intro y hy ht
  rw [O.rpd_actual_projection hw hS he Z hZ y ht d Q hf hq]
  exact O.rpd_kernel_preserves_integral ι _ _ Q hA hP hQ y hy

#print axioms rpd_aeval_preserves_integral
#print axioms rpd_kernel_preserves_integral
#print axioms rpd_integral_pairing
#print axioms rpd_denominator_zero_of_projection_integral
#print axioms rpd_denominator_zero_of_integral_kernel

end New.DescentPair

