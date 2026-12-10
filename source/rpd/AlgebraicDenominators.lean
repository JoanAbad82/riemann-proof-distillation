import ActualFactor
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Finset
open scoped Polynomial
namespace RPD

theorem rpd_natDenominator_ne_zero {x : ℂ} (hx : IsAlgebraic ℚ x) :
    Algebra.natDenominator x ≠ 0 :=
  ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr hx).natDenominator_ne_zero

theorem rpd_integral_outside_denominator {x : ℂ} {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : ℂ ≃+* PadicAlgCl ℓ) (hl : ¬ ℓ ∣ Algebra.natDenominator x) :
    x ∈ New.embValRing (ι := New.PadicPlace.ofIso ι) := by
  have h := New.norm_le_one_of_isIntegral ι.toRingHom (Algebra.isIntegral_natDenominator_smul x)
  have hn : ‖(Algebra.natDenominator x : PadicAlgCl ℓ)‖ = 1 :=
    ((Nat.Prime.coprime_iff_not_dvd (Fact.out : ℓ.Prime)).2 hl).norm_natCast_eq_one _
  rw [nsmul_eq_mul, map_mul, map_natCast, norm_mul, hn, one_mul] at h
  change ‖(algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]) (ι x)‖ ≤ 1
  calc
    _ = ‖ι x‖ := PadicComplex.norm_extends ℓ _
    _ ≤ 1 := h

noncomputable def rpdPolynomialDenominator (p : ℂ[X]) : ℕ :=
  ∏ i ∈ p.support, Algebra.natDenominator (p.coeff i)

theorem rpd_polynomialDenominator_ne_zero (p : ℂ[X])
    (hp : ∀ i, IsAlgebraic ℚ (p.coeff i)) :
    rpdPolynomialDenominator p ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ rpd_natDenominator_ne_zero (hp i)

theorem rpd_polynomial_integral_outside_denominator (p : ℂ[X])
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ)
    (hl : ¬ ℓ ∣ rpdPolynomialDenominator p) :
    New.DescentPair.RpdIntegralCoefficients ι p := by
  intro i
  classical
  by_cases hi : i ∈ p.support
  · apply rpd_integral_outside_denominator ι
    intro hd
    exact hl (hd.trans (Finset.dvd_prod_of_mem _ hi))
  · rw [Polynomial.notMem_support_iff.mp hi]
    exact zero_mem _

#print axioms rpd_natDenominator_ne_zero
#print axioms rpd_integral_outside_denominator
#print axioms rpd_polynomialDenominator_ne_zero
#print axioms rpd_polynomial_integral_outside_denominator
end RPD

