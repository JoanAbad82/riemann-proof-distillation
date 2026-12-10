import HeckeLifts
import Lib.ClassField.Avatar.HeckeBaseChange

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Module LinearMap Submodule Finset
open scoped Polynomial InnerProductSpace
namespace New
theorem rpd_algHeckeValue_algebraic {E : Type} [Field E] [NumberField E]
    (θ : AlgHeckeChar E) (y : (𝔸f E)ˣ) :
    IsAlgebraic ℚ (θ.val.fst y : ℂ) := by
  obtain ⟨N,hN,γ,_,he⟩ := θ.exists_pow_eq_prod y
  apply IsAlgebraic.of_pow hN
  rw [he]
  apply (mem_algebraicClosure_iff (F := ℚ) (E := ℂ)).mp
  refine prod_mem fun τ _ ↦ ?_
  apply zpow_mem
  apply mem_algebraicClosure_iff.mpr
  let f : E →ₐ[ℚ] ℂ := τ.toRatAlgHom
  exact (isAlgebraic_algHom_iff f f.injective).mpr (IsAlgebraic.of_finite ℚ (γ : E))

namespace DescentPair
open AutChar
variable {E r n : Type} [Field E] [CMType E] [WeilData E]
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  (O : DescentPair E r n)

omit [DecidableEq n] in
theorem rpd_inverse_frobValue_eq_algHecke (w : FinPlace E) :
    (((HasWeight.inv (μ := O.charW)).toAlgebraic (-Fintype.card r) 0).val.fst
      (locIdele w (uniformizer w)) : ℂ) = (O.charW.frobValue r w)⁻¹ := by
  simp [frobValue, AutChar.spaceChar, HasWeight.toAlgebraic, HeckeChar.atUniformizer]
  ring

omit [DecidableEq n] in
theorem rpd_liftHeckeRoot_algebraic (w : FinPlace E) :
    IsAlgebraic ℚ (O.liftHeckeRoot w) := by
  have h := rpd_algHeckeValue_algebraic
    ((HasWeight.inv (μ := O.charW)).toAlgebraic (-Fintype.card r) 0) (locIdele w (uniformizer w))
  rw [O.rpd_inverse_frobValue_eq_algHecke w] at h
  have hq : IsAlgebraic ℚ (w.q : ℂ) := by
    exact (isIntegral_natCast (R := ℚ) w.q).isAlgebraic
  unfold liftHeckeRoot
  rw [mul_inv_rev]
  exact ((hq.pow (O.rankDiff - 1)).inv).mul h

omit [DecidableEq n] in
theorem rpd_inverse_frobValue_unit_outside_q {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : ℂ ≃+* PadicAlgCl ℓ) {w : FinPlace E} (hl : ¬ ℓ ∣ w.q) :
    ‖ι (O.charW.frobValue r w)⁻¹‖ = 1 := by
  let θ := (HasWeight.inv (μ := O.charW)).toAlgebraic (-Fintype.card r) 0
  have h := θ.norm_padic_eq_one (locIdele w (uniformizer w))
    ((algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp ι.toRingHom) (by
      intro v hv
      have hne : v ≠ w := by
        intro he
        subst v
        exact hl ((w.natCast_mem_iff_dvd hv).mp w.asIdeal.absNorm_mem)
      rw [locIdele_apply_of_ne hne, map_one])
  rw [show (θ.val.fst (locIdele w (uniformizer w)) : ℂ) = (O.charW.frobValue r w)⁻¹ from
    O.rpd_inverse_frobValue_eq_algHecke w] at h
  exact (PadicComplex.norm_extends ℓ _).symm.trans h

omit [DecidableEq n] in
theorem rpd_liftHeckeRoot_integral_outside_q {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : ℂ ≃+* PadicAlgCl ℓ) {w : FinPlace E} (hl : ¬ ℓ ∣ w.q) :
    O.liftHeckeRoot w ∈ embValRing (ι := PadicPlace.ofIso ι) := by
  have h := O.rpd_inverse_frobValue_unit_outside_q ι hl
  rw [map_inv₀, norm_inv] at h
  apply O.rpd_liftHeckeRoot_integral_of_frob_norm ι hl
  by_contra! hlt
  have hpos : 0 < ‖ι (O.charW.frobValue r w)‖ := by
    by_contra! hh
    have hz := le_antisymm hh (norm_nonneg _)
    simp [hz] at h
  have := one_lt_inv₀ hpos |>.mpr hlt
  linarith

#print axioms rpd_inverse_frobValue_eq_algHecke
#print axioms rpd_liftHeckeRoot_algebraic
#print axioms rpd_inverse_frobValue_unit_outside_q
#print axioms rpd_liftHeckeRoot_integral_outside_q
end DescentPair
#print axioms rpd_algHeckeValue_algebraic
end New

