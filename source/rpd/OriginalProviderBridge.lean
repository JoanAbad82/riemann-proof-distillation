import HybridClosure
import New.Congruences.FitTwistsExist

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Finset Real New.Selmer

namespace New.Data
variable {P : Parameters} (D : Data P)

/-- The original logarithmic ratio allowance, with no change to the
arithmetic budget. -/
noncomputable def rpdOriginalRatioAllowance (ℓ : ℕ) : ℝ :=
  twistError ℓ D * log ℓ

/-- The original logarithmic denominator allowance, including the
rank-one class-number term. -/
noncomputable def rpdOriginalDenominatorAllowance (ℓ : ℕ) : ℝ :=
  clearingBound D ℓ * log ℓ +
    padicValNat ℓ (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log ℓ

/-- Unconditional qualitative hybrid theorem for the actual original
admissible data, with the original providers used only on S(D). -/
theorem rpd_exists_hybrid_regularFamily :
    ∃ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) ∧ D.RpdZeroOutside S ∧
      ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ ∧
        (∀ κ : PrimePadicIso, (κ.prime : ℕ) ∉ S → θ κ = 1) ∧
        ∀ j : D.LiftIndex,
          D.IsDenominatorBound θ j (RpdTruncate S (D.rpdOriginalDenominatorAllowance)) := by
  apply D.rpd_hybrid_of_pointwise_bounds (D.rpdOriginalRatioAllowance)
    (D.rpdOriginalDenominatorAllowance)
  · intro κ
    have : ThePrime κ.1 := ⟨⟩
    exact exists_mFoldTwist_hasDenominatorsLe D ⟨κ.2⟩
  · intro T hT
    exact ((isNegligible_twistError D).sum_mul_log_le T hT).trans D.le_of_hasLogBound
  · intro T hT
    exact sum_clearingBound_add_padicValNat_le D T hT

#print axioms New.Selmer.exists_mFoldTwist_hasDenominatorsLe
#print axioms New.Selmer.sum_clearingBound_add_padicValNat_le
#print axioms New.Selmer.isNegligible_twistError
#print axioms rpd_exists_hybrid_regularFamily

end New.Data

