import ActualPoincareIndex
import New.UpperBound.Size.ArchimedeanSize
noncomputable section
namespace New.Data
open Submodule Module Real Finset LevelPlaces.LevelForm Parameters
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 1500
variable {P : Parameters} (D : Data P)

theorem rpd_log_explicit_gain_le :
    log D.rpdExplicitInvGainFactor ≤
      -∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l + D.errorUnit + D.b := by
  classical
  have hp (l : ℕ) (hl : l ∈ D.smallNonsplitPrimes ∪ {D.N}) : l.Prime := by
    rcases mem_union.1 hl with h | h
    · exact (mem_filter.1 h).2.1
    · rw [mem_singleton.1 h]
      exact D.N_prime
  have h_ne : ∀ l ∈ D.smallNonsplitPrimes ∪ {D.N}, (l : ℝ) ^ (-D.rpdExplicitGainExponent l) ≠ 0 :=
    fun l hl ↦ zpow_ne_zero _ (mod_cast (hp l hl).ne_zero)
  have h_term : ∀ l ∈ D.smallNonsplitPrimes, log l ≤ D.x₁ := by
    intro l hl
    have h_lt : l < ⌈D.x₁⌉₊ := mem_range.1 (mem_of_mem_filter l hl)
    exact (log_le_self l.cast_nonneg).trans (Nat.lt_ceil.1 h_lt).le
  have h_card : #D.smallNonsplitPrimes ≤ ⌈D.x₁⌉₊ := (card_filter_le _ _).trans_eq (card_range _)
  have h_round : ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, log l ≤ D.b := by
    calc ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, log l
        ≤ ∑ l ∈ D.smallNonsplitPrimes, log l + log D.N := by
          rw [← sum_singleton (fun l : ℕ ↦ log l) D.N, ← sum_union_inter]
          exact le_add_of_nonneg_right (sum_nonneg fun l _ ↦ log_natCast_nonneg l)
      _ ≤ ⌈D.x₁⌉₊ * D.x₁ + log D.N := by
        grw [sum_le_card_nsmul _ _ _ h_term, nsmul_eq_mul, h_card]
      _ ≤ D.b := D.le_of_hasLogBound
  have h_gain : ∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l =
      ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, D.gain l * log l := by
    refine sum_subset subset_union_left fun l hl hl_notMem ↦ ?_
    rw [mem_singleton.1 ((mem_union.1 hl).resolve_left hl_notMem),
      D.gain_eq_zero (.inr D.le_of_hasLogBound), zero_mul]
  calc log D.rpdExplicitInvGainFactor =
        ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, -D.rpdExplicitGainExponent l * log l := by
          push_cast [rpdExplicitInvGainFactor, log_prod h_ne, log_zpow]
          rfl
    _ ≤ ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, (-D.gain l + D.allowedLoss l + 1) * log l := by
      gcongr with l
      grw [rpdExplicitGainExponent, ← Int.sub_one_lt_floor]
      linarith
    _ = -∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l +
          ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, D.allowedLoss l * log l +
          ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, log l := by
      simp only [h_gain, add_mul, neg_mul, one_mul, sum_add_distrib, sum_neg_distrib]
    _ ≤ -∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l + D.errorUnit + D.b := by
      grw [D.sum_allowedLoss_mul_log_le, h_round]


end New.Data
