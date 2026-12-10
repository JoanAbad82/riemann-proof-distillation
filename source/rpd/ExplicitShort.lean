import ExplicitGain
import New.UpperBound.Size.ArchimedeanSize
noncomputable section
namespace New.Data
open Submodule Module Real Finset LevelPlaces.LevelForm Parameters
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 1500
variable {P : Parameters} (D : Data P)

/-- A(a) for the actual explicit F06 normalization. Only the original
trivial-twist seesaw equality is needed; no divisibility provider enters
the proof or the normalization. -/
theorem rpd_span_short_explicit
    (c : ℂ) (Ψ : D.Translations →₀ ℂ) (hΨ : D.IsChainDatum 1 Ψ)
    (h_seesaw : ∀ φ : D.ramifiedSourceForms,
      D.lowerChain .one (D.poincare (c • (φ : D.SourceForm))) =
        compositeLift .one Ψ (φ : D.SourceForm)) :
    span ℂ {φ : D.ramifiedSourceForms |
      (∀ κ : PrimePadicIso, φ ∈ D.RpdRamifiedIntegralAt κ) ∧
        ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
          (D.Θ 1 (D.rpdExplicitPoincare c s φ)).normSqAt σ ≤
            exp (D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4)} = ⊤ := by
  refine eq_top_mono (span_mono ?_) D.span_isShort_ramifiedSourceForms_eq_top
  rintro φ ⟨h_integral,h_size⟩
  refine ⟨fun ι ↦ ?_,fun s σ ↦ ?_⟩
  · let : PadicPlace ι.1 := ι.place
    exact ⟨φ.val.prop, h_integral ι.1⟩
  let z := D.poincare (c • (φ : D.SourceForm))
  set β : ℝ := D.mainAmount - D.m * D.totalRemainder +
    2 * ∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l + D.errorUnit with β_def
  have h_chain (g : Gf D.E (D.Y D.m)) :
      weylNormSq (σ ∘ (D.lowerChain .one z).val g) ≤ exp (D.errorUnit + β) := by
    change weylNormSq (σ ∘ (D.lowerChain .one (D.poincare (c • (φ : D.SourceForm)))).val g) ≤ _
    rw [h_seesaw φ]
    exact weylNormSq_compositeLift_le hΨ (h_size σ) g
  have h_target : (D.Θ 1 (D.goodProjTranslate s z)).normSqAt σ ≤
      exp (D.x ^ 99 + (D.errorUnit + β)) :=
    normSqAt_goodProjTranslate_le h_chain
  have hp : 0 < D.rpdExplicitInvGainFactor := by
    unfold rpdExplicitInvGainFactor
    apply prod_pos
    intro l hl
    have hprime : l.Prime := by
      rcases mem_union.1 hl with h | h
      · exact (mem_filter.1 h).2.1
      · rw [mem_singleton.1 h]
        exact D.N_prime
    exact zpow_pos (mod_cast hprime.pos) _
  have h_norm : ‖σ D.rpdExplicitInvGainFactor‖ ^ 2 = exp (2 * log D.rpdExplicitInvGainFactor) := by
    rw [two_mul, exp_add, exp_log (mod_cast hp), ← sq]
    simp
  let v : D.targetForms := D.goodProjTranslate s z
  have heq : D.rpdExplicitPoincare c s φ =
      (D.rpdExplicitInvGainFactor : ℂ) • v := by
    change ((D.rpdExplicitInvGainFactor:ℂ)*c) • D.goodProjTranslate s (D.poincare φ) =
      (D.rpdExplicitInvGainFactor:ℂ) • D.goodProjTranslate s (D.poincare (c • (φ:D.SourceForm)))
    rw [map_smul D.poincare, map_smul (D.goodProjTranslate s),mul_smul]
  have h_scale :
      (D.Θ 1 (D.rpdExplicitPoincare c s φ)).normSqAt σ =
      exp (2 * log D.rpdExplicitInvGainFactor) * (D.Θ 1 (D.goodProjTranslate s z)).normSqAt σ := by
    rw [heq]
    change ((D.Θ 1) ((D.rpdExplicitInvGainFactor:ℂ) • v)).normSqAt σ = _
    rw [map_smul (D.Θ 1), ← h_norm]
    let w := D.Θ 1 v
    change ((D.rpdExplicitInvGainFactor:ℂ) • w).normSqAt σ =
      ‖σ D.rpdExplicitInvGainFactor‖^2 * w.normSqAt σ
    unfold normSqAt
    rw [mul_classSum]
    congr 1
    funext g
    change weylNormSq (σ ∘ ((D.rpdExplicitInvGainFactor:ℂ) • w g)) =
      ‖σ D.rpdExplicitInvGainFactor‖^2 * weylNormSq (σ ∘ w g)
    exact weylNormSq_comp_smul _ σ _
  have h_error : D.x ^ 99 + 4 * D.errorUnit + 2 * D.b ≤ D.f * D.a * D.logB ^ 4 :=
    D.le_of_hasLogBound
  rw [h_scale]
  calc _ ≤ exp (2 * log D.rpdExplicitInvGainFactor) * exp (D.x ^ 99 + (D.errorUnit + β)) :=
      mul_le_mul_of_nonneg_left h_target (exp_nonneg _)
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp, β_def]
      linarith [D.rpd_log_explicit_gain_le]

end New.Data
