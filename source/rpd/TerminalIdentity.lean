import ExplicitShort
import IdentityIndex
noncomputable section
namespace New.Data
open Real Finset Module Submodule LevelPlaces.LevelForm
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2000
variable {P : Parameters} (D : Data P)

/-- Terminal comparison on the original data. The only arithmetic
input not supplied by the certified consumers is the actual local
identity-image colength for the selected family; the original seesaw
scalar and trivial-twist datum are supplied explicitly. -/
theorem rpd_star_inequality_of_identity_images :
    ∃ S : Finset ℕ, (∀ l ∈ S, l.Prime) ∧
      ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ ∧
        (∀ κ : PrimePadicIso, (κ.prime : ℕ) ∉ S → θ κ = 1) ∧
        ∀ (c : ℂ) (Ψ : D.Translations →₀ ℂ), c ≠ 0 →
          D.IsChainDatum 1 Ψ →
          (∀ φ : D.ramifiedSourceForms,
            D.lowerChain .one (D.poincare (c • (φ : D.SourceForm))) =
              compositeLift .one Ψ (φ : D.SourceForm)) →
          (∀ ι : PrimePadicIso,
            ColengthDvd (D.RpdActualLiftImage c 1 (θ ι) ι)
              (D.targetLattice.lattice (θ ι) ι)
              ((ι.prime : ℕ) ^ ⌊D.allowedLoss ι.prime * finrank ℂ D.SourceForm⌋₊) ∧
            ColengthDvd (D.RpdActualLiftImage c 1 (θ ι) ι.conj)
              (D.targetLattice.lattice (θ ι) ι.conj)
              ((ι.prime : ℕ) ^ ⌊D.allowedLoss ι.prime * finrank ℂ D.SourceForm⌋₊)) →
          D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  obtain ⟨S,hS,θ,hθ,hout,_,hC⟩ := D.rpd_exists_image_integral_forms_long_closed
  refine ⟨S,hS,θ,hθ,hout,?_⟩
  intro c Ψ hc hΨ h_seesaw h_local
  obtain ⟨h_dim_pos,t,ht_card,h_fill⟩ := D.rpd_enough_explicit_forms
  let loss : ℝ := D.f * D.a * D.logB ^ 4
  let logNormSq : ℝ := D.mainAmount - D.m * D.totalRemainder + loss
  let indexPerDim : ℝ := 10 * log (1 + 2 * D.b ^ 2) * D.errorUnit
  let short : Set D.ramifiedSourceForms :=
    {φ | (∀ κ : PrimePadicIso, φ ∈ D.RpdRamifiedIntegralAt κ) ∧
      ∀ (g : D.chosenGL) (σ : ℂ ≃+* ℂ),
        (D.Θ 1 (D.rpdExplicitPoincare c g φ)).normSqAt σ ≤ exp logNormSq}
  have h_span : span ℂ short = ⊤ := D.rpd_span_short_explicit c Ψ hΨ h_seesaw
  obtain ⟨n,y,h_indep,h_many,hy⟩ : ∃ (n : ℕ) (y : Fin n → D.targetForms),
      LinearIndependent ℂ y ∧ (1 - 4 / D.b ^ 2) * D.targetDim ≤ n ∧
      ∀ i : Fin n, ∃ g ∈ t, y i ∈ D.rpdExplicitPoincare c g '' short := by
    let images : Set D.targetForms := ⋃ g ∈ t, D.rpdExplicitPoincare c g '' short
    have span_eq : span ℂ images = ⨆ g ∈ t, (D.rpdExplicitPoincare c g).range := by
      simp only [images,span_iUnion₂,span_image,h_span,Submodule.map_top]
    obtain ⟨y,hy_mem,-,h_indep⟩ := exists_fun_fin_finrank_span_eq ℂ images
    refine ⟨finrank ℂ (span ℂ images),y,h_indep,by rw [span_eq]; exact h_fill c hc,fun i ↦ ?_⟩
    simpa only [images,Set.mem_iUnion,exists_prop] using hy_mem i
  have hn_le : (n : ℝ) ≤ D.targetDim := by simpa using h_indep.fintype_card_le_finrank
  have h_cov : D.targetLattice.CovolumeLe y (n * logNormSq) := by
    refine TwistedLattice.covolumeLe_of_normSqAt_le fun i σ ↦ ?_
    obtain ⟨g,-,φ,⟨-,hφ_short⟩,hφ_eq⟩ := hy i
    rw [normSqAt_targetLattice,← hφ_eq]
    exact hφ_short g σ
  have hy_int (i : Fin n) : ∃ g ∈ t, ∃ φ : D.ramifiedSourceForms,
      (∀ κ : PrimePadicIso, φ ∈ D.RpdRamifiedIntegralAt κ) ∧
        y i = D.rpdExplicitPoincare c g φ := by
    obtain ⟨g,hg,φ,⟨hφ_int,-⟩,hφ_eq⟩ := hy i
    exact ⟨g,hg,φ,hφ_int,hφ_eq.symm⟩
  have h_index := D.rpd_actualPoincare_imageIndex_of_local c θ t hy_int
    (fun ι s _ ↦ ⟨D.rpd_actualImage_colength_translate c (θ ι) ι s _ (h_local ι).1,
      D.rpd_actualImage_colength_translate c (θ ι) ι.conj s _ (h_local ι).2⟩)
  have h_budget : (#t : ℝ) * finrank ℂ D.ramifiedSourceForms * (2 * D.errorUnit) ≤
      D.targetDim * indexPerDim := by
    have h_errorUnit_nonneg : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
    calc _ ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) * (2 * D.errorUnit) := by grw [ht_card]
      _ = _ := by dsimp [indexPerDim]; ring
  have h_long :
      D.targetDim * (D.mainAmount - 3 * loss) ≤ n * logNormSq + 2 * (D.targetDim * indexPerDim) :=
    (hC h_indep h_many h_index h_cov).trans (by gcongr)
  have h_loss_pos : 0 < loss := HasLogBound.pos D
  have h_main : n * (D.mainAmount + loss) ≤ D.targetDim * (D.mainAmount + loss) :=
    mul_le_mul_of_nonneg_right hn_le (add_nonneg D.mainAmount_nonneg h_loss_pos.le)
  let err : ℝ := 4 * loss + 2 * indexPerDim
  have h_both : n * (D.m * D.totalRemainder) ≤ D.targetDim * err := by
    simp only [logNormSq,err] at h_long ⊢
    linarith [h_long,h_main]
  have h_half : (D.targetDim : ℝ) ≤ n * 2 := by
    have h_share : 4 / D.b ^ 2 ≤ 2⁻¹ := D.le_of_hasLogBound
    calc (D.targetDim : ℝ) = (1 - 2⁻¹) * D.targetDim * 2 := by ring
      _ ≤ (1 - 4 / D.b ^ 2) * D.targetDim * 2 := by grw [h_share]
      _ ≤ n * 2 := by grw [h_many]
  have hn_pos : (0 : ℝ) < n :=
    pos_of_mul_pos_left ((Nat.cast_pos.2 h_dim_pos).trans_le h_half) zero_le_two
  have h_err : |2 * err| ≤ D.f * D.a * D.logB ^ 5 := D.le_of_hasLogBound
  refine le_of_mul_le_mul_left ?_ hn_pos
  calc n * (D.m * D.totalRemainder) ≤ D.targetDim * |err| := by grw [h_both, ← le_abs_self]
    _ ≤ n * 2 * |err| := by grw [h_half]
    _ = n * |2 * err| := by rw [abs_mul,Nat.abs_ofNat,mul_assoc]
    _ ≤ n * (D.f * D.a * D.logB ^ 5) := by grw [h_err]

end New.Data
