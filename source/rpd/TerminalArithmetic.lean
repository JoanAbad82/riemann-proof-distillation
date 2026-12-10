import TerminalIdentity
import New.UpperBound.Divisibility.LocalDivisibility
noncomputable section
namespace New.Data
open Submodule Module Real Finset LevelPlaces.LevelForm Parameters
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 2000
variable {P : Parameters} (D : Data P)

theorem rpd_star_inequality_of_common_seesaw
    (c : ℂ) (hc : c ≠ 0)
    (h_seesaw : ∀ ϑ : D.Twist, ∃ Ψ : D.Translations →₀ ℂ,
      IsChainDatum ϑ Ψ ∧ ∀ φ : D.ramifiedSourceForms,
        D.lowerChain ϑ (D.poincare (c • (φ : D.SourceForm))) =
          compositeLift ϑ Ψ (φ : D.SourceForm)) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  classical
  obtain ⟨S,hS,θ,hθ,hout,hterminal⟩ := D.rpd_star_inequality_of_identity_images
  obtain ⟨Ψ,hΨ,h_eq⟩ := h_seesaw 1
  apply hterminal c Ψ hc hΨ h_eq
  have hnorm (l : ℕ) [Fact l.Prime] :
      ‖(D.rpdExplicitInvGainFactor : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ (-D.rpdExplicitGainExponent l) := by
    have hp (p : ℕ) (h : p ∈ D.smallNonsplitPrimes ∪ {D.N}) : p.Prime := by
      rcases mem_union.1 h with h | h
      · exact (mem_filter.1 h).2.1
      · rw [mem_singleton.1 h]; exact D.N_prime
    push_cast [rpdExplicitInvGainFactor]
    rw [norm_prod, prod_eq_single l, norm_zpow]
    · intro p hp' hpl
      have h_coprime : l.Coprime p :=
        (Nat.coprime_primes (Fact.out : l.Prime) (hp p hp')).2 hpl.symm
      rw [norm_zpow, h_coprime.norm_natCast_eq_one, one_zpow]
    · rw [notMem_union, notMem_singleton]
      rintro ⟨h_notMem,hN⟩
      have h_cases : chiK P.d l = 1 ∨ D.x₁ ≤ l :=
        chiK_eq_one_or_le_of_notMem_smallNonsplitPrimes h_notMem
      simp [rpdExplicitGainExponent,D.gain_eq_zero h_cases,allowedLoss,h_notMem,hN]
  have hlocal (κ : PrimePadicIso) (ξ : D.MFoldTwist) (hQ : Nat.Coprime κ.prime ξ.normQ) :
      ColengthDvd (D.RpdActualLiftImage c 1 ξ κ)
        (D.targetLattice.lattice ξ κ)
        ((κ.prime : ℕ) ^ ⌊D.allowedLoss κ.prime * finrank ℂ D.SourceForm⌋₊) := by
    let : PadicPlace κ.prime := κ.place
    obtain ⟨j,U,hj,hindex,hgauge⟩ :=
      exists_colengthDvd_gaugeLe_compositeLift (D:=D) (p:=κ.prime)
    obtain ⟨Ψξ,hΨξ,h_eqξ⟩ := h_seesaw ξ.toTwist
    let M := D.RpdRamifiedIntegralAt κ
    let N := D.targetLattice.lattice ξ κ
    let A := (((D.targetLattice.lift ξ).comp (D.rpdExplicitPoincare c 1)).restrictScalars κ.integers)
    have hsource : ColengthDvd M (N.comap A) ((κ.prime : ℕ) ^ j) := by
      apply hindex.comap (D.ramifiedSourceForms.subtype.restrictScalars _)
      · intro φ hφ
        exact hφ
      · intro φ hφ hU
        have hg := hgauge ξ.toTwist Ψξ hΨξ hQ φ.val hU φ.prop
        have h_gauge : GaugeLe 1 1
            (((κ.prime : ℕ) : ℂ) ^ (-D.rpdExplicitGainExponent κ.prime) •
              compositeLift ξ.toTameChar Ψξ φ.val) :=
          hg.zpow_neg_smul ((Int.floor_le _).trans_eq (neg_sub _ _).symm)
        have h_norm : ‖ιₚ (D.rpdExplicitInvGainFactor : ℂ)‖ =
            ‖ιₚ (((κ.prime : ℕ) : ℂ) ^ (-D.rpdExplicitGainExponent κ.prime))‖ := by
          simp [hnorm]
        have h_lift_mem :
            (D.rpdExplicitInvGainFactor : ℂ) •
              D.lowerChainAtLevel ξ (D.poincare (c • (φ : D.SourceForm))) ∈
                  integralForms κ.place := fun g ↦ by
          show weylGauge D.columnsY (D.lastEntry D.m) g ((D.rpdExplicitInvGainFactor : ℂ) •
            (D.lowerChain ξ.toTameChar (D.poincare (c • (φ : D.SourceForm)))).val g) ≤ 1
          rw [h_eqξ φ, weylGauge_smul, h_norm, ← weylGauge_smul]
          simpa using h_gauge g
        change D.Θ ξ (D.rpdExplicitPoincare c 1 φ) ∈ integralForms κ.place
        have heq : D.rpdExplicitPoincare c 1 φ =
            (D.rpdExplicitInvGainFactor : ℂ) • D.goodProjTranslate 1 (D.poincare (c • (φ : D.SourceForm))) := by
          change ((D.rpdExplicitInvGainFactor : ℂ) * c) • D.goodProjTranslate 1 (D.poincare φ) = _
          rw [map_smul D.poincare,map_smul (D.goodProjTranslate 1),mul_smul]
        let v : D.targetForms := D.goodProjTranslate 1 (D.poincare (c • (φ : D.SourceForm)))
        have h_scale : D.Θ ξ (D.rpdExplicitPoincare c 1 φ) =
            (D.rpdExplicitInvGainFactor : ℂ) • D.Θ ξ v := by
          calc
            _ = D.Θ ξ ((D.rpdExplicitInvGainFactor : ℂ) • v) := congrArg (D.Θ ξ) heq
            _ = _ := (D.Θ ξ).map_smul _ _
        have hv : (D.rpdExplicitInvGainFactor : ℂ) • D.Θ ξ v ∈ integralForms κ.place :=
          goodProjTranslate_mem_integralForms κ.place h_lift_mem 1
        exact h_scale.symm ▸ hv
    have h_image : ColengthDvd (D.RpdActualLiftImage c 1 ξ κ) N ((κ.prime : ℕ) ^ j) :=
      hsource.map A le_sup_left (map_comap_le A _)
    exact h_image.of_dvd (pow_dvd_pow _ (Nat.le_floor hj))
  intro ι
  exact ⟨hlocal ι (θ ι) (hθ.coprime ι),hlocal ι.conj (θ ι) (hθ.coprime ι)⟩

#print axioms rpd_star_inequality_of_common_seesaw
end New.Data
