import AverageDefect
open Module Finset Submodule LinearMap Real Complex Fintype
open scoped InnerProductSpace ComplexOrder
namespace New.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
variable {P : Parameters} (D : Data P)

/-- Direct B on the actual ramified Poincaré images, with one set of
translates valid for all nonzero explicit F06 normalizations. -/
theorem rpd_enough_explicit_forms :
    0 < D.targetDim ∧
    ∃ t : Finset D.chosenGL,
      #t * finrank ℂ D.ramifiedSourceForms ≤ 5 * D.targetDim * Real.log (1 + 2 * D.b ^ 2) ∧
      ∀ c : ℂ, c ≠ 0 →
        (1 - 4 / D.b ^ 2) * D.targetDim ≤
          finrank ℂ ↥(⨆ s ∈ t, (D.rpdExplicitPoincare c s).range) := by
  classical
  letI : Fintype D.chosenGL := .ofFinite D.chosenGL
  let S := EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)
  let T := D.principalForms (D.spaceY 0)
  let V := D.targetForms
  let ρ : Representation ℂ D.chosenGL T := D.principalRep (D.spaceY 0)
  let P0 : S →ₗ[ℂ] T := D.scaledPoincare
  let E : T →ₗ[ℂ] T := ρ.asAlgebraHom D.e₀
  let C : T →ₗ[ℂ] V := E.rangeRestrict
  let R : Submodule ℂ S := D.ramifiedSourceForms.map D.sourceFormCoords.toLinearMap
  let X : ℝ := finrank ℂ S
  let d : ℝ := D.targetDim
  let L (s : D.chosenGL) : S →ₗ[ℂ] V := C ∘ₗ ρ s ∘ₗ P0
  let A (s : D.chosenGL) : S →ₗ[ℂ] V := L s ∘ₗ orthoProj R
  let W (s : D.chosenGL) : Submodule ℂ V := D.ramifiedSourceForms.map (D.goodPoincare s)
  have hb : 1000 ≤ D.b := D.filling.thousand_le_b
  have hbpos : 0 < D.b := by linarith
  have hXeq : (finrank ℂ D.SourceForm : ℝ) = X := by
    change (finrank ℂ D.SourceForm : ℝ) = (finrank ℂ S : ℝ)
    exact_mod_cast D.sourceFormCoords.finrank_eq
  have hXfill : X = D.filling.sourceDim := by
    exact New.Filling.finrank_source_eq_sourceDim
  have hX : 0 < X := by
    rw [hXfill]
    exact_mod_cast D.filling_fits.finrank_levelSpace_eq_sourceDim.2.2
  have hRdim : finrank ℂ R = finrank ℂ D.ramifiedSourceForms :=
    D.sourceFormCoords.finrank_map_eq _
  have hr : (1-(D.b^8)⁻¹)*X ≤ finrank ℂ R := by
    rw [hRdim]
    calc _ ≤ (1-D.f/(D.N-1 : ℝ))*X :=
          mul_le_mul_of_nonneg_right (sub_le_sub_left D.f_div_N_sub_one_le 1) hX.le
      _ ≤ _ := by rw [← hXeq]; exact D.le_finrank_ramifiedSourceForms
  have hρ (s : D.chosenGL) (x y : T) : inner ℂ (ρ s x) (ρ s y) = inner ℂ x y :=
    Space.inner_formRep ..
  have hcomm (s : D.chosenGL) : Commute E (ρ s) := by
    simpa [E,ρ] using ((D.isCentralProj_e₀.2.commute (.single s 1)).map ρ.asAlgebraHom).symm
  have hE : E.IsSymmetricProjection := D.isCentralProj_e₀.isSymmetricProjection hρ
  have hC (x : T) : ‖C x‖ ≤ ‖x‖ := by
    have hh := norm_sq_eq_add_of_isSymmetricProjection hE x
    change ‖E x‖ ≤ ‖x‖
    nlinarith [sq_nonneg ‖(1-E) x‖, norm_nonneg (E x), norm_nonneg x]
  -- Use the original lower moment bound, not the terminal spreading theorem.
  obtain ⟨hg, hproj, hsmall⟩ := D.bad_types_rare
  have hnear : IsNearIsometry (E ∘ₗ P0) (5*(D.b^4)⁻¹) := by
    change IsNearIsometry (((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀) ∘ₗ D.scaledPoincare) _
    rw [← hproj]
    exact D.hasAmplitudeBlocks_scaledPoincare.isNearIsometry_piTensorElem_comp D.inner_levelRepresentation hg hsmall
  have hnearA (s : D.chosenGL) (U : Submodule ℂ S) (hUR : U ≤ R) :
      (finrank ℂ U : ℝ) - (5*(D.b^4)⁻¹*X) ≤ hilbertSchmidtNorm (A s ∘ₗ orthoProj U)^2 := by
    have hnorm : hilbertSchmidtNorm ((E ∘ₗ P0) ∘ₗ orthoProj U) ≤
        hilbertSchmidtNorm (A s ∘ₗ orthoProj U) := by
      apply hilbertSchmidtNorm_le_of_norm_le
      intro x
      have hh : orthoProj R (orthoProj U x) = orthoProj U x :=
        R.starProjection_eq_self_iff.2 (hUR (U.starProjection_apply_mem x))
      change ‖E (P0 (orthoProj U x))‖ ≤ ‖E (ρ s (P0 (orthoProj R (orthoProj U x))))‖
      rw [hh, ← End.mul_apply, (hcomm s).eq, End.mul_apply]
      have hunit (y : T) : ‖ρ s y‖ = ‖y‖ := by
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),hρ,← norm_eq_sqrt_re_inner]
      rw [hunit]
    exact (hnear U).trans (pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) hnorm 2)
  have hsat (s : D.chosenGL) := rpd_spectral_saturation (A s) R (5*(D.b^4)⁻¹*X) (hnearA s)
  choose Q hQpos hQcon hQdom hQrange hQtrace using hsat
  have hW (s : D.chosenGL) : (A s).range ≤ W s := by
    rintro y ⟨z,rfl⟩
    have hz : orthoProj R z ∈ R := R.starProjection_apply_mem z
    obtain ⟨φ,hφ,hφz⟩ := hz
    have hpre : D.sourceFormCoords.symm (orthoProj R z) ∈ D.ramifiedSourceForms := by
      rw [← hφz]
      simpa using hφ
    change orthoProj R z ∈ (W s).comap (E.rangeRestrict ∘ₗ ρ s ∘ₗ P0)
    change orthoProj R z ∈ (W s).comap
      (((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
        D.principalRep (D.spaceY 0) s ∘ₗ D.scaledPoincare)
    rw [D.comap_scaledPoincare_eq_comap_goodPoincare]
    exact ⟨D.sourceFormCoords.symm (orthoProj R z),hpre,rfl⟩
  have hposR : (1-orthoProj R : S →ₗ[ℂ] S).IsPositive := by
    have ht : (1 : S →ₗ[ℂ] S).IsSymmetricProjection := by
      simpa [Submodule.starProjection_top,End.one_eq_id] using
        (Submodule.isSymmetricProjection_starProjection (⊤ : Submodule ℂ S))
    exact ((Submodule.isSymmetricProjection_starProjection R).sub_of_range_le_range ht (by simp [End.one_eq_id])).isPositive
  have hcovdom (s : D.chosenGL) :
      (C ∘ₗ ((ρ s ∘ₗ P0) ∘ₗ (ρ s ∘ₗ P0).adjoint) ∘ₗ C.adjoint - Q s).IsPositive := by
    have hdif : (L s ∘ₗ (L s).adjoint - A s ∘ₗ (A s).adjoint).IsPositive := by
      have hh := hposR.conj_adjoint (L s)
      have heq : L s ∘ₗ (L s).adjoint - A s ∘ₗ (A s).adjoint =
          L s ∘ₗ (1-orthoProj R) ∘ₗ (L s).adjoint := by
        apply LinearMap.ext
        intro x
        change ((L s ∘ₗ (L s).adjoint) - (L s ∘ₗ orthoProj R) ∘ₗ (L s ∘ₗ orthoProj R).adjoint) x = _
        rw [adjoint_comp (L s) (orthoProj R),adjoint_orthoProj R]
        change L s ((L s).adjoint x) -
          L s (orthoProj R (orthoProj R ((L s).adjoint x))) =
          L s ((1-orthoProj R) ((L s).adjoint x))
        have hh : orthoProj R (orthoProj R ((L s).adjoint x)) = orthoProj R ((L s).adjoint x) :=
          LinearMap.congr_fun (orthoProj_comp_self R) ((L s).adjoint x)
        rw [hh,LinearMap.sub_apply,End.one_eq_id,id_apply,map_sub]
      rw [heq]
      exact hh
    have heq : C ∘ₗ ((ρ s ∘ₗ P0) ∘ₗ (ρ s ∘ₗ P0).adjoint) ∘ₗ C.adjoint = L s ∘ₗ (L s).adjoint := by
      change _ = (C ∘ₗ (ρ s ∘ₗ P0)) ∘ₗ (C ∘ₗ (ρ s ∘ₗ P0)).adjoint
      simp only [adjoint_comp,comp_assoc]
    rw [heq]
    convert hdif.add (hQdom s) using 1 <;> abel
  have hsum := rpd_average_covariance_bound ρ hρ P0 C hC Q hQpos hcovdom
  have hm : (finrank ℂ V : ℝ) * hilbertSchmidtNorm (∑ s : D.chosenGL,Q s)^2 ≤
      (Fintype.card D.chosenGL : ℝ)^2 * ((1+9/D.b^4)*X^2) := by
    have hm0 := D.targetDim_mul_sum_hilbertSchmidtNorm_sq_le
    rw [← hXfill] at hm0
    calc _ ≤ d * (Fintype.card D.chosenGL * ∑ s : D.chosenGL,hilbertSchmidtNorm (P0.adjoint ∘ₗ ρ s ∘ₗ P0)^2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = Fintype.card D.chosenGL * (D.targetDim * ∑ s : D.chosenGL,hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ D.principalRep (D.spaceY 0) s ∘ₗ D.scaledPoincare)^2) := by
        change d * _ = _
        simp only [P0,ρ,d]
        ring
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left hm0 (by positivity)).trans_eq ?_
        ring
  have htr (s : D.chosenGL) : (1-6/D.b^4)*X ≤ (LinearMap.trace ℂ V (Q s)).re := by
    have hpow : (D.b^8)⁻¹ ≤ (D.b^4)⁻¹ := by
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_right₀ (by linarith) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hpow hX.le
    have h := hQtrace s
    rw [div_eq_mul_inv]
    nlinarith [hr]
  obtain ⟨hd,hXd,hdef⟩ := rpd_centered_defect Q hQpos X D.b hX hb htr hm hQcon
  change 0 < d at hd
  change X ≤ 2*d at hXd
  let β := X/(2*d)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ1 : β ≤ 1 := (div_le_one (by positivity)).2 hXd
  let l : ℕ := ⌈Real.log (D.b^2/2)/β⌉₊
  obtain ⟨t,ht,hspan⟩ := rpd_cutoff_selection Q W hQpos hQcon
      (fun s ↦ (hQrange s).trans (hW s)) (X/d) (by positivity)
      (by change X/d/2 ≤ 1; convert hβ1 using 1 <;> ring) (21*X^2/(D.b^4*d)) hdef l
  have hspan' : d - finrank ℂ ↥(⨆ s ∈ t,W s) ≤ 84*d/D.b^4+(1-β)^l*d := by
    refine hspan.trans_eq ?_
    change 21*X^2/(D.b^4*d)/(X/d/2)^2+(1-X/d/2)^l*d = _
    have hbe : X/d/2 = β := by dsimp [β]; ring
    rw [hbe]
    congr 1
    dsimp [β]
    field_simp
    <;> ring
  -- Same numerical proof as F12 Replay.lean, with dim H bounded by d.
  have hL : 0 ≤ Real.log (D.b^2/2) := log_nonneg (by nlinarith)
  have hlge : Real.log (D.b^2/2) ≤ (l:ℝ)*β := (div_le_iff₀ hβ).1 (Nat.le_ceil _)
  have hlle : (l:ℝ)*β ≤ Real.log (D.b^2/2)+1 := by
    calc _ ≤ (Real.log (D.b^2/2)/β+1)*β :=
          mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hβ.le
      _ = Real.log (D.b^2/2)+β := by field_simp
      _ ≤ _ := by linarith
  have hlog : 1 ≤ Real.log (1+2*D.b^2) :=
    (le_log_iff_exp_le (by positivity)).2 (by nlinarith [exp_one_lt_three])
  have hlog' : Real.log (D.b^2/2) ≤ Real.log (1+2*D.b^2) := log_le_log (by positivity) (by nlinarith)
  have hcount : (l:ℝ)*X ≤ 2*d*(Real.log (D.b^2/2)+1) := by
    have heq : X = 2*d*β := by dsimp [β]; field_simp
    calc _ = 2*d*((l:ℝ)*β) := by rw [heq]; ring
      _ ≤ _ := by gcongr
  have hpow : (1-β)^l ≤ 2/D.b^2 := by
    calc _ ≤ (Real.exp (-β))^l := pow_le_pow_left₀ (sub_nonneg.mpr hβ1) (one_sub_le_exp_neg β) _
      _ = Real.exp (-(l*β)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log (D.b^2/2)) := exp_le_exp.2 (by linarith)
      _ = 2/D.b^2 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; ring
  have hsize : 84*d/D.b^4 ≤ 2*d/D.b^2 := by
    apply (div_le_div_iff₀ (by positivity : 0 < D.b^4) (by positivity : 0 < D.b^2)).2
    have hb2 : 42 ≤ D.b^2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hb2 (show 0 ≤ 2*d*D.b^2 by positivity)
    ring_nf at hmul ⊢
    linarith
  have hdNat : 0 < D.targetDim := by
    change (0:ℝ) < (D.targetDim:ℝ) at hd
    exact_mod_cast hd
  refine ⟨hdNat,t,?_,?_⟩
  · have hrt : (finrank ℂ D.ramifiedSourceForms : ℝ) ≤ X := by
      rw [← hXeq]; exact_mod_cast D.ramifiedSourceForms.finrank_le
    calc _ ≤ (l:ℝ)*X := by gcongr <;> exact_mod_cast ht
      _ ≤ 2*d*(Real.log (D.b^2/2)+1) := hcount
      _ ≤ _ := by
        change _ ≤ 5*d*Real.log (1+2*D.b^2)
        nlinarith [mul_le_mul_of_nonneg_left hlog hd.le,mul_le_mul_of_nonneg_left hlog' hd.le]
  · intro c hc
    rw [iSup_congr fun s ↦ iSup_congr fun _ ↦ D.rpd_range_explicitPoincare c hc s]
    change (1-4/D.b^2)*d ≤ finrank ℂ ↥(⨆ s ∈ t,W s)
    have hh := hspan'.trans (add_le_add hsize (mul_le_mul_of_nonneg_right hpow hd.le))
    rw [show 2*d/D.b^2 + 2/D.b^2*d = (4/D.b^2)*d by ring] at hh
    calc (1-4/D.b^2)*d = d-(4/D.b^2)*d := by ring
      _ ≤ _ := sub_le_comm.mp hh
end
end New.Data
