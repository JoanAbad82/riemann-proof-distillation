import ActualPoincareIndex

open Module Finset Submodule LinearMap Real
open scoped InnerProductSpace
namespace New
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Finite product selection, F11 section 5, with a spectral subspace H.
No spreading or preimage-greedy hypothesis is needed. -/
theorem rpd_product_selection
    {T Γ : Type} [NormedAddCommGroup T] [InnerProductSpace ℂ T]
    [FiniteDimensional ℂ T] [Fintype Γ] [Nonempty Γ]
    (H : Submodule ℂ T) (W : Γ → Submodule ℂ T)
    (M : Γ → H →ₗ[ℂ] H) (β : ℝ) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hmean : ∀ v : H, ∑ s : Γ, ‖M s v‖ ^ 2 ≤
      Fintype.card Γ * ((1-β) * ‖v‖ ^ 2))
    (hfix : ∀ s (v : H), (v : T) ∈ (W s)ᗮ → M s v = v)
    (l : ℕ) :
    ∃ t : Finset Γ, #t ≤ l ∧
      (finrank ℂ T : ℝ) - finrank ℂ ↥(⨆ s ∈ t, W s) ≤
        (finrank ℂ T - finrank ℂ H : ℝ) +
          (1-β)^l * finrank ℂ H := by
  classical
  have hcard : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hrate : 0 ≤ 1-β := sub_nonneg.mpr hβ'
  have hex : ∀ n : ℕ, ∃ t : Finset Γ, #t ≤ n ∧
      ∃ L : H →ₗ[ℂ] H,
        hilbertSchmidtNorm L ^ 2 ≤ (1-β)^n * finrank ℂ H ∧
        ∀ v : H, (v : T) ∈ (⨆ s ∈ t, W s)ᗮ → L v = v := by
    intro n
    induction n with
    | zero =>
      refine ⟨∅, by simp, 1, ?_, ?_⟩
      · simpa [End.one_eq_id, orthoProj, Submodule.starProjection_top] using (hilbertSchmidtNorm_orthoProj_sq (⊤ : Submodule ℂ H)).le
      · simp
    | succ n ih =>
      obtain ⟨t, ht, L, hL, hfixed⟩ := ih
      have hsum : ∑ s : Γ, hilbertSchmidtNorm (M s ∘ₗ L) ^ 2 ≤
          Fintype.card Γ * ((1-β) * hilbertSchmidtNorm L ^ 2) := by
        simp_rw [hilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℂ H), comp_apply]
        rw [sum_comm]
        calc _ ≤ ∑ j : Fin (finrank ℂ H), Fintype.card Γ *
                ((1-β) * ‖L (stdOrthonormalBasis ℂ H j)‖ ^ 2) :=
              sum_le_sum fun j _ ↦ hmean _
             _ = _ := by simp only [← mul_assoc, ← mul_sum]
      obtain ⟨s, -, hs⟩ : ∃ s ∈ (Finset.univ : Finset Γ),
          hilbertSchmidtNorm (M s ∘ₗ L) ^ 2 ≤ (1-β) * hilbertSchmidtNorm L ^ 2 :=
        exists_le_of_sum_le univ_nonempty (by rwa [sum_const, card_univ, nsmul_eq_mul])
      refine ⟨insert s t, (card_insert_le s t).trans (by omega), M s ∘ₗ L, ?_, ?_⟩
      · calc _ ≤ (1-β) * hilbertSchmidtNorm L ^ 2 := hs
             _ ≤ (1-β) * ((1-β)^n * finrank ℂ H) := mul_le_mul_of_nonneg_left hL hrate
             _ = _ := by rw [pow_succ]; ring
      · intro v hv
        have hst : W s ≤ (⨆ a ∈ insert s t, W a) :=
          le_iSup_of_le s (le_iSup_of_le (mem_insert_self s t) le_rfl)
        have htt : (⨆ a ∈ t, W a) ≤ (⨆ a ∈ insert s t, W a) :=
          iSup_le fun a ↦ iSup_le fun ha ↦ le_iSup_of_le a
            (le_iSup_of_le (mem_insert_of_mem ha) le_rfl)
        rw [comp_apply, hfixed v (Submodule.orthogonal_le htt hv)]
        exact hfix s v (Submodule.orthogonal_le hst hv)
  obtain ⟨t, ht, L, hL, hfixed⟩ := hex l
  let V : Submodule ℂ T := ⨆ s ∈ t, W s
  let U : Submodule ℂ H := Vᗮ.comap H.subtype
  have hcomp : L ∘ₗ orthoProj U = orthoProj U := by
    apply LinearMap.ext
    intro v
    exact hfixed _ (U.starProjection_apply_mem v)
  have hU : (finrank ℂ U : ℝ) ≤ hilbertSchmidtNorm L ^ 2 := by
    rw [← hilbertSchmidtNorm_orthoProj_sq U, ← hcomp]
    exact pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_comp_orthoProj_le L U) 2
  have hmap : U.map H.subtype = Vᗮ ⊓ H := by
    change (Vᗮ.comap H.subtype).map H.subtype = _
    rw [map_comap_eq, range_subtype, inf_comm]
  have hdim : finrank ℂ U = finrank ℂ (Vᗮ ⊓ H : Submodule ℂ T) := by
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  have horth := V.finrank_add_finrank_orthogonal
  have hinter := Submodule.finrank_sup_add_finrank_inf_eq Vᗮ H
  have hle : finrank ℂ (Vᗮ ⊔ H : Submodule ℂ T) ≤ finrank ℂ T := Submodule.finrank_le _
  refine ⟨t, ht, ?_⟩
  change (finrank ℂ T : ℝ) - finrank ℂ V ≤ _
  rw [← hdim] at hinter
  rify at horth hinter hle
  linarith

end
end New
