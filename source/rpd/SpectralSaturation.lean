import DirectProduct
open Module Finset Submodule LinearMap Real Complex
open scoped InnerProductSpace ComplexOrder
namespace New
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {I : Type} [Fintype I]

private def diagOp (b : OrthonormalBasis I ℂ E) (f : I → ℝ) : E →ₗ[ℂ] E :=
  b.toBasis.constr ℂ (fun j ↦ (f j : ℂ) • b j)

private lemma diagOp_apply (b : OrthonormalBasis I ℂ E) (f : I → ℝ) (j : I) :
    diagOp b f (b j) = (f j : ℂ) • b j := by
  exact b.toBasis.constr_basis ℂ (fun j ↦ (f j : ℂ) • b j) j

private lemma diagOp_positive (b : OrthonormalBasis I ℂ E) (f : I → ℝ)
    (hf : ∀ j, 0 ≤ f j) : (diagOp b f).IsPositive := by
  classical
  rw [← LinearMap.posSemidef_toMatrix_iff b]
  have hm : (diagOp b f).toMatrix b.toBasis b.toBasis = Matrix.diagonal (fun j ↦ (f j : ℂ)) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.toBasis.repr (diagOp b f (b j)) i = _
    rw [diagOp_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply, inner_smul_right,
      b.inner_eq_ite, Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [h,eq_comm]
  rw [hm, Matrix.posSemidef_diagonal_iff]
  exact fun j ↦ by exact_mod_cast hf j

private lemma diagOp_sub (b : OrthonormalBasis I ℂ E) (f g : I → ℝ) :
    diagOp b f - diagOp b g = diagOp b (fun j ↦ f j - g j) := by
  apply b.toBasis.ext
  intro j
  simp [diagOp_apply, sub_smul]

private lemma diagOp_one (b : OrthonormalBasis I ℂ E) :
    diagOp b (fun _ ↦ 1) = 1 := by
  apply b.toBasis.ext
  intro j
  simp [diagOp_apply, End.one_eq_id]

/-- F11 saturation with an equivalent trace argument using the low target
eigenspace. The trace bound is obtained without matching nonzero spectra
of rectangular products. -/
theorem rpd_spectral_saturation
    {S T : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    (B : S →ₗ[ℂ] T) (R : Submodule ℂ S) (η : ℝ)
    (hnear : ∀ U : Submodule ℂ S, U ≤ R →
      (finrank ℂ U : ℝ) - η ≤ hilbertSchmidtNorm (B ∘ₗ orthoProj U)^2) :
    ∃ Q : T →ₗ[ℂ] T, Q.IsPositive ∧ (1-Q).IsPositive ∧
      (B ∘ₗ B.adjoint - Q).IsPositive ∧ Q.range ≤ B.range ∧
      (finrank ℂ R : ℝ) - η ≤ (LinearMap.trace ℂ T Q).re := by
  classical
  let C := B ∘ₗ B.adjoint
  have hc : C.IsPositive := LinearMap.isPositive_self_comp_adjoint B
  let e := hc.isSymmetric.eigenvectorBasis rfl
  let c := hc.isSymmetric.eigenvalues rfl
  have hce (j : Fin (finrank ℂ T)) : C (e j) = (c j : ℂ) • e j :=
    hc.isSymmetric.apply_eigenvectorBasis rfl j
  have hcn (j : Fin (finrank ℂ T)) : 0 ≤ c j := hc.nonneg_eigenvalues rfl j
  set Q := diagOp e (fun j ↦ min (c j) 1)
  have heq : C = diagOp e c := by
    apply e.toBasis.ext
    intro j
    change C (e j) = diagOp e c (e j)
    rw [diagOp_apply]
    exact hce j
  refine ⟨Q, diagOp_positive e _ (fun j ↦ le_min (hcn j) zero_le_one), ?_, ?_, ?_, ?_⟩
  · change (1-diagOp e (fun j ↦ min (c j) 1)).IsPositive
    rw [← diagOp_one e, diagOp_sub]
    exact diagOp_positive e _ fun j ↦ sub_nonneg.mpr (min_le_right _ _)
  · change (C-diagOp e (fun j ↦ min (c j) 1)).IsPositive
    rw [heq, diagOp_sub]
    exact diagOp_positive e _ fun j ↦ sub_nonneg.mpr (min_le_left _ _)
  · intro y hy
    obtain ⟨x, rfl⟩ := hy
    rw [← e.sum_repr x, map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    change _ • diagOp e (fun j ↦ min (c j) 1) (e j) ∈ _
    rw [diagOp_apply]
    apply Submodule.smul_mem
    by_cases hz : c j = 0
    · rw [hz, min_eq_left zero_le_one, ofReal_zero, zero_smul]
      exact B.range.zero_mem
    · apply Submodule.smul_mem
      have hmem : C (e j) ∈ B.range := ⟨B.adjoint (e j), rfl⟩
      rw [hce] at hmem
      exact (B.range.smul_mem_iff (by exact_mod_cast hz)).mp hmem
  · let D := diagOp e (fun j ↦ if 1 < c j then 1 else 0)
    let L := diagOp e (fun j ↦ if 1 < c j then 0 else 1)
    let hi := univ.filter (fun j ↦ 1 < c j)
    set H : Submodule ℂ T := span ℂ (e '' (hi : Set (Fin (finrank ℂ T))))
    have hD (j : Fin (finrank ℂ T)) : D (e j) = ((if 1 < c j then 1 else 0 : ℝ) : ℂ) • e j :=
      diagOp_apply _ _ _
    have hL (j : Fin (finrank ℂ T)) : L (e j) = ((if 1 < c j then 0 else 1 : ℝ) : ℂ) • e j :=
      diagOp_apply _ _ _
    have hDL : D + L = 1 := by
      apply e.toBasis.ext
      intro j
      change (D + L) (e j) = (1 : T →ₗ[ℂ] T) (e j)
      simp only [LinearMap.add_apply, hD, hL, End.one_eq_id, id_apply]
      split_ifs <;> simp
    have hLs : L.adjoint = L :=
      (diagOp_positive e _ (fun j ↦ by split_ifs <;> norm_num)).adjoint_eq
    have hL2 : L ∘ₗ L = L := by
      apply e.toBasis.ext
      intro j
      change (L ∘ₗ L) (e j) = L (e j)
      simp only [comp_apply, hL, map_smul]
      split_ifs <;> simp
    have hDr : D.range ≤ H := by
      rintro y ⟨x,rfl⟩
      rw [← e.sum_repr x, map_sum]
      apply Submodule.sum_mem
      intro j _
      rw [map_smul,hD]
      apply Submodule.smul_mem
      by_cases hj : 1 < c j
      · simp only [hj, ite_true, ofReal_one, one_smul]
        exact subset_span ⟨j, by simp [hi,hj], rfl⟩
      · simp [hj]
    have hH : finrank ℂ H ≤ #hi := by
      have hH_eq : H = span ℂ (↑(hi.image e) : Set T) := by
        change span ℂ (e '' (hi : Set (Fin (finrank ℂ T)))) = _
        rw [Finset.coe_image]
      rw [hH_eq, Module.finrank_eq_card_basis (OrthonormalBasis.span e.orthonormal hi).toBasis, Fintype.card_coe]
    let F : R →ₗ[ℂ] T := D ∘ₗ B ∘ₗ R.subtype
    set U : Submodule ℂ S := F.ker.map R.subtype
    have hUR : U ≤ R := by
      rintro x ⟨z,_,rfl⟩
      exact z.prop
    have hF : F.range ≤ D.range := by
      rintro y ⟨z,rfl⟩
      exact ⟨B z, rfl⟩
    have hUdim : finrank ℂ R ≤ finrank ℂ U + #hi := by
      change finrank ℂ R ≤ finrank ℂ ↥(F.ker.map R.subtype) + #hi
      rw [Submodule.finrank_map_subtype_eq, ← F.finrank_range_add_finrank_ker]
      exact Nat.add_le_add_right ((Submodule.finrank_mono (hF.trans hDr)).trans hH) _ |>.trans_eq (Nat.add_comm _ _)
    have hUzero (x : U) : D (B (x:S)) = 0 := by
      obtain ⟨z,hz,hz'⟩ := x.prop
      rw [← hz']
      exact hz
    have hcomp : B ∘ₗ orthoProj U = (L ∘ₗ B) ∘ₗ orthoProj U := by
      apply LinearMap.ext
      intro x
      simp only [comp_apply]
      have h := hUzero ⟨orthoProj U x, U.starProjection_apply_mem x⟩
      have hsum := LinearMap.congr_fun hDL (B (orthoProj U x))
      simp only [LinearMap.add_apply, End.one_eq_id, id_apply] at hsum
      change D (B (orthoProj U x)) = 0 at h
      rw [h,zero_add] at hsum
      exact hsum.symm
    have hbound : (finrank ℂ U : ℝ) - η ≤ hilbertSchmidtNorm (L ∘ₗ B)^2 := by
      refine (hnear U hUR).trans ?_
      rw [hcomp]
      exact pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_comp_orthoProj_le _ _) 2
    have hQ : Q = D + L ∘ₗ C := by
      apply e.toBasis.ext
      intro j
      change Q (e j) = (D + L ∘ₗ C) (e j)
      simp only [Q, diagOp_apply, LinearMap.add_apply, comp_apply, hce, map_smul, hD, hL]
      by_cases hj : 1 < c j
      · simp [hj, min_eq_right hj.le]
      · simp [hj, min_eq_left (le_of_not_gt hj)]
    have htrD : (LinearMap.trace ℂ T D).re = #hi := by
      rw [trace_eq_sum_inner _ e, Complex.re_sum]
      simp only [hD, inner_smul_right, inner_self_eq_norm_sq_to_K, OrthonormalBasis.norm_eq_one,
        one_pow, ofReal_one, mul_one, ofReal_re]
      simp [hi, sum_boole]
    have htrL : (LinearMap.trace ℂ T (L ∘ₗ C)).re = hilbertSchmidtNorm (L ∘ₗ B)^2 := by
      have hh := hilbertSchmidtNorm_sq_eq_trace ((L ∘ₗ B).adjoint)
      rw [adjoint_adjoint] at hh
      have hh2 : (L ∘ₗ B) ∘ₗ (L ∘ₗ B).adjoint = (L ∘ₗ C) ∘ₗ L := by
        simp [adjoint_comp, hLs, C, comp_assoc]
      rw [hh2, trace_comp_comm', ← comp_assoc, hL2] at hh
      have hr := congrArg Complex.re hh
      rw [ofReal_re, hilbertSchmidtNorm_adjoint] at hr
      exact hr.symm
    rw [hQ,map_add,Complex.add_re,htrD,htrL]
    rify at hUdim
    linarith
end
end New
