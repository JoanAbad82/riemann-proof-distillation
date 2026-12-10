import FrameSelection
import Lean
open Module Finset Submodule LinearMap Real Complex
open scoped InnerProductSpace ComplexOrder
namespace New
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

-- Reference the already-compiled private proofs without recompiling FrameSelection.
local macro "f13quad" : term =>
  pure (Lean.mkIdent (Lean.Name.str (Lean.Name.str (Lean.Name.num (Lean.Name.str (Lean.Name.str .anonymous "_private") "FrameSelection") 0) "New") "eigen_quad"))
local macro "f13energy" : term =>
  pure (Lean.mkIdent (Lean.Name.str (Lean.Name.str (Lean.Name.num (Lean.Name.str (Lean.Name.str .anonymous "_private") "FrameSelection") 0) "New") "positive_contraction_energy"))

variable {T Γ : Type} [NormedAddCommGroup T] [InnerProductSpace ℂ T]
  [FiniteDimensional ℂ T] [Fintype Γ] [Nonempty Γ]

/-- F11 cutoff step for the mean of positive contractions; Qbar is
the actual average. W contains the ranges of the corresponding Q_s. -/
theorem rpd_cutoff_selection
    (Q : Γ → T →ₗ[ℂ] T) (W : Γ → Submodule ℂ T)
    (hp : ∀ s, (Q s).IsPositive) (hc : ∀ s, (1-Q s).IsPositive)
    (hw : ∀ s, (Q s).range ≤ W s)
    (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ/2 ≤ 1) (δ : ℝ)
    (hdefect : hilbertSchmidtNorm
      (((Fintype.card Γ : ℂ)⁻¹ • ∑ s : Γ, Q s) - (μ : ℂ) • (1 : T →ₗ[ℂ] T))^2 ≤ δ)
    (l : ℕ) :
    ∃ t : Finset Γ, #t ≤ l ∧
      (finrank ℂ T : ℝ) - finrank ℂ ↥(⨆ s ∈ t, W s) ≤
        δ / (μ/2)^2 + (1-μ/2)^l * finrank ℂ T := by
  classical
  let c : ℂ := (Fintype.card Γ : ℂ)⁻¹
  let A : T →ₗ[ℂ] T := c • ∑ s : Γ, Q s
  have hc0 : 0 ≤ c := by
    change 0 ≤ ((Fintype.card Γ : ℂ)⁻¹)
    positivity
  have ha : A.IsPositive := (LinearMap.isPositive_sum _ fun s _ ↦ hp s).smul_of_nonneg hc0
  let e := ha.isSymmetric.eigenvectorBasis rfl
  let a := ha.isSymmetric.eigenvalues rfl
  let J := univ.filter (fun j : Fin (finrank ℂ T) ↦ μ/2 ≤ a j)
  let H : Submodule ℂ T := span ℂ (↑(J.image e) : Set T)
  let eh := OrthonormalBasis.span e.orthonormal J
  have hdim : finrank ℂ H = #J := by
    change finrank ℂ ↥(span ℂ (↑(J.image e) : Set T)) = _
    rw [Module.finrank_eq_card_basis eh.toBasis, Fintype.card_coe]
  have hsum : ∑ j : Fin (finrank ℂ T), (a j - μ)^2 ≤ δ := by
    refine le_trans ?_ hdefect
    change _ ≤ hilbertSchmidtNorm (A - (μ : ℂ) • (1 : T →ₗ[ℂ] T))^2
    rw [hilbertSchmidtNorm_sq_eq_sum e]
    apply sum_le_sum
    intro j _
    have hj : A (e j) = (a j : ℂ) • e j :=
      ha.isSymmetric.apply_eigenvectorBasis rfl j
    change (a j-μ)^2 ≤ ‖A (e j) - (μ:ℂ) • e j‖^2
    rw [hj, ← sub_smul,
      norm_smul, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, OrthonormalBasis.norm_eq_one,
      mul_one, sq_abs]
  have hbad : (finrank ℂ T : ℝ) - finrank ℂ H ≤ δ / (μ/2)^2 := by
    have hsum' : ∑ j ∈ univ.filter (fun j : Fin (finrank ℂ T) ↦ ¬ μ/2 ≤ a j), (μ/2)^2 ≤ δ := by
      refine le_trans (sum_le_sum fun j hj ↦ ?_) (le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)) hsum)
      have hh := (mem_filter.mp hj).2
      have hh' : μ/2 ≤ μ-a j := by linarith
      nlinarith [mul_nonneg (show 0 ≤ μ/2 by positivity) (show 0 ≤ μ-a j-μ/2 by linarith)]
    rw [sum_const, nsmul_eq_mul] at hsum'
    have hcard : #(univ.filter (fun j : Fin (finrank ℂ T) ↦ ¬ μ/2 ≤ a j)) + #J = finrank ℂ T := by
      simpa [J, add_comm] using (Finset.card_filter_add_card_filter_not (s:= (univ : Finset (Fin (finrank ℂ T)))) (p:=fun j ↦ μ/2 ≤ a j))
    rw [hdim]
    apply (le_div_iff₀ (by positivity : 0 < (μ/2)^2)).2
    have heq : ((#(univ.filter (fun j : Fin (finrank ℂ T) ↦ ¬ μ/2 ≤ a j)) : ℕ) : ℝ) =
      (finrank ℂ T : ℝ) - #J := by
      have hh : ((#(univ.filter (fun j : Fin (finrank ℂ T) ↦ ¬ μ/2 ≤ a j)) : ℕ) : ℝ) + (#J : ℝ) = finrank ℂ T := by exact_mod_cast hcard
      linarith
    rw [← heq]
    exact hsum'
  have henergy (v : H) : μ/2 * ‖v‖^2 ≤ (⟪(v:T), A (v:T)⟫_ℂ).re := by
    change μ/2 * ‖(v:T)‖^2 ≤ _
    rw [f13quad A ha.isSymmetric, ← e.sum_sq_norm_inner_right (v:T), mul_sum]
    apply sum_le_sum
    intro j _
    by_cases hj : μ/2 ≤ a j
    · exact mul_le_mul_of_nonneg_right hj (sq_nonneg _)
    · have horth : ⟪e j, (v:T)⟫_ℂ = 0 := by
        have hm : (v:T) ∈ (LinearMap.ker (innerSL ℂ (e j) : T →ₗ[ℂ] ℂ)) := by
          refine (show H ≤ _ from ?_) v.prop
          apply span_le.mpr
          intro y hy
          obtain ⟨k,hk,rfl⟩ := mem_image.mp (show y ∈ J.image e from hy)
          change ⟪e j,e k⟫_ℂ = 0
          apply e.inner_eq_zero
          intro he
          subst k
          exact hj (Finset.mem_filter.mp (show j ∈ univ.filter (fun k ↦ μ/2 ≤ a k) from hk)).2
        exact hm
      change μ/2 * ‖⟪e j,(v:T)⟫_ℂ‖^2 ≤ a j * ‖⟪e j,(v:T)⟫_ℂ‖^2
      simp [horth]
  let M (s : Γ) : H →ₗ[ℂ] H := H.orthogonalProjectionOnto.toLinearMap ∘ₗ (1-Q s) ∘ₗ H.subtype
  have hmean (v : H) : ∑ s : Γ, ‖M s v‖^2 ≤ Fintype.card Γ * ((1-μ/2)*‖v‖^2) := by
    have hbound (s : Γ) : ‖M s v‖^2 ≤ ‖v‖^2 - (⟪(v:T), Q s (v:T)⟫_ℂ).re := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (H.norm_orthogonalProjectionOnto_apply_le ((1-Q s) (v:T))) 2).trans ?_
      exact f13energy (Q s) (hp s) (hc s) (v:T)
    have hcard : (0:ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
    have hA : (⟪(v:T), A (v:T)⟫_ℂ).re =
        (Fintype.card Γ : ℝ)⁻¹ * ∑ s : Γ, (⟪(v:T), Q s (v:T)⟫_ℂ).re := by
      change (⟪(v:T), (c • ∑ s : Γ, Q s) (v:T)⟫_ℂ).re = _
      simp [c, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum,
        Complex.mul_re, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    calc _ ≤ ∑ s : Γ, (‖v‖^2 - (⟪(v:T), Q s (v:T)⟫_ℂ).re) := sum_le_sum fun s _ ↦ hbound s
      _ = Fintype.card Γ * ‖v‖^2 - ∑ s : Γ, (⟪(v:T), Q s (v:T)⟫_ℂ).re := by
        rw [sum_sub_distrib, sum_const, card_univ,nsmul_eq_mul]
      _ ≤ _ := by
        have hh := henergy v
        rw [hA, ← div_eq_inv_mul] at hh
        have hh' := (le_div_iff₀ hcard).mp hh
        nlinarith
  have hfix (s : Γ) (v : H) (hv : (v:T) ∈ (W s)ᗮ) : M s v = v := by
    have hq : (v:T) ∈ (Q s).adjoint.ker := by
      rw [← LinearMap.orthogonal_range]
      exact Submodule.orthogonal_le (hw s) hv
    rw [(hp s).adjoint_eq] at hq
    have hz : Q s (v:T) = 0 := hq
    change H.orthogonalProjectionOnto ((1-Q s) (v:T)) = v
    rw [LinearMap.sub_apply, End.one_eq_id, id_apply, hz, sub_zero]
    exact H.orthogonalProjectionOnto_mem_subspace_eq_self v
  obtain ⟨t, ht, hcodim⟩ := rpd_product_selection H W M (μ/2) (by positivity) hμ1 hmean hfix l
  refine ⟨t,ht,hcodim.trans ?_⟩
  have hle : (finrank ℂ H : ℝ) ≤ finrank ℂ T := by exact_mod_cast H.finrank_le
  exact add_le_add hbad (mul_le_mul_of_nonneg_left hle (pow_nonneg (sub_nonneg.mpr hμ1) _))
end
end New
