import SpectralSaturation
import Compatibility
open Module Finset Submodule LinearMap Real Complex
open scoped InnerProductSpace ComplexOrder
namespace New
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
section
variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]

private lemma eigen_inner (Q : T →ₗ[ℂ] T) (hq : Q.IsSymmetric)
    (j : Fin (finrank ℂ T)) (v : T) :
    ⟪hq.eigenvectorBasis rfl j, Q v⟫_ℂ =
      (hq.eigenvalues rfl j : ℂ) * ⟪hq.eigenvectorBasis rfl j,v⟫_ℂ := by
  rw [← hq _ _, hq.apply_eigenvectorBasis, inner_smul_left]
  simp

private lemma eigen_quad (Q : T →ₗ[ℂ] T) (hq : Q.IsSymmetric) (v : T) :
    (⟪v, Q v⟫_ℂ).re =
      ∑ j : Fin (finrank ℂ T), hq.eigenvalues rfl j *
        ‖⟪hq.eigenvectorBasis rfl j, v⟫_ℂ‖^2 := by
  rw [← (hq.eigenvectorBasis rfl).sum_inner_mul_inner, Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [eigen_inner Q hq]
  have he : (⟪v, hq.eigenvectorBasis rfl j⟫_ℂ *
        ⟪hq.eigenvectorBasis rfl j, v⟫_ℂ).re =
        ‖⟪hq.eigenvectorBasis rfl j, v⟫_ℂ‖^2 := by
    change RCLike.re (⟪v, hq.eigenvectorBasis rfl j⟫_ℂ * ⟪hq.eigenvectorBasis rfl j, v⟫_ℂ) = _
    rw [inner_mul_symm_re_eq_norm (𝕜 := ℂ), norm_mul, ← inner_conj_symm v, RCLike.norm_conj, pow_two]
  rw [mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, he]

private lemma eigen_le_one (Q : T →ₗ[ℂ] T) (hq : Q.IsPositive)
    (h1 : (1-Q).IsPositive) (j : Fin (finrank ℂ T)) :
    hq.isSymmetric.eigenvalues rfl j ≤ 1 := by
  have hh := h1.re_inner_nonneg_right (hq.isSymmetric.eigenvectorBasis rfl j)
  simp only [LinearMap.sub_apply, End.one_eq_id, id_apply, inner_sub_right,
    hq.isSymmetric.apply_eigenvectorBasis, inner_smul_right,
    inner_self_eq_norm_sq_to_K, OrthonormalBasis.norm_eq_one] at hh
  norm_num at hh ⊢
  linarith

private lemma positive_contraction_energy (Q : T →ₗ[ℂ] T) (hq : Q.IsPositive)
    (h1 : (1-Q).IsPositive) (v : T) :
    ‖(1-Q : T →ₗ[ℂ] T) v‖^2 ≤ ‖v‖^2 - (⟪v,Q v⟫_ℂ).re := by
  let e := hq.isSymmetric.eigenvectorBasis rfl
  let c := hq.isSymmetric.eigenvalues rfl
  rw [← e.sum_sq_norm_inner_right ((1-Q : T →ₗ[ℂ] T) v),
    ← e.sum_sq_norm_inner_right v, eigen_quad Q hq.isSymmetric, ← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  have hn := hq.nonneg_eigenvalues rfl j
  have hle := eigen_le_one Q hq h1 j
  have hinner : ⟪e j, (1-Q : T →ₗ[ℂ] T) v⟫_ℂ =
      ((1-c j : ℝ) : ℂ) * ⟪e j,v⟫_ℂ := by
    change ⟪e j, (1-Q : T →ₗ[ℂ] T) v⟫_ℂ = _
    rw [LinearMap.sub_apply,End.one_eq_id,id_apply,inner_sub_right]
    change ⟪e j,v⟫_ℂ - ⟪hq.isSymmetric.eigenvectorBasis rfl j,Q v⟫_ℂ = _
    rw [eigen_inner]
    change _ = _
    push_cast
    ring
  rw [hinner,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hle),mul_pow]
  change (1-c j)^2 * ‖⟪e j,v⟫_ℂ‖^2 ≤ ‖⟪e j,v⟫_ℂ‖^2 - c j * ‖⟪e j,v⟫_ℂ‖^2
  have hs : (1-c j)^2 ≤ 1-c j := by
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hle)]
  linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg ‖⟪e j,v⟫_ℂ‖)]

end
end
end New
