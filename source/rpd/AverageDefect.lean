import Cutoff
open Module Finset Submodule LinearMap Real Complex
open scoped InnerProductSpace ComplexOrder
namespace New
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {S T V Γ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [Group Γ] [Fintype Γ]

private lemma hs_mono_positive (A B : V →ₗ[ℂ] V)
    (ha : A.IsPositive) (hab : (B-A).IsPositive) :
    hilbertSchmidtNorm A ^ 2 ≤ hilbertSchmidtNorm B ^ 2 := by
  let e := ha.isSymmetric.eigenvectorBasis rfl
  let a := ha.isSymmetric.eigenvalues rfl
  rw [hilbertSchmidtNorm_sq_eq_sum e, hilbertSchmidtNorm_sq_eq_sum e]
  apply sum_le_sum
  intro j _
  have hn : 0 ≤ a j := ha.nonneg_eigenvalues rfl j
  have he : A (e j) = (a j : ℂ) • e j := ha.isSymmetric.apply_eigenvectorBasis rfl j
  have h := hab.re_inner_nonneg_right (e j)
  rw [LinearMap.sub_apply, inner_sub_right] at h
  change 0 ≤ (⟪e j, B (e j)⟫_ℂ - ⟪e j, A (e j)⟫_ℂ).re at h
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, OrthonormalBasis.norm_eq_one] at h
  simp at h
  have hle : a j ≤ ‖B (e j)‖ := by
    calc a j ≤ (⟪e j, B (e j)⟫_ℂ).re := by linarith
      _ ≤ ‖⟪e j,B (e j)⟫_ℂ‖ := re_le_norm _
      _ ≤ _ := by simpa using norm_inner_le_norm (e j) (B (e j))
  rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn, OrthonormalBasis.norm_eq_one, mul_one]
  exact pow_le_pow_left₀ hn hle 2

private lemma hs_comp_contract (A : T →ₗ[ℂ] T) (C : T →ₗ[ℂ] V) (hC : ∀ x, ‖C x‖ ≤ ‖x‖) :
    hilbertSchmidtNorm (C ∘ₗ A ∘ₗ C.adjoint) ≤ hilbertSchmidtNorm A := by
  calc _ ≤ hilbertSchmidtNorm (A ∘ₗ C.adjoint) :=
        hilbertSchmidtNorm_le_of_norm_le fun x ↦ hC _
    _ = hilbertSchmidtNorm (C ∘ₗ A.adjoint) := by
      rw [← hilbertSchmidtNorm_adjoint (A ∘ₗ C.adjoint), adjoint_comp, adjoint_adjoint]
    _ ≤ hilbertSchmidtNorm A.adjoint := hilbertSchmidtNorm_le_of_norm_le fun x ↦ hC _
    _ = _ := hilbertSchmidtNorm_adjoint _

/-- F11 covariance estimate: compression is retained in the positive
order. It is not replaced by a false inequality between EKE and K. -/
theorem rpd_average_covariance_bound
    (ρ : Representation ℂ Γ T)
    (hρ : ∀ s x y, inner ℂ (ρ s x) (ρ s y) = inner ℂ x y)
    (P0 : S →ₗ[ℂ] T) (C : T →ₗ[ℂ] V) (hC : ∀ x, ‖C x‖ ≤ ‖x‖)
    (Q : Γ → V →ₗ[ℂ] V) (hp : ∀ s, (Q s).IsPositive)
    (hq : ∀ s, (C ∘ₗ ((ρ s ∘ₗ P0) ∘ₗ (ρ s ∘ₗ P0).adjoint) ∘ₗ C.adjoint - Q s).IsPositive) :
    hilbertSchmidtNorm (∑ s : Γ, Q s)^2 ≤
      Fintype.card Γ * ∑ s : Γ, hilbertSchmidtNorm (P0.adjoint ∘ₗ ρ s ∘ₗ P0)^2 := by
  let K (s : Γ) := (ρ s ∘ₗ P0) ∘ₗ (ρ s ∘ₗ P0).adjoint
  have hsum : (∑ s : Γ, C ∘ₗ K s ∘ₗ C.adjoint) = C ∘ₗ (∑ s : Γ, K s) ∘ₗ C.adjoint := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  have horder : (C ∘ₗ (∑ s : Γ, K s) ∘ₗ C.adjoint - ∑ s : Γ, Q s).IsPositive := by
    rw [← hsum, ← sum_sub_distrib]
    exact LinearMap.isPositive_sum _ fun s _ ↦ hq s
  have hnorm : hilbertSchmidtNorm (∑ s : Γ, K s)^2 =
      Fintype.card Γ * ∑ s : Γ, hilbertSchmidtNorm (P0.adjoint ∘ₗ ρ s ∘ₗ P0)^2 := by
    unfold hilbertSchmidtNorm
    rw [map_sum, norm_sq_eq_re_inner (𝕜 := ℂ), inner_sum_sum_eq_card_mul
      (fun s ↦ ((hilbertSchmidtNorm (P0.adjoint ∘ₗ ρ s ∘ₗ P0)^2 : ℝ) : ℂ))
      (inner_hilbertSchmidtVector_translate hρ P0),
      ← ofReal_sum, ← ofReal_natCast, ← ofReal_mul]
    exact ofReal_re _
  calc _ ≤ hilbertSchmidtNorm (C ∘ₗ (∑ s : Γ, K s) ∘ₗ C.adjoint)^2 :=
      hs_mono_positive _ _ (LinearMap.isPositive_sum _ fun s _ ↦ hp s) horder
    _ ≤ hilbertSchmidtNorm (∑ s : Γ, K s)^2 :=
      pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) (hs_comp_contract _ _ hC) 2
    _ = _ := hnorm

/-- Centering the actual finite mean. The constants are those of F11. -/
theorem rpd_centered_defect
    (Q : Γ → V →ₗ[ℂ] V) (hp : ∀ s, (Q s).IsPositive)
    (X b : ℝ) (hX : 0 < X) (hb : 1000 ≤ b)
    (htr : ∀ s, (1-6/b^4)*X ≤ (LinearMap.trace ℂ V (Q s)).re)
    (hmoment : (finrank ℂ V : ℝ) * hilbertSchmidtNorm (∑ s : Γ, Q s)^2 ≤
      (Fintype.card Γ : ℝ)^2 * ((1+9/b^4)*X^2))
    (hcontract : ∀ s, (1-Q s).IsPositive) :
    let d : ℝ := finrank ℂ V
    0 < d ∧ X ≤ 2*d ∧
    hilbertSchmidtNorm (((Fintype.card Γ : ℂ)⁻¹ • ∑ s : Γ, Q s) -
      ((X/d : ℝ) : ℂ) • (1 : V →ₗ[ℂ] V))^2 ≤ 21*X^2/(b^4*d) := by
  classical
  dsimp only
  let d : ℝ := finrank ℂ V
  let n : ℝ := Fintype.card Γ
  let A : V →ₗ[ℂ] V := ((n : ℂ)⁻¹) • ∑ s : Γ, Q s
  have hn : 0 < n := by
    change (0:ℝ) < Fintype.card Γ
    exact_mod_cast Fintype.card_pos (α:=Γ)
  have hn0 : n ≠ 0 := hn.ne'
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  have ha : A.IsPositive := (LinearMap.isPositive_sum _ fun s _ ↦ hp s).smul_of_nonneg (by positivity)
  have ht : (1-A).IsPositive := by
    have he : (1-A) = ((n:ℂ)⁻¹) • ∑ s : Γ, (1-Q s) := by
      rw [sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
      -- nsmul on the endomorphism space is scalar multiplication
      change 1 - A = ((n:ℂ)⁻¹) • ((Fintype.card Γ : ℂ) • (1 : V →ₗ[ℂ] V) - ∑ s : Γ, Q s)
      rw [smul_sub, smul_smul]
      change _ = ((n:ℂ)⁻¹ * (n:ℂ)) • _ - _
      rw [inv_mul_cancel₀ hnC, one_smul]
    rw [he]
    exact (LinearMap.isPositive_sum _ fun s _ ↦ hcontract s).smul_of_nonneg (by positivity)
  have htrace : (1-6/b^4)*X ≤ (LinearMap.trace ℂ V A).re := by
    have hs : ∑ s : Γ, (1-6/b^4)*X ≤ ∑ s : Γ, (LinearMap.trace ℂ V (Q s)).re :=
      sum_le_sum fun s _ ↦ htr s
    rw [sum_const,card_univ,nsmul_eq_mul] at hs
    have he : (LinearMap.trace ℂ V A).re = n⁻¹ * ∑ s : Γ, (LinearMap.trace ℂ V (Q s)).re := by
      change (LinearMap.trace ℂ V (((n:ℂ)⁻¹) • ∑ s : Γ, Q s)).re = _
      rw [map_smul,map_sum,smul_eq_mul, ← ofReal_inv, Complex.mul_re, ofReal_re, ofReal_im,zero_mul,sub_zero,Complex.re_sum]
    rw [he, ← div_eq_inv_mul]
    exact (le_div_iff₀ hn).2 (by simpa [n,mul_comm] using hs)
  have htracele : (LinearMap.trace ℂ V A).re ≤ d := by
    have hh := ht.trace_nonneg
    rw [map_sub, trace_one] at hh
    -- complex order implies the real part inequality
    have hh' := Complex.nonneg_iff.mp hh
    rw [Complex.sub_re,Complex.natCast_re] at hh'
    exact sub_nonneg.mp hh'.1
  have hb4 : 12 ≤ b^4 := by nlinarith [sq_nonneg (b^2), show 1000000 ≤ b^2 by nlinarith]
  have hhalf : (1/2:ℝ) ≤ 1-6/b^4 := by
    have hh : 6/b^4 ≤ (1/2:ℝ) :=
      (div_le_iff₀ (by positivity : 0 < b^4)).2 (by linarith)
    linarith
  have hXd : X ≤ 2*d := by
    linarith [mul_le_mul_of_nonneg_right hhalf hX.le]
  have hd : 0 < d := by linarith
  have hnorm : hilbertSchmidtNorm A ^ 2 ≤ (1+9/b^4)*X^2/d := by
    have he : hilbertSchmidtNorm A ^ 2 = hilbertSchmidtNorm (∑ s : Γ, Q s)^2 / n^2 := by
      unfold hilbertSchmidtNorm
      change ‖hilbertSchmidtVector (((n:ℂ)⁻¹) • ∑ s : Γ,Q s)‖^2 = _
      rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,mul_pow,inv_pow,div_eq_inv_mul]
    rw [he]
    apply (div_le_div_iff₀ (by positivity : 0 < n^2) hd).2
    simpa [d,n,mul_comm,mul_left_comm,mul_assoc] using hmoment
  have hcenter : hilbertSchmidtNorm (A-((X/d:ℝ):ℂ) • (1:V →ₗ[ℂ] V))^2 =
      hilbertSchmidtNorm A^2 - 2*(X/d)*(LinearMap.trace ℂ V A).re + (X/d)^2*d := by
    let e := ha.isSymmetric.eigenvectorBasis rfl
    let a := ha.isSymmetric.eigenvalues rfl
    have htr_eq : (LinearMap.trace ℂ V A).re = ∑ j : Fin (finrank ℂ V), a j :=
      ha.isSymmetric.re_trace_eq_sum_eigenvalues rfl
    rw [htr_eq, hilbertSchmidtNorm_sq_eq_sum e, hilbertSchmidtNorm_sq_eq_sum e]
    have he (j : Fin (finrank ℂ V)) : A (e j) = (a j : ℂ) • e j :=
      ha.isSymmetric.apply_eigenvectorBasis rfl j
    have hleft (j : Fin (finrank ℂ V)) :
      ‖(A-((X/d:ℝ):ℂ) • (1:V →ₗ[ℂ] V)) (e j)‖^2 = (a j-X/d)^2 := by
      change ‖A (e j) - ((X/d:ℝ):ℂ) • e j‖^2 = _
      rw [he,← sub_smul,norm_smul,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,OrthonormalBasis.norm_eq_one,mul_one,sq_abs]
    have hright (j : Fin (finrank ℂ V)) : ‖A (e j)‖^2 = (a j)^2 := by
      rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,OrthonormalBasis.norm_eq_one,mul_one,sq_abs]
    simp_rw [hleft,hright,sub_sq]
    rw [sum_add_distrib,sum_sub_distrib]
    have heq : ∑ j : Fin (finrank ℂ V), 2 * a j * (X/d) = (2*(X/d))*∑ j, a j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    rw [heq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change _ = _ - _ + (X/d)^2*d
    ring
  refine ⟨hd,hXd,?_⟩
  change hilbertSchmidtNorm (A-((X/d:ℝ):ℂ) • (1:V →ₗ[ℂ] V))^2 ≤ 21*X^2/(b^4*d)
  rw [hcenter]
  calc _ ≤ (1+9/b^4)*X^2/d - 2*(X/d)*((1-6/b^4)*X) + (X/d)^2*d := by gcongr
    _ = _ := by field_simp; ring

end
end New
