import AlgebraicRoot

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Module LinearMap Submodule Finset
open scoped Polynomial TensorProduct
namespace RPD

/-- Descending all embeddings of E into the chosen subfield is sufficient
for the rational standard-space weight matrices to descend. -/
theorem rpd_weightMatrix_descends {E n : Type} [Field E] [New.CMType E]
    [Fintype n] [DecidableEq n]
    (F : IntermediateField ℚ ℂ)
    (hE : ∀ (σ : E →+* ℂ) (a : E), σ a ∈ F)
    (κ : NumberField.InfinitePlace E → ℕ → ℕ)
    (e : NumberField.InfinitePlace E → ℤ)
    (γ : New.U (New.stdSpace E n).J)
    (i j : New.WeylIndex n κ) :
    New.weylRep κ e
      (fun τ : NumberField.InfinitePlace E ↦ Matrix.GeneralLinearGroup.map
        ((New.Φ τ).comp (starRingEnd E)) γ) i j ∈ F := by
  let f (τ : NumberField.InfinitePlace E) : E →+* F :=
    ((New.Φ τ).comp (starRingEnd E)).codRestrict F.toSubring
      (fun x ↦ hE _ x)
  let g (τ : NumberField.InfinitePlace E) : GL n F :=
    Matrix.GeneralLinearGroup.map (f τ) γ
  have hg : (fun τ : NumberField.InfinitePlace E ↦ Matrix.GeneralLinearGroup.map
        ((New.Φ τ).comp (starRingEnd E)) γ) =
      fun τ ↦ Matrix.GeneralLinearGroup.map F.subtype (g τ) := by
    funext τ
    ext a b
    rfl
  rw [hg, New.weylRep_map]
  exact (New.weylRep κ e g i j).property

/-- A scalar-extension model, if constructed, propagates to the actual
characteristic polynomial. No assertion of existence of the model. -/
theorem rpd_charpoly_of_baseChange {F V W : Type} [Field F] [Algebra F ℂ]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (A₀ : End F V) (A : End ℂ W) (e : (ℂ ⊗[F] V) ≃ₗ[ℂ] W)
    (he : e.conj (A₀.baseChange ℂ) = A) :
    A.charpoly = A₀.charpoly.map (algebraMap F ℂ) := by
  rw [← he, LinearEquiv.charpoly_conj, LinearMap.charpoly_baseChange]

/-- Every coefficient after removing the full zero factor still lies in
the original coefficient field. -/
theorem rpd_factor_coeff_mem {F : IntermediateField ℚ ℂ}
    {p Q : ℂ[X]} {d : ℕ}
    (hp : ∀ i, p.coeff i ∈ F) (hf : p = X ^ d * Q) :
    ∀ i, Q.coeff i ∈ F := by
  intro i
  have h := hp (i+d)
  rw [hf, add_comm i d, add_comm d i, coeff_X_pow_mul] at h
  exact h

theorem rpd_normalized_factor_coeff_mem {F : IntermediateField ℚ ℂ}
    {p Q : ℂ[X]} {d : ℕ}
    (hp : ∀ i, p.coeff i ∈ F) (hf : p = X ^ d * Q) :
    ∀ i, (C (Q.eval 0)⁻¹ * Q).coeff i ∈ F := by
  intro i
  rw [coeff_C_mul, ← Polynomial.coeff_zero_eq_eval_zero]
  exact mul_mem (inv_mem (rpd_factor_coeff_mem hp hf 0)) (rpd_factor_coeff_mem hp hf i)

theorem rpd_charpoly_factor_algebraic {F : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ F]
    {p Q : ℂ[X]} {d : ℕ}
    (hp : ∀ i, p.coeff i ∈ F) (hf : p = X ^ d * Q) :
    ∀ i, IsAlgebraic ℚ ((C (Q.eval 0)⁻¹ * Q).coeff i) := by
  intro i
  let a : F := ⟨_, rpd_normalized_factor_coeff_mem hp hf i⟩
  exact (isAlgebraic_algHom_iff F.val F.val.injective).mpr (IsAlgebraic.of_finite ℚ a)

#print axioms rpd_weightMatrix_descends
#print axioms rpd_charpoly_of_baseChange
#print axioms rpd_factor_coeff_mem
#print axioms rpd_normalized_factor_coeff_mem
#print axioms rpd_charpoly_factor_algebraic
end RPD

