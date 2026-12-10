import AlgebraicDescent

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Finset LinearMap Module
open scoped BigOperators

namespace New
open DoubleCoset Function HasFiniteType
section Delta

variable {G Γ W : Type} [Group G] [Group Γ] {K : Subgroup G}
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace G] [IsTopologicalGroup G]
  (e : Γ →* G) (ρ : Representation ℂ Γ W) (χ : K →* ℂ)
  [Fact (χ =ᶠ[nhds 1] 1)] [HasFiniteType e.range K] [Fact (Injective e)]

/-- At the diagonal representative, the delta form of an actual value
equals the original value multiplied by the stabilizer cardinal. -/
theorem rpd_delta_at_own_value (φ : levelSpace (smoothFormRep e ρ) K χ) (x : G) :
    (deltaForm e ρ χ x (φ.val.val x)).val.val x =
      Nat.card (classAut e.range K x) • φ.val.val x := by
  classical
  rw [deltaForm_apply]
  have hterm (γ : Γ) (hγ : γ ∈ transporter K e x x) :
      (if h : x⁻¹ * e γ * x ∈ K then
        χ ⟨x⁻¹ * e γ * x, h⟩ • ρ γ⁻¹ (φ.val.val x) else 0) = φ.val.val x := by
    have hk := mem_transporter.mp hγ
    rw [dite_eq_left hk]
    have h := levelSpace_smoothFormRep_apply φ.prop γ⁻¹ x
      (⟨x⁻¹ * e γ * x, hk⟩ : K)
    have h_eq : e γ⁻¹ * x * (x⁻¹ * e γ * x) = x := by rw [map_inv]; group
    rw [h_eq] at h
    exact h.symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_transporter, ite_eq_left rfl]

/-- Every level form is reconstructed by normalized delta forms, with
nontrivial stabilizers included; no free-level assumption. -/
theorem rpd_normalized_delta_reconstruction
    (r : DoubleCosets e.range K → G)
    (hr : ∀ c, DoubleCoset.mk e.range K (r c) = c)
    (φ : levelSpace (smoothFormRep e ρ) K χ) :
    (∑ c : DoubleCosets e.range K,
      (Nat.card (classAut e.range K (r c)) : ℂ)⁻¹ •
        deltaForm e ρ χ (r c) (φ.val.val (r c))) = φ := by
  classical
  apply levelSpace_ext_doubleCosets hr
  intro d
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply]
  rw [Fintype.sum_eq_single d]
  · rw [rpd_delta_at_own_value, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hcard : (Nat.card (classAut e.range K (r d)) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩ : Nat.card (classAut e.range K (r d)) ≠ 0)
    rw [inv_mul_cancel₀ hcard, one_smul]
  · intro c hc
    have hoff : transporter K e (r c) (r d) = ∅ := by
      rw [← card_eq_zero, card_transporter, ite_eq_right (by rwa [hr, hr])]
    rw [deltaForm_apply, hoff, sum_empty, smul_zero]

#print axioms rpd_delta_at_own_value
#print axioms rpd_normalized_delta_reconstruction
end Delta
end New

