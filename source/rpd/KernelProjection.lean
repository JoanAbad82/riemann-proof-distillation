import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

set_option autoImplicit false
set_option warningAsError true

open Polynomial Module
open scoped Polynomial

namespace RPD

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

noncomputable def kernelPoly (A : End K V) (Q : K[X]) : End K V :=
  (Q.eval 0)⁻¹ • aeval A Q

theorem aeval_commutes (A : End K V) (Q : K[X]) :
    aeval A Q * A = A * aeval A Q := by
  calc
    aeval A Q * A = aeval A (Q * X) := by simp
    _ = aeval A (X * Q) := by rw [mul_comm]
    _ = A * aeval A Q := by simp

theorem pow_zero_implies_apply_zero (A : End K V)
    (hsep : ∀ x : V, A (A x) = 0 → A x = 0) (n : ℕ) (x : V)
    (hx : (A ^ n) x = 0) : A x = 0 := by
  induction n generalizing x with
  | zero =>
    have hx' : x = 0 := by simpa using hx
    simp [hx']
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply] at hx
    exact hsep x (ih (A x) hx)

theorem kernelPoly_on_ker (A : End K V) (Q : K[X])
    (hq : Q.eval 0 ≠ 0) (z : V) (hz : A z = 0) :
    kernelPoly A Q z = z := by
  have he := Module.End.aeval_apply_of_mem_apply_eq_smul
    (p := Q) (μ := (0 : K)) (show A z = (0 : K) • z by simpa using hz)
  simp [kernelPoly, he, smul_smul, hq]

theorem kernelPoly_on_range [FiniteDimensional K V] (A : End K V) (Q : K[X])
    (d : ℕ) (hfactor : A.charpoly = X ^ d * Q)
    (hsep : ∀ x : V, A (A x) = 0 → A x = 0) (v : V) :
    kernelPoly A Q (A v) = 0 := by
  have hc : A ^ d * aeval A Q = 0 := by
    have h := A.aeval_self_charpoly
    rw [hfactor, map_mul, map_pow, aeval_X] at h
    exact h
  have hx : (A ^ d) (aeval A Q v) = 0 := by
    change (A ^ d * aeval A Q) v = 0
    rw [hc]
    rfl
  have hqv : A (aeval A Q v) = 0 := pow_zero_implies_apply_zero A hsep d _ hx
  have hcomm : aeval A Q (A v) = A (aeval A Q v) :=
    congrArg (fun B : End K V => B v) (aeval_commutes A Q)
  simp [kernelPoly, hcomm, hqv]

theorem kernelPoly_image [FiniteDimensional K V] (A : End K V) (Q : K[X])
    (d : ℕ) (hfactor : A.charpoly = X ^ d * Q)
    (hsep : ∀ x : V, A (A x) = 0 → A x = 0) (v : V) :
    A (kernelPoly A Q v) = 0 := by
  have hc : A ^ d * aeval A Q = 0 := by
    have h := A.aeval_self_charpoly
    rw [hfactor, map_mul, map_pow, aeval_X] at h
    exact h
  have hx : (A ^ d) (aeval A Q v) = 0 := by
    change (A ^ d * aeval A Q) v = 0
    rw [hc]
    rfl
  have hqv := pow_zero_implies_apply_zero A hsep d _ hx
  simp [kernelPoly, hqv]

theorem tested_decomposition_identity [FiniteDimensional K V] (A P : End K V)
    (Q : K[X]) (d : ℕ) (hfactor : A.charpoly = X ^ d * Q)
    (hq : Q.eval 0 ≠ 0)
    (hsep : ∀ x : V, A (A x) = 0 → A x = 0)
    (hcomm : ∀ v : V, P (A v) = A (P v))
    (y z k v : V) (hy : y = z + (k + A v))
    (hz : A z = 0) (hpz : P z = z) (hpk : P k = 0) :
    kernelPoly A Q (P y) = z := by
  have hpy : P y = z + A (P v) := by
    rw [hy, map_add, hpz, map_add, hpk, zero_add, hcomm]
  rw [hpy, map_add, kernelPoly_on_ker A Q hq z hz,
    kernelPoly_on_range A Q d hfactor hsep (P v), add_zero]

#print axioms aeval_commutes
#print axioms pow_zero_implies_apply_zero
#print axioms kernelPoly_on_ker
#print axioms kernelPoly_on_range
#print axioms kernelPoly_image
#print axioms tested_decomposition_identity

end RPD

namespace RPD

open Polynomial Module
open scoped Polynomial InnerProductSpace

theorem charpoly_factor_exists {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (A : End K V) :
    ∃ (d : ℕ) (Q : K[X]), A.charpoly = X ^ d * Q ∧ Q.eval 0 ≠ 0 := by
  let d := A.charpoly.natTrailingDegree
  have hd : X ^ d ∣ A.charpoly := X_pow_dvd_iff.mpr
    (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h)
  obtain ⟨Q, hQ⟩ := hd
  refine ⟨d, Q, hQ, ?_⟩
  have hn : A.charpoly.coeff d ≠ 0 :=
    coeff_natTrailingDegree_ne_zero.mpr A.charpoly_monic.ne_zero
  have hc : A.charpoly.coeff d = Q.coeff 0 := by
    rw [hQ]
    simpa only [zero_add] using coeff_X_pow_mul Q d 0
  rw [← coeff_zero_eq_eval_zero, ← hc]
  exact hn

section Inner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem separated_of_orthogonal_range (A : End ℂ V)
    (horth : ∀ z : V, A z = 0 → ∀ v : V, inner ℂ (A v) z = 0) :
    ∀ x : V, A (A x) = 0 → A x = 0 := by
  intro x hx
  exact inner_self_eq_zero.mp (horth (A x) hx x)

omit [FiniteDimensional ℂ V] in
theorem sub_kernelPoly_in_range (A : End ℂ V) (Q : ℂ[X])
    (hq : Q.eval 0 ≠ 0) (y : V) :
    y - kernelPoly A Q y ∈ A.range := by
  have hd : X ∣ Q - C (Q.eval 0) := by
    apply X_dvd_iff.mpr
    simp [coeff_zero_eq_eval_zero]
  obtain ⟨R, hR⟩ := hd
  have he : aeval A Q - algebraMap ℂ (End ℂ V) (Q.eval 0) =
      A * aeval A R := by
    simpa only [map_sub, aeval_C, map_mul, aeval_X] using congrArg (aeval A) hR
  have hv : aeval A Q y - Q.eval 0 • y = A (aeval A R y) := by
    simpa only [LinearMap.sub_apply, Module.algebraMap_end_apply, Module.End.mul_apply] using
      congrArg (fun B : End ℂ V => B y) he
  refine ⟨-((Q.eval 0)⁻¹ • aeval A R y), ?_⟩
  rw [map_neg, map_smul, ← hv, smul_sub, smul_smul, inv_mul_cancel₀ hq, one_smul,
    neg_sub]
  rfl

theorem kernelPoly_eq_starProjection (A : End ℂ V) (Q : ℂ[X])
    (d : ℕ) (hfactor : A.charpoly = X ^ d * Q) (hq : Q.eval 0 ≠ 0)
    (horth : ∀ z : V, A z = 0 → ∀ v : V, inner ℂ (A v) z = 0)
    (y : V) :
    A.ker.starProjection y = kernelPoly A Q y := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact kernelPoly_image A Q d hfactor (separated_of_orthogonal_range A horth) y
  · intro w hw
    obtain ⟨v, hv⟩ := sub_kernelPoly_in_range A Q hq y
    rw [← hv]
    exact horth w hw v

theorem tested_starProjection (A P : End ℂ V) (Q : ℂ[X])
    (d : ℕ) (hfactor : A.charpoly = X ^ d * Q) (hq : Q.eval 0 ≠ 0)
    (horth : ∀ z : V, A z = 0 → ∀ v : V, inner ℂ (A v) z = 0)
    (hcomm : ∀ v : V, P (A v) = A (P v))
    (hP : ∀ k w : V, P k = 0 → P w = w → inner ℂ k w = 0)
    (Z : Submodule ℂ V) (hZ : ∀ w ∈ Z, A w = 0 ∧ P w = w)
    (y : V) (hy : y ∈ Z ⊔ (P.ker ⊔ A.range)) :
    Z.starProjection y = kernelPoly A Q (P y) := by
  obtain ⟨z, hz, x, hx, hsum⟩ := Submodule.mem_sup.mp hy
  obtain ⟨k, hk, m, ⟨v, rfl⟩, hkm⟩ := Submodule.mem_sup.mp hx
  have hdecomp : y = z + (k + A v) := by rw [hkm]; exact hsum.symm
  have hp : Z.starProjection y = z := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hz
    intro w hw
    rw [hdecomp, add_sub_cancel_left, inner_add_left,
      hP k w hk (hZ w hw).2, horth w (hZ w hw).1 v, add_zero]
  rw [hp, tested_decomposition_identity A P Q d hfactor hq
    (separated_of_orthogonal_range A horth) hcomm y z k v hdecomp
    (hZ z hz).1 (hZ z hz).2 hk]

#print axioms charpoly_factor_exists
#print axioms separated_of_orthogonal_range
#print axioms sub_kernelPoly_in_range
#print axioms kernelPoly_eq_starProjection
#print axioms tested_starProjection

end Inner
end RPD

namespace RPD

open Polynomial Module
open scoped Polynomial InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

theorem tested_starProjection_of_idempotent (A P : End ℂ V) (Q : ℂ[X])
    (d : ℕ) (hfactor : A.charpoly = X ^ d * Q) (hq : Q.eval 0 ≠ 0)
    (horth : ∀ z : V, A z = 0 → ∀ v : V, inner ℂ (A v) z = 0)
    (hcomm : ∀ v : V, P (A v) = A (P v))
    (hPidem : ∀ v : V, P (P v) = P v)
    (hPsymm : P.IsSymmetric)
    (Z : Submodule ℂ V) (hZ : Z ≤ P.range ⊓ A.ker)
    (y : V) (hy : y ∈ Z ⊔ (P.ker ⊔ A.range)) :
    Z.starProjection y = kernelPoly A Q (P y) := by
  apply tested_starProjection A P Q d hfactor hq horth hcomm _ Z _ y hy
  · intro k w hk hw
    calc
      inner ℂ k w = inner ℂ k (P w) := by rw [hw]
      _ = inner ℂ (P k) w := (hPsymm k w).symm
      _ = 0 := by rw [hk, inner_zero_left]
  · intro w hw
    obtain ⟨⟨u, hu⟩, hAw⟩ := hZ hw
    exact ⟨hAw, by rw [← hu, hPidem]⟩

theorem single_kernel_projection (A P : End ℂ V) (Q : ℂ[X])
    (d : ℕ) (hfactor : A.charpoly = X ^ d * Q) (hq : Q.eval 0 ≠ 0)
    (horth : ∀ z : V, A z = 0 → ∀ v : V, inner ℂ (A v) z = 0)
    (hcomm : ∀ v : V, P (A v) = A (P v))
    (hPidem : ∀ v : V, P (P v) = P v)
    (hPsymm : P.IsSymmetric)
    (Z : Submodule ℂ V) (hZ : Z ≤ P.range ⊓ A.ker)
    (y : V) (hy : y ∈ Z ⊔ (P.ker ⊔ A.range)) :
    Z.starProjection y = A.ker.starProjection (P y) := by
  rw [tested_starProjection_of_idempotent A P Q d hfactor hq horth hcomm hPidem
    hPsymm Z hZ y hy, kernelPoly_eq_starProjection A Q d hfactor hq horth]

#print axioms tested_starProjection_of_idempotent
#print axioms single_kernel_projection

end RPD

namespace RPD

open Polynomial Module LinearMap Submodule
open scoped Polynomial InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem normal_range_kernel (A B : End ℂ V)
    (hadj : ∀ x y : V, inner ℂ (A x) y = inner ℂ x (B y))
    (hcomm : ∀ x : V, A (B x) = B (A x)) :
    (∀ z : V, A z = 0 → ∀ v : V, inner ℂ (A v) z = 0) ∧ A.rangeᗮ ≤ A.ker := by
  constructor
  · intro z hz v
    have hself : inner ℂ (B z) (B z) = 0 := by
      rw [← hadj, hcomm, hz, map_zero, inner_zero_left]
    rw [hadj, inner_self_eq_zero.mp hself, inner_zero_right]
  · intro u hu
    have horth : inner ℂ u (A (B u)) = 0 :=
      inner_left_of_mem_orthogonal (mem_range_self _ (B u)) hu
    exact inner_self_eq_zero.mp (by rw [hadj, ← hcomm, horth])

theorem tested_decomposition_of_false_lifts (A P : End ℂ V)
    (hPsymm : P.IsSymmetric) (hker : A.rangeᗮ ≤ A.ker)
    (Z : Submodule ℂ V) (y : V)
    (hy : y ∈ (P.range ⊓ A.ker ⊓ Zᗮ)ᗮ) :
    y ∈ Z ⊔ (P.ker ⊔ A.range) := by
  have hle : (Z ⊔ (P.ker ⊔ A.range))ᗮ ≤ P.range ⊓ A.ker ⊓ Zᗮ := by
    intro u hu
    obtain ⟨huZ, huP, huA⟩ : u ∈ Zᗮ ∧ u ∈ P.range ∧ u ∈ A.rangeᗮ := by
      simpa only [← inf_orthogonal, ← hPsymm.orthogonal_range, orthogonal_orthogonal, mem_inf]
        using hu
    exact ⟨⟨huP, hker huA⟩, huZ⟩
  rw [← orthogonal_orthogonal (Z ⊔ _)]
  exact orthogonal_le hle hy

theorem single_kernel_projection_of_false_lifts (A B P : End ℂ V)
    (Q : ℂ[X]) (d : ℕ) (hfactor : A.charpoly = X ^ d * Q) (hq : Q.eval 0 ≠ 0)
    (hadj : ∀ x y : V, inner ℂ (A x) y = inner ℂ x (B y))
    (hAB : ∀ x : V, A (B x) = B (A x))
    (hPA : ∀ v : V, P (A v) = A (P v))
    (hPidem : ∀ v : V, P (P v) = P v) (hPsymm : P.IsSymmetric)
    (Z : Submodule ℂ V) (hZ : Z ≤ P.range ⊓ A.ker)
    (y : V) (hy : y ∈ (P.range ⊓ A.ker ⊓ Zᗮ)ᗮ) :
    Z.starProjection y = kernelPoly A Q (P y) := by
  have hn := normal_range_kernel A B hadj hAB
  exact tested_starProjection_of_idempotent A P Q d hfactor hq hn.1 hPA hPidem hPsymm
    Z hZ y (tested_decomposition_of_false_lifts A P hPsymm hn.2 Z y hy)

theorem rank_one_projection_of_false_lifts (A B P : End ℂ V)
    (Q : ℂ[X]) (d : ℕ) (hfactor : A.charpoly = X ^ d * Q) (hq : Q.eval 0 ≠ 0)
    (hadj : ∀ x y : V, inner ℂ (A x) y = inner ℂ x (B y))
    (hAB : ∀ x : V, A (B x) = B (A x))
    (hPA : ∀ v : V, P (A v) = A (P v))
    (hPidem : ∀ v : V, P (P v) = P v) (hPsymm : P.IsSymmetric)
    (u : V) (huP : u ∈ P.range) (huA : A u = 0)
    (y : V) (hy : y ∈ (P.range ⊓ A.ker ⊓ (ℂ ∙ u)ᗮ)ᗮ) :
    (ℂ ∙ u).starProjection y = kernelPoly A Q (P y) := by
  have hz : (ℂ ∙ u) ≤ P.range ⊓ A.ker := by
    rw [span_le, Set.singleton_subset_iff]
    exact ⟨huP, huA⟩
  exact single_kernel_projection_of_false_lifts A B P Q d hfactor hq hadj hAB hPA
    hPidem hPsymm (ℂ ∙ u) hz y hy

#print axioms normal_range_kernel
#print axioms tested_decomposition_of_false_lifts
#print axioms single_kernel_projection_of_false_lifts
#print axioms rank_one_projection_of_false_lifts

end RPD

namespace RPD

open Polynomial Module
open scoped Polynomial

theorem charpoly_factor_monic {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (A : End K V) :
    ∃ (d : ℕ) (Q : K[X]), A.charpoly = X ^ d * Q ∧ Q.Monic ∧ Q.eval 0 ≠ 0 := by
  obtain ⟨d, Q, hfactor, hq⟩ := charpoly_factor_exists A
  refine ⟨d, Q, hfactor, ?_, hq⟩
  have hm : (X ^ d * Q).Monic := hfactor ▸ A.charpoly_monic
  change (X ^ d * Q).leadingCoeff = 1 at hm
  change Q.leadingCoeff = 1
  simpa [leadingCoeff_mul] using hm

#print axioms charpoly_factor_monic

end RPD
