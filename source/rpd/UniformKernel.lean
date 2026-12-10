import ActualPair

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

open Polynomial Module LinearMap Submodule MonoidHom NumberField
open scoped Polynomial InnerProductSpace

namespace New.DescentPair

variable {E r n : Type} [Field E] [CMType E] [WeilData E]
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  (O : DescentPair E r n)

/-- A single monic characteristic-polynomial factor, chosen before the projector,
subspace and tested vector, works simultaneously for the actual Hecke operator. -/
theorem rpd_actual_uniform_kernel {w : FinPlace E} (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure) :
    ∃ (d : ℕ) (Q : ℂ[X]),
      (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).charpoly =
        Polynomial.X ^ d * Q ∧ Q.Monic ∧ Q.eval 0 ≠ 0 ∧
      ∀ (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (_he : IsCentralProj e₀)
        (Z : Submodule ℂ O.FormV)
        (_hZ : Z ≤ (O.groupAlgAction e₀).range ⊓
          (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).ker)
        (y : O.FormV) (_hy : O.IsOrthogonalToFalseLifts e₀ Zᗮ y),
        Z.starProjection y = RPD.kernelPoly (O.heckePolyOnForms hw hS
          (O.liftHeckeRoot w)) Q (O.groupAlgAction e₀ y) := by
  obtain ⟨d, Q, hfactor, hmonic, hq⟩ :=
    RPD.charpoly_factor_monic (O.heckePolyOnForms hw hS (O.liftHeckeRoot w))
  refine ⟨d, Q, hfactor, hmonic, hq, ?_⟩
  intro e₀ he Z hZ y hy
  exact O.rpd_actual_projection hw hS he Z hZ y hy d Q hfactor hq

/-- Span specialization, with the original tested-form condition and actual
Hecke root. No claim that the span is nonzero is required. -/
theorem rpd_actual_span_projection {w : FinPlace E} (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure)
    {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)} (he : IsCentralProj e₀)
    (u : O.FormV) (huP : u ∈ (O.groupAlgAction e₀).range)
    (huA : O.heckePolyOnForms hw hS (O.liftHeckeRoot w) u = 0)
    (y : O.FormV) (hy : O.IsOrthogonalToFalseLifts e₀ (ℂ ∙ u)ᗮ y)
    (d : ℕ) (Q : ℂ[X])
    (hfactor : (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).charpoly =
      Polynomial.X ^ d * Q) (hq : Q.eval 0 ≠ 0) :
    (ℂ ∙ u).starProjection y = RPD.kernelPoly (O.heckePolyOnForms hw hS
      (O.liftHeckeRoot w)) Q (O.groupAlgAction e₀ y) := by
  have hZ : (ℂ ∙ u) ≤ (O.groupAlgAction e₀).range ⊓
      (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).ker := by
    rw [span_le, Set.singleton_subset_iff]
    exact ⟨huP, huA⟩
  exact O.rpd_actual_projection hw hS he _ hZ y hy d Q hfactor hq

#print axioms rpd_actual_uniform_kernel
#print axioms rpd_actual_span_projection

end New.DescentPair

