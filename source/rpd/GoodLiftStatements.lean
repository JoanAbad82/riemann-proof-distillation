import UniformKernel

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Module LinearMap Submodule
open scoped Polynomial InnerProductSpace

namespace New.DescentPair

variable {E r n : Type} [Field E] [CMType E] [WeilData E]
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  (O : DescentPair E r n) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r))
  (Z : Submodule ℂ O.FormV)

/-- Named inclusion prevents repeated unfolding of concrete lift data. -/
def RpdKernelInclusion : Prop :=
  ∀ {w : FinPlace E} (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure),
    Z ≤ (O.groupAlgAction e₀).range ⊓
      (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).ker

def RpdGoodProjectionStatement : Prop :=
  ∀ {w : FinPlace E} (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure)
    (y : O.FormV), O.IsOrthogonalToFalseLifts e₀ Zᗮ y →
    ∀ (d : ℕ) (Q : ℂ[X]),
    (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).charpoly =
      Polynomial.X ^ d * Q → Q.eval 0 ≠ 0 →
    Z.starProjection y = RPD.kernelPoly (O.heckePolyOnForms hw hS
      (O.liftHeckeRoot w)) Q (O.groupAlgAction e₀ y)

def RpdGoodUniformStatement : Prop :=
  ∀ {w : FinPlace E} (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure),
    ∃ (d : ℕ) (Q : ℂ[X]),
      (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).charpoly =
        Polynomial.X ^ d * Q ∧ Q.Monic ∧ Q.eval 0 ≠ 0 ∧
      ∀ (y : O.FormV), O.IsOrthogonalToFalseLifts e₀ Zᗮ y →
        Z.starProjection y = RPD.kernelPoly (O.heckePolyOnForms hw hS
          (O.liftHeckeRoot w)) Q (O.groupAlgAction e₀ y)

theorem rpd_good_projection_of_inclusion (he : IsCentralProj e₀)
    (hZ : O.RpdKernelInclusion e₀ Z) :
    O.RpdGoodProjectionStatement e₀ Z := by
  intro w hw hS y hy d Q hf hq
  exact O.rpd_actual_projection hw hS he Z (hZ hw hS) y hy d Q hf hq

theorem rpd_good_uniform_of_inclusion (he : IsCentralProj e₀)
    (hZ : O.RpdKernelInclusion e₀ Z) :
    O.RpdGoodUniformStatement e₀ Z := by
  intro w hw hS
  obtain ⟨d,Q,hf,hm,hq,h⟩ := O.rpd_actual_uniform_kernel hw hS
  exact ⟨d,Q,hf,hm,hq,fun y hy ↦ h e₀ he Z (hZ hw hS) y hy⟩

#print axioms rpd_good_projection_of_inclusion
#print axioms rpd_good_uniform_of_inclusion

end New.DescentPair

