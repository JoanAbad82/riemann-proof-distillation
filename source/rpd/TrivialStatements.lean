import TrivialComponents
import TrivialLiftRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Module LinearMap Submodule
open scoped Polynomial InnerProductSpace

namespace New.LValueData
variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  (Y : LValueData E n)

/-- Explicit statement of the X020 projection identity, abstracting the lift data
so that typeclass synthesis does not repeatedly unfold the concrete main pair. -/
def RpdProjectionStatement : Prop :=
  ∀ {w : FinPlace E} (hw : star w ≠ w) (hS : w ∉ Y.descentPair.places.conjClosure)
    (y : Y.descentPair.FormV),
    Y.descentPair.IsOrthogonalToFalseLifts Y.rpdLabelIdem (ℂ ∙ Y.trivialLift)ᗮ y →
    ∀ (d : ℕ) (Q : ℂ[X]),
    (Y.descentPair.heckePolyOnForms hw hS (Y.descentPair.liftHeckeRoot w)).charpoly =
      Polynomial.X ^ d * Q → Q.eval 0 ≠ 0 →
    (ℂ ∙ Y.trivialLift).starProjection y =
      RPD.kernelPoly (Y.descentPair.heckePolyOnForms hw hS (Y.descentPair.liftHeckeRoot w)) Q
        (Y.descentPair.groupAlgAction Y.rpdLabelIdem y)

/-- Same factor for all original tested forms, including the empty factor. -/
def RpdUniformProjectionStatement : Prop :=
  ∀ {w : FinPlace E} (hw : star w ≠ w) (hS : w ∉ Y.descentPair.places.conjClosure),
    ∃ (d : ℕ) (Q : ℂ[X]),
      (Y.descentPair.heckePolyOnForms hw hS (Y.descentPair.liftHeckeRoot w)).charpoly =
        Polynomial.X ^ d * Q ∧ Q.Monic ∧ Q.eval 0 ≠ 0 ∧
      ∀ (y : Y.descentPair.FormV),
        Y.descentPair.IsOrthogonalToFalseLifts Y.rpdLabelIdem (ℂ ∙ Y.trivialLift)ᗮ y →
        (ℂ ∙ Y.trivialLift).starProjection y =
          RPD.kernelPoly (Y.descentPair.heckePolyOnForms hw hS (Y.descentPair.liftHeckeRoot w)) Q
            (Y.descentPair.groupAlgAction Y.rpdLabelIdem y)

theorem rpd_uniform_of_projection (h : Y.RpdProjectionStatement) :
    Y.RpdUniformProjectionStatement := by
  intro w hw hS
  obtain ⟨d,Q,hf,hm,hq⟩ :=
    RPD.charpoly_factor_monic (Y.descentPair.heckePolyOnForms hw hS (Y.descentPair.liftHeckeRoot w))
  refine ⟨d,Q,hf,hm,hq,?_⟩
  intro y hy
  exact h hw hS y hy d Q hf hq
#print axioms rpd_uniform_of_projection
end New.LValueData

namespace New.Selmer
variable {P : Parameters} {D : Data P} {p : D.CriticalPair} {j : ℕ}

theorem rpd_trivialLift_projection_untwisted (hp : p.IsMainPair j) :
    (p.lValueData hp.hasLiftRank (1 : D.Twist)).RpdProjectionStatement :=
  @LValueData.rpd_projection_of_label_mem D.E (Data.RankOneIndex p.z)
    _ _ _ _ _ (p.lValueData hp.hasLiftRank (1 : D.Twist))
    (rpd_mainPair_label_mem_untwisted hp)

theorem rpd_trivialLift_uniform_kernel_untwisted (hp : p.IsMainPair j) :
    (p.lValueData hp.hasLiftRank (1 : D.Twist)).RpdUniformProjectionStatement :=
  (p.lValueData hp.hasLiftRank (1 : D.Twist)).rpd_uniform_of_projection
    (rpd_trivialLift_projection_untwisted hp)

#print axioms rpd_trivialLift_projection_untwisted
#print axioms rpd_trivialLift_uniform_kernel_untwisted
end New.Selmer

