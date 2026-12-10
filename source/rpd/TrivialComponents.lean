import UniformKernel
import New.Congruences.GaloisRepresentations.AttachedRepresentations
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Module LinearMap Submodule
open scoped Polynomial InnerProductSpace

namespace New.LValueData
variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  (Y : LValueData E n)

open scoped Classical in
noncomputable def rpdLabelIdem : MonoidAlgebra ℂ (Y.descentPair.ChosenGL Unit) :=
  tupleIdem Unit fun i : Y.descentPair.ChosenIndex ↦ (Polynomial.X : (ResField (Y.descentPair.chosenPlace i))[X]) - 1

omit [WeilData E] [DecidableEq n] in
theorem rpd_label_central : IsCentralProj Y.rpdLabelIdem := by
  classical
  unfold rpdLabelIdem
  exact isCentralProj_tupleIdem _

theorem rpd_hecke_annihilates {w : FinPlace E} (hw : star w ≠ w)
    (hS : w ∉ Y.descentPair.places.conjClosure) :
    Y.descentPair.heckePolyOnForms hw hS (Y.descentPair.liftHeckeRoot w) Y.trivialLift = 0 :=
  DescentPair.heckePolyOnForms_liftHeckeRoot_eq_zero (O := Y.descentPair) hw hS
    (Y.hasLiftHeckePolynomial_trivialLift)

theorem rpd_projection_of_label_mem
    (hP : Y.trivialLift ∈ (Y.descentPair.groupAlgAction Y.rpdLabelIdem).range)
    {w : FinPlace E} (hw : star w ≠ w) (hS : w ∉ Y.descentPair.places.conjClosure)
    (y : Y.descentPair.FormV)
    (hy : Y.descentPair.IsOrthogonalToFalseLifts Y.rpdLabelIdem (ℂ ∙ Y.trivialLift)ᗮ y)
    (d : ℕ) (Q : ℂ[X])
    (hf : (Y.descentPair.heckePolyOnForms hw hS (Y.descentPair.liftHeckeRoot w)).charpoly =
      Polynomial.X ^ d * Q) (hq : Q.eval 0 ≠ 0) :
    (ℂ ∙ Y.trivialLift).starProjection y =
      RPD.kernelPoly (Y.descentPair.heckePolyOnForms hw hS (Y.descentPair.liftHeckeRoot w)) Q
        (Y.descentPair.groupAlgAction Y.rpdLabelIdem y) :=
  Y.descentPair.rpd_actual_span_projection hw hS Y.rpd_label_central Y.trivialLift hP
    (Y.rpd_hecke_annihilates hw hS) y hy d Q hf hq

#print axioms rpd_label_central
#print axioms rpd_hecke_annihilates
#print axioms rpd_projection_of_label_mem
end New.LValueData

namespace New.Selmer
variable {P : Parameters} {D : Data P} {p : D.CriticalPair} {j : ℕ}

theorem rpd_mainPair_label_mem_untwisted (hp : p.IsMainPair j) :
    let Y := p.lValueData hp.hasLiftRank (1 : D.Twist)
    Y.trivialLift ∈ (Y.descentPair.groupAlgAction Y.rpdLabelIdem).range := by
  exact trivialLift_mem_range_typeProjection (1 : D.Twist) hp

#print axioms rpd_mainPair_label_mem_untwisted
end New.Selmer

