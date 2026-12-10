import ActualAlgebraicModel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Module LinearMap Submodule Finset
open scoped Polynomial TensorProduct
namespace RPD

theorem rpd_zeroMultiplicity_of_factor {p Q : ℂ[X]} {d : ℕ}
    (hf : p = X ^ d * Q) (hq : Q.eval 0 ≠ 0) :
    p.rootMultiplicity 0 = d := by
  have hn : Q ≠ 0 := by
    intro he
    simp [he] at hq
  have hr : rootMultiplicity (0 : ℂ) Q = 0 := rootMultiplicity_eq_zero hq
  rw [hf, mul_comm]
  simpa [hr] using (rootMultiplicity_mul_X_sub_C_pow (p := Q) (a := (0 : ℂ)) (n := d) hn)

#print axioms rpd_zeroMultiplicity_of_factor
end RPD

namespace New.DescentPair
variable {E r n : Type} [Field E] [CMType E] [WeilData E]
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  (O : DescentPair E r n) (τ : E →+* ℂ) (w : FinPlace E)

/-- The field model and normalized zero factor for the actual Hecke
endomorphism, assuming the already proved spanning statement. -/
def RpdModelFactor : Prop :=
  ∀ (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure),
    ∃ (d : ℕ) (Q : ℂ[X]),
      (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).charpoly = X ^ d * Q ∧
      Q.Monic ∧ Q.eval 0 ≠ 0 ∧
      (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).charpoly.rootMultiplicity 0 = d ∧
      (∀ i, Q.coeff i ∈ O.rpdModelField τ w) ∧
      (∀ i, (C (Q.eval 0)⁻¹ * Q).coeff i ∈ O.rpdModelField τ w) ∧
      (∀ i, IsAlgebraic ℚ ((C (Q.eval 0)⁻¹ * Q).coeff i))

theorem rpd_model_factor_of_span
    (hs : Submodule.span ℂ (O.rpdFormField (O.rpdModelField τ w) : Set O.FormV) = ⊤) :
    O.RpdModelFactor τ w := by
  intro hw hS
  let A := O.heckePolyOnForms hw hS (O.liftHeckeRoot w)
  obtain ⟨d,Q,hf,hm,hq⟩ := RPD.charpoly_factor_monic A
  have hmem : ∀ i, A.charpoly.coeff i ∈ O.rpdModelField τ w :=
    O.rpdHecke_charpoly_coeff_mem _ hw hS _ (RPD.rpd_root_mem_coefficientField τ _) hs
  let : FiniteDimensional ℚ (O.rpdModelField τ w) := O.rpd_modelField_finite τ w
  exact ⟨d,Q,hf,hm,hq,RPD.rpd_zeroMultiplicity_of_factor hf hq,
    RPD.rpd_factor_coeff_mem hmem hf, RPD.rpd_normalized_factor_coeff_mem hmem hf,
    RPD.rpd_charpoly_factor_algebraic hmem hf⟩

#print axioms rpd_model_factor_of_span
end New.DescentPair

namespace New.Data
variable {P : Parameters} (D : Data P)

theorem rpd_goodLift_model_factor_untwisted (j : D.LiftIndex)
    (τ : D.E →+* ℂ) (w : FinPlace D.E) :
    (D.descentPair (1 : D.Twist) j).RpdModelFactor τ w :=
  (D.descentPair (1 : D.Twist) j).rpd_model_factor_of_span τ w
    (D.rpd_goodLift_model_spans_untwisted j τ w)
#print axioms rpd_goodLift_model_factor_untwisted
end New.Data

namespace New.LValueData
variable {E n : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] (Y : LValueData E n)
  (τ : E →+* ℂ) (w : FinPlace E)
def RpdTrivialModelFactor : Prop := Y.descentPair.RpdModelFactor τ w

theorem rpd_trivial_model_factor_of_span (hs : Y.RpdModelSpans τ w) :
    Y.RpdTrivialModelFactor τ w :=
  Y.descentPair.rpd_model_factor_of_span τ w hs
#print axioms rpd_trivial_model_factor_of_span
end New.LValueData

namespace New.Selmer
variable {P : Parameters} {D : Data P} {p : D.CriticalPair} {j : ℕ}

theorem rpd_trivialLift_model_factor_untwisted (hp : p.IsMainPair j)
    (τ : D.E →+* ℂ) (w : FinPlace D.E) :
    (p.lValueData hp.hasLiftRank (1 : D.Twist)).RpdTrivialModelFactor τ w :=
  (p.lValueData hp.hasLiftRank (1 : D.Twist)).rpd_trivial_model_factor_of_span τ w
    (rpd_trivialLift_model_spans_untwisted hp τ w)
#print axioms rpd_trivialLift_model_factor_untwisted
end New.Selmer

