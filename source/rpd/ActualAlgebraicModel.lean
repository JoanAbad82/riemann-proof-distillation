import ScalarExtension
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Module LinearMap Submodule Finset
open scoped Polynomial TensorProduct
namespace New.DescentPair
variable {E r n : Type} [Field E] [CMType E] [WeilData E]
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  (O : DescentPair E r n) (τ : E →+* ℂ) (w : FinPlace E)

noncomputable abbrev rpdModelField := RPD.rpdCoefficientField τ (O.liftHeckeRoot w)

omit [DecidableEq n] in
theorem rpd_modelField_finite :
    FiniteDimensional ℚ (O.rpdModelField τ w) :=
  RPD.rpd_coefficientField_finite τ _ (O.rpd_liftHeckeRoot_algebraic w)

variable [Normal ℚ E] [IsEmpty O.TwistIndex]

theorem rpd_model_spans :
    Submodule.span ℂ (O.rpdFormField (O.rpdModelField τ w) : Set O.FormV) = ⊤ := by
  apply O.rpd_formField_spans
  · intro σ a
    exact RPD.rpd_all_embeddings_mem_coefficientField τ σ _ a
  · intro k
    change O.residueLevelChar _ ∈ O.rpdModelField τ w
    rw [O.rpd_residueLevelChar_one_of_empty]
    exact one_mem _

noncomputable def rpdActualModelEquiv :
    (ℂ ⊗[O.rpdModelField τ w] O.rpdFormField (O.rpdModelField τ w)) ≃ₗ[ℂ] O.FormV :=
  O.rpdFormFieldEquiv _ (O.rpd_model_spans τ w)

theorem rpd_actual_model_charpoly_coeff (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure) (i : ℕ) :
    (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).charpoly.coeff i ∈ O.rpdModelField τ w :=
  O.rpdHecke_charpoly_coeff_mem _ hw hS _ (RPD.rpd_root_mem_coefficientField τ _)
    (O.rpd_model_spans τ w) i

theorem rpd_actual_model_normalized_coeff (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure) (d : ℕ) (Q : ℂ[X])
    (hf : (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).charpoly = X ^ d * Q)
    (i : ℕ) :
    (C (Q.eval 0)⁻¹ * Q).coeff i ∈ O.rpdModelField τ w :=
  RPD.rpd_normalized_factor_coeff_mem (O.rpd_actual_model_charpoly_coeff τ w hw hS) hf i

include τ in
theorem rpd_actual_model_normalized_algebraic (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure) (d : ℕ) (Q : ℂ[X])
    (hf : (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).charpoly = X ^ d * Q)
    (i : ℕ) :
    IsAlgebraic ℚ ((C (Q.eval 0)⁻¹ * Q).coeff i) := by
  let : FiniteDimensional ℚ (O.rpdModelField τ w) := O.rpd_modelField_finite τ w
  exact RPD.rpd_charpoly_factor_algebraic
    (O.rpd_actual_model_charpoly_coeff τ w hw hS) hf i

#print axioms rpd_modelField_finite
#print axioms rpd_model_spans
#print axioms rpd_actual_model_charpoly_coeff
#print axioms rpd_actual_model_normalized_coeff
#print axioms rpd_actual_model_normalized_algebraic
end New.DescentPair

namespace New.Data
variable {P : Parameters} (D : Data P)

theorem rpd_goodLift_model_spans_untwisted (j : D.LiftIndex)
    (τ : D.E →+* ℂ) (w : FinPlace D.E) :
    let O := D.descentPair (1 : D.Twist) j
    Submodule.span ℂ (O.rpdFormField (O.rpdModelField τ w) : Set O.FormV) = ⊤ := by
  intro O
  let : IsEmpty O.TwistIndex := ⟨nofun⟩
  exact O.rpd_model_spans τ w
#print axioms rpd_goodLift_model_spans_untwisted
end New.Data

namespace New.LValueData
variable {E n : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] (Y : LValueData E n)
  (τ : E →+* ℂ) (w : FinPlace E)

def RpdModelSpans : Prop :=
  Submodule.span ℂ (Y.descentPair.rpdFormField (Y.descentPair.rpdModelField τ w) :
    Set Y.descentPair.FormV) = ⊤

end New.LValueData
namespace New.Selmer
variable {P : Parameters} {D : Data P} {p : D.CriticalPair} {j : ℕ}

theorem rpd_trivialLift_model_spans_untwisted (hp : p.IsMainPair j)
    (τ : D.E →+* ℂ) (w : FinPlace D.E) :
    (p.lValueData hp.hasLiftRank (1 : D.Twist)).RpdModelSpans τ w :=
  @DescentPair.rpd_model_spans D.E Unit (Data.RankOneIndex p.z)
    _ _ _ _ _ _ _ (p.lValueData hp.hasLiftRank (1 : D.Twist)).descentPair τ w
    _ ⟨nofun⟩
#print axioms rpd_trivialLift_model_spans_untwisted
end New.Selmer

