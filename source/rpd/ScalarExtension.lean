import ActualFormSpan
import Mathlib.LinearAlgebra.Span.TensorProduct

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Module LinearMap Submodule Finset TensorProduct
open scoped Polynomial TensorProduct
namespace New.DescentPair
open LevelPlaces.LevelForm
variable {E r n : Type} [Field E] [CMType E] [WeilData E]
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  (O : DescentPair E r n) (F : IntermediateField ℚ ℂ)

noncomputable abbrev rpdClassCoordinate := StdClasses O.levelGroup × WeylIndex n O.columnCount

noncomputable def rpdEvalField : O.rpdFormField F →ₗ[F] (O.rpdClassCoordinate → F) where
  toFun y a := ⟨y.val a.1.out a.2, y.property a.1.out a.2⟩
  map_add' x y := by ext a; rfl
  map_smul' c y := by ext a; rfl

noncomputable def rpdEvalComplex : O.FormV →ₗ[ℂ] (O.rpdClassCoordinate → ℂ) where
  toFun y a := y a.1.out a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [WeilData E] in
theorem rpdEvalField_injective : Function.Injective (O.rpdEvalField F) := by
  intro x y he
  apply Subtype.ext
  apply levelSpace_ext_doubleCosets Quot.out_eq
  intro c
  funext i
  exact congrArg Subtype.val (congrFun he (c,i))

noncomputable def rpdTensorMap : (ℂ ⊗[F] O.rpdFormField F) →ₗ[ℂ] O.FormV :=
  (Submodule.span ℂ (O.rpdFormField F : Set O.FormV)).subtype.comp
    ((O.rpdFormField F).tensorToSpan ℂ)

omit [WeilData E] in
theorem rpdTensorMap_tmul (a : ℂ) (y : O.rpdFormField F) :
    O.rpdTensorMap F (a ⊗ₜ[F] y) = a • y.val := rfl

omit [WeilData E] in
theorem rpdTensorMap_injective : Function.Injective (O.rpdTensorMap F) := by
  classical
  let e := TensorProduct.piScalarRight F ℂ ℂ O.rpdClassCoordinate
  have he : (O.rpdEvalComplex.comp (O.rpdTensorMap F)) =
      e.toLinearMap.comp ((O.rpdEvalField F).baseChange ℂ) := by
    ext a i
    change (O.rpdEvalComplex (O.rpdTensorMap F (1 ⊗ₜ[F] a))) i =
      e (1 ⊗ₜ[F] O.rpdEvalField F a) i
    rw [rpdTensorMap_tmul, one_smul]
    change (O.rpdEvalComplex a.val) i = (O.rpdEvalField F a i : F) • (1 : ℂ)
    simp [rpdEvalComplex, rpdEvalField, Algebra.smul_def]
    rfl
  have hi : Function.Injective ((O.rpdEvalField F).baseChange ℂ) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (O.rpdEvalField_injective F)
  have hc : Function.Injective (O.rpdEvalComplex.comp (O.rpdTensorMap F)) :=
    he ▸ e.injective.comp hi
  exact fun x y h ↦ hc (congrArg (O.rpdEvalComplex) h)

omit [WeilData E] in
theorem rpdTensorMap_surjective
    (hs : Submodule.span ℂ (O.rpdFormField F : Set O.FormV) = ⊤) :
    Function.Surjective (O.rpdTensorMap F) := by
  intro y
  obtain ⟨x,hx⟩ := (O.rpdFormField F).surjective_tensorToSpan ℂ ⟨y, hs ▸ trivial⟩
  exact ⟨x, congrArg Subtype.val hx⟩

noncomputable def rpdFormFieldEquiv
    (hs : Submodule.span ℂ (O.rpdFormField F : Set O.FormV) = ⊤) :
    (ℂ ⊗[F] O.rpdFormField F) ≃ₗ[ℂ] O.FormV :=
  LinearEquiv.ofBijective (O.rpdTensorMap F)
    ⟨O.rpdTensorMap_injective F, O.rpdTensorMap_surjective F hs⟩

noncomputable def rpdHeckeField {w : FinPlace E} (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure) (X : ℂ) (hX : X ∈ F) :
    Module.End F (O.rpdFormField F) :=
  ((O.heckePolyOnForms hw hS X).restrictScalars F).restrict
    (fun y hy g i ↦ O.rpd_hecke_values_mem_field F hw hS X hX y hy g i)

omit [WeilData E] in
theorem rpdHeckeField_conj {w : FinPlace E} (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure) (X : ℂ) (hX : X ∈ F)
    (hs : Submodule.span ℂ (O.rpdFormField F : Set O.FormV) = ⊤) :
    (O.rpdFormFieldEquiv F hs).conj ((O.rpdHeckeField F hw hS X hX).baseChange ℂ) =
      O.heckePolyOnForms hw hS X := by
  let e := O.rpdFormFieldEquiv F hs
  have he : e.toLinearMap.comp ((O.rpdHeckeField F hw hS X hX).baseChange ℂ) =
      (O.heckePolyOnForms hw hS X).comp e.toLinearMap := by
    ext y
    change O.rpdTensorMap F (1 ⊗ₜ[F] O.rpdHeckeField F hw hS X hX y) =
      O.heckePolyOnForms hw hS X (O.rpdTensorMap F (1 ⊗ₜ[F] y))
    rw [rpdTensorMap_tmul, rpdTensorMap_tmul, map_smul]
    rfl
  ext y
  have h := LinearMap.congr_fun he (e.symm y)
  simpa [e, LinearEquiv.conj_apply] using h

omit [WeilData E] in
theorem rpdHecke_charpoly_coeff_mem {w : FinPlace E} (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure) (X : ℂ) (hX : X ∈ F)
    (hs : Submodule.span ℂ (O.rpdFormField F : Set O.FormV) = ⊤) (i : ℕ) :
    (O.heckePolyOnForms hw hS X).charpoly.coeff i ∈ F := by
  classical
  let : FiniteDimensional F (O.rpdFormField F) :=
    FiniteDimensional.of_injective (O.rpdEvalField F) (O.rpdEvalField_injective F)
  rw [RPD.rpd_charpoly_of_baseChange (O.rpdHeckeField F hw hS X hX) _
    (O.rpdFormFieldEquiv F hs) (O.rpdHeckeField_conj F hw hS X hX hs), coeff_map]
  exact ((O.rpdHeckeField F hw hS X hX).charpoly.coeff i).property

#print axioms rpdEvalField_injective
#print axioms rpdTensorMap_tmul
#print axioms rpdTensorMap_injective
#print axioms rpdTensorMap_surjective
#print axioms rpdHeckeField_conj
#print axioms rpdHecke_charpoly_coeff_mem
end New.DescentPair

