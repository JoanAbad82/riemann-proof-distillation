import GroupUnit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Module LinearMap Submodule Set
open scoped Polynomial InnerProductSpace
namespace New.DescentPair
open LevelPlaces.LevelForm Gf
variable {E r n : Type} [Field E] [CMType E] [WeilData E]
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  (O : DescentPair E r n) {ℓ : ℕ} [Fact ℓ.Prime]
  (ι : ℂ ≃+* PadicAlgCl ℓ)

omit [WeilData E] [Fact ℓ.Prime] in
/-- A translation supported at w and its conjugate is integral above ℓ
when w does not divide ℓ. -/
theorem rpd_supported_integral {w : FinPlace E} (hw : (ℓ : NumberField.RingOfIntegers E) ∉ w.asIdeal)
    {a : Gf E n} (ha : a ∈ supportedOn n {w}) :
    a ∈ integralAbove n ℓ := by
  refine mem_localLevel.mpr fun v hv ↦ ?_
  have hne : v ≠ w := fun h ↦ hw (h ▸ hv)
  have hsv : (ℓ : NumberField.RingOfIntegers E) ∈ (star v).asIdeal := by
    rwa [mem_star_place, star_natCast]
  have hs : star v ≠ w := fun h ↦ hw (h ▸ hsv)
  rw [mem_supportedOn.mp ha v hne hs]
  exact one_mem _

omit [WeilData E] in
/-- On the ambient algebraic forms, right translation by an element
integral above ℓ preserves the actual gauge. -/
theorem rpd_translation_gauge {a : Gf E n} (ha : a ∈ integralAbove n ℓ)
    (y : AlgForm (E := E) n O.columnCount O.detExp)
    (hy : ∀ x : Gf E n, weylGauge (ι := PadicPlace.ofIso ι) O.columnCount O.detExp x (y.val x) ≤ 1) :
    ∀ x : Gf E n, weylGauge (ι := PadicPlace.ofIso ι) O.columnCount O.detExp x
      ((algFormRep O.columnCount O.detExp a y).val x) ≤ 1 := by
  let : PadicPlace ℓ := PadicPlace.ofIso ι
  intro x
  change weylGauge (ι := PadicPlace.ofIso ι) O.columnCount O.detExp x (y.val (x * a)) ≤ 1
  rw [← weylGauge_mul_of_mem_integralAbove x ha]
  exact hy (x * a)

/-- The ambient submodule is the original gauge lattice at the identity. -/
noncomputable abbrev rpdAmbientIntegral :=
  integralFormsAt (ι := PadicPlace.ofIso ι)
    (⊤ : Submodule ℂ (AlgForm (E := E) n O.columnCount O.detExp)) 1

omit [WeilData E] in
theorem rpd_ambient_mem_iff (y : AlgForm (E := E) n O.columnCount O.detExp) :
    y ∈ O.rpdAmbientIntegral ι ↔
    ∀ x : Gf E n, weylGauge (ι := PadicPlace.ofIso ι) O.columnCount O.detExp x (y.val x) ≤ 1 := by
  change (True ∧ ∀ x : Gf E n, weylGauge (ι := PadicPlace.ofIso ι) O.columnCount O.detExp (x * 1) (y.val x) ≤ 1) ↔ _
  simp

omit [WeilData E] in
theorem rpd_heckeSplit_integral {w : FinPlace E} (hw : star w ≠ w)
    (hl : (ℓ : NumberField.RingOfIntegers E) ∉ w.asIdeal) (j : ℕ)
    (y : AlgForm (E := E) n O.columnCount O.detExp)
    (hsph : y ∈ sphericalAt (algFormRep O.columnCount O.detExp) w)
    (hy : y ∈ O.rpdAmbientIntegral ι) :
    heckeSplit (algFormRep O.columnCount O.detExp) hw j y ∈ O.rpdAmbientIntegral ι := by
  classical
  rw [heckeSplit, heckeGL_eq_sum ((mem_sphericalAt_iff hw).mp hsph)]
  apply Submodule.sum_mem
  intro U hU
  apply (O.rpd_ambient_mem_iff ι _).2
  exact O.rpd_translation_gauge ι (rpd_supported_integral (n := n) hl
    (ofSplitPlace_mem_supportedOn hw _)) y ((O.rpd_ambient_mem_iff ι y).1 hy)

omit [WeilData E] in
theorem rpd_heckePoly_integral {w : FinPlace E} (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure)
    (hl : (ℓ : NumberField.RingOfIntegers E) ∉ w.asIdeal)
    (X : ℂ) (hX : X ∈ embValRing (ι := PadicPlace.ofIso ι)) :
    O.RpdPreservesIntegral ι (O.heckePolyOnForms hw hS X) := by
  classical
  intro y hy
  let v : AlgForm (E := E) n O.columnCount O.detExp := y.toSmoothForm
  have hy' : v ∈ O.rpdAmbientIntegral ι := (O.rpd_ambient_mem_iff ι _).2 hy
  have hsph : v ∈ sphericalAt (algFormRep O.columnCount O.detExp) w := y.mem_sphericalAt hS
  have h : heckePolyOp (algFormRep O.columnCount O.detExp) hw X v ∈ O.rpdAmbientIntegral ι := by
    change (∑ i ∈ Finset.range (Fintype.card n + 1), ((-X)^i * w.q ^ i.choose 2) •
      heckeSplit (algFormRep O.columnCount O.detExp) hw i) v ∈ _
    rw [LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i hi
    have hc : (-X)^i * (w.q : ℂ)^i.choose 2 ∈ embValRing (ι := PadicPlace.ofIso ι) :=
      mul_mem (pow_mem (neg_mem hX) _) (pow_mem (natCast_mem _ _) _)
    exact (O.rpdAmbientIntegral ι).smul_mem ⟨_, hc⟩
      (O.rpd_heckeSplit_integral ι hw hl i v hsph hy')
  exact (O.rpd_ambient_mem_iff ι _).1 h

#print axioms rpd_supported_integral
#print axioms rpd_translation_gauge
#print axioms rpd_ambient_mem_iff
#print axioms rpd_heckeSplit_integral
#print axioms rpd_heckePoly_integral
end New.DescentPair

