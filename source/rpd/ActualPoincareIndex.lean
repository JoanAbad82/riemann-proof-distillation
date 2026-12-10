import ActualImageIndex

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section

namespace New
open Finset Submodule Module Real
section ColengthUnion
variable {O W : Type} [CommRing O] [AddCommGroup W] [Module O W]

/-- Colength for a finite sum of image modules, at a single place and
for a single target lattice. The determinant budgets multiply. -/
lemma rpd_colengthDvd_sup {M M' N : Submodule O W} {a b : O}
    (h : ColengthDvd M N a) (h' : ColengthDvd M' N b) :
    ColengthDvd (M ⊔ M') N (a * b) := by
  have h₁ : ColengthDvd (M ⊔ M') (N ⊔ M') a :=
    h.map (LinearMap.id : W →ₗ[O] W)
      (by simpa only [Submodule.map_id] using
        (sup_le le_sup_left (le_sup_right.trans le_sup_right) :
          M ⊔ M' ≤ M ⊔ (N ⊔ M'))) (by simp)
  have h₂ : ColengthDvd (N ⊔ M') N b :=
    h'.map (LinearMap.id : W →ₗ[O] W) (by simp) (by simp)
  exact h₁.trans h₂

lemma rpd_colengthDvd_iSup {K : Type} (t : Finset K)
    (M : K → Submodule O W) (N : Submodule O W) (q : O) (j : ℕ)
    (h : ∀ s ∈ t, ColengthDvd (M s) N (q ^ j)) :
    ColengthDvd (⨆ s ∈ t, M s) N (q ^ (t.card * j)) := by
  classical
  induction t using Finset.cons_induction with
  | empty => simp
  | cons s t hs ih =>
    rw [Finset.cons_eq_insert, Finset.iSup_insert, card_insert_of_notMem hs, Nat.succ_mul, pow_add, mul_comm]
    exact rpd_colengthDvd_sup (h s (mem_cons_self s t)) (ih fun a ha ↦ h a (mem_cons_of_mem ha))

end ColengthUnion

namespace Data
open LevelPlaces.LevelForm
variable {P : Parameters} (D : Data P)

/-- Explicit normalization: the original proof of existence of the
divisibility error uses allowedLoss. We take that witness explicitly,
without making a claim of equality to Classical.choose. -/
def rpdExplicitGainExponent (l : ℕ) : ℤ := ⌊D.gain l - D.allowedLoss l⌋

def rpdExplicitInvGainFactor : ℚ :=
  ∏ l ∈ D.smallNonsplitPrimes ∪ {D.N}, (l : ℚ) ^ (-D.rpdExplicitGainExponent l)

/-- c is the inverse of the seesaw scalar, to be supplied by the
original identity. The actual good Poincare map is unchanged. -/
def rpdExplicitPoincare (c : ℂ) (s : D.chosenGL) :
    D.ramifiedSourceForms →ₗ[ℂ] D.targetForms :=
  ((D.rpdExplicitInvGainFactor : ℂ) * c) •
    (D.goodPoincare s ∘ₗ D.ramifiedSourceForms.subtype)

def RpdRamifiedIntegralAt (ι : PrimePadicIso) : Submodule ι.integers D.ramifiedSourceForms :=
  letI : PadicPlace ι.prime := ι.place
  D.integralSourceForms.comap (D.ramifiedSourceForms.subtype.restrictScalars _)

def RpdActualLiftImage (c : ℂ) (s : D.chosenGL) (ξ : D.MFoldTwist)
    (κ : PrimePadicIso) : Submodule κ.integers (D.targetLattice.Space ξ) :=
  (D.RpdRamifiedIntegralAt κ).map
    (((D.targetLattice.lift ξ).comp (D.rpdExplicitPoincare c s)).restrictScalars κ.integers)

lemma rpd_finrank_sourceForm_le_two_mul :
    finrank ℂ D.SourceForm ≤ 2 * finrank ℂ D.ramifiedSourceForms := by
  have h_small : D.f / (D.N - 1 : ℝ) ≤ 2⁻¹ := D.f_div_N_sub_one_le.trans D.le_of_hasLogBound
  have h_half : (1 - 2⁻¹ : ℝ) * finrank ℂ D.SourceForm ≤ finrank ℂ D.ramifiedSourceForms := by
    grw [← h_small, D.le_finrank_ramifiedSourceForms]
  rify
  linarith

/-- Direct actual-image interface for A(b), with precisely its original
budget. The only outstanding arithmetic input is colength of each actual
lift image at the two relevant places. It is not assumed to be proved. -/
theorem rpd_actualPoincare_imageIndex_of_local (c : ℂ)
    (θ : PrimePadicIso → D.MFoldTwist)
    (t : Finset D.chosenGL) {n : ℕ} {y : Fin n → D.targetForms}
    (hy : ∀ i : Fin n, ∃ s ∈ t, ∃ φ : D.ramifiedSourceForms,
      (∀ κ : PrimePadicIso, φ ∈ D.RpdRamifiedIntegralAt κ) ∧
        y i = D.rpdExplicitPoincare c s φ)
    (h_local : ∀ (ι : PrimePadicIso) (s : D.chosenGL), s ∈ t →
      ColengthDvd (D.RpdActualLiftImage c s (θ ι) ι)
        (D.targetLattice.lattice (θ ι) ι)
        ((ι.prime : ℕ) ^ ⌊D.allowedLoss ι.prime * finrank ℂ D.SourceForm⌋₊) ∧
      ColengthDvd (D.RpdActualLiftImage c s (θ ι) ι.conj)
        (D.targetLattice.lattice (θ ι) ι.conj)
        ((ι.prime : ℕ) ^ ⌊D.allowedLoss ι.prime * finrank ℂ D.SourceForm⌋₊)) :
    D.targetLattice.RpdImageIndexLe θ y
      (#t * finrank ℂ D.ramifiedSourceForms * (2 * D.errorUnit)) := by
  let e (l : ℕ) : ℝ := #t * (D.allowedLoss l * finrank ℂ D.SourceForm)
  refine TwistedLattice.rpd_imageIndex_of_colength _ (e := e)
    (fun l ↦ mul_nonneg (by positivity) (mul_nonneg (D.allowedLoss_nonneg l) (by positivity))) ?_ ?_
  · intro U _
    have h_error : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
    calc ∑ l ∈ U, e l * log l
        = #t * finrank ℂ D.SourceForm * ∑ l ∈ U, D.allowedLoss l * log l := by
            simp only [e, Finset.mul_sum]
            apply sum_congr rfl
            intro l _
            ring
      _ ≤ #t * (2 * finrank ℂ D.ramifiedSourceForms) * D.errorUnit := by
            have h_sum : 0 ≤ ∑ l ∈ U, D.allowedLoss l * log l :=
              sum_nonneg fun l hl ↦ mul_nonneg (D.allowedLoss_nonneg l) (log_natCast_nonneg l)
            have h_dim : (finrank ℂ D.SourceForm : ℝ) ≤ 2 * finrank ℂ D.ramifiedSourceForms := by
              exact_mod_cast D.rpd_finrank_sourceForm_le_two_mul
            gcongr
            exact D.sum_allowedLoss_mul_log_le U
      _ = _ := by ring
  · intro ι
    let j : ℕ := ⌊D.allowedLoss ι.prime * finrank ℂ D.SourceForm⌋₊
    have hj : (↑(t.card * j) : ℝ) ≤ e ι.prime := by
      push_cast
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Nat.floor_le (mul_nonneg (D.allowedLoss_nonneg _) (by positivity))
    refine ⟨t.card * j, t.card * j, hj, hj, ?_, ?_⟩
    · have h_union := rpd_colengthDvd_iSup t (fun s ↦ D.RpdActualLiftImage c s (θ ι) ι)
        (D.targetLattice.lattice (θ ι) ι) (↑(ι.prime : ℕ) : ι.integers) j
        (fun s hs ↦ (h_local ι s hs).1)
      refine h_union.comap (LinearMap.id) ?_ (fun _ _ h ↦ h)
      rw [Submodule.comap_id]
      refine span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      obtain ⟨s, hs, φ, hφ, h_eq⟩ := hy i
      have h_mem : (D.targetLattice.lift (θ ι)) (y i) ∈ D.RpdActualLiftImage c s (θ ι) ι := by
        exact ⟨φ, hφ ι, by simp [h_eq]⟩
      exact mem_iSup_of_mem s (mem_iSup_of_mem hs h_mem)
    · have h_union := rpd_colengthDvd_iSup t (fun s ↦ D.RpdActualLiftImage c s (θ ι) ι.conj)
        (D.targetLattice.lattice (θ ι) ι.conj) (↑(ι.prime : ℕ) : ι.conj.integers) j
        (fun s hs ↦ (h_local ι s hs).2)
      refine h_union.comap (LinearMap.id) ?_ (fun _ _ h ↦ h)
      rw [Submodule.comap_id]
      refine span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      obtain ⟨s, hs, φ, hφ, h_eq⟩ := hy i
      have h_mem : (D.targetLattice.lift (θ ι)) (y i) ∈ D.RpdActualLiftImage c s (θ ι) ι.conj := by
        exact ⟨φ, hφ ι.conj, by simp [h_eq]⟩
      exact mem_iSup_of_mem s (mem_iSup_of_mem hs h_mem)

#print axioms rpd_actualPoincare_imageIndex_of_local
end Data
end New
