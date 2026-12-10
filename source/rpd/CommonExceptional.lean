import UniformLocal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Finset Module
open scoped Polynomial
namespace RPD

/-- Finitely many nonzero natural certificates admit a common nonzero multiple. -/
theorem rpd_common_multiple {I : Type} [Finite I] (R : I → ℕ → Prop)
    (h : ∀ i, ∃ b : ℕ, b ≠ 0 ∧ R i b) :
    ∃ B : ℕ, B ≠ 0 ∧ ∀ i, ∃ b : ℕ, b ∣ B ∧ R i b := by
  classical
  let : Fintype I := Fintype.ofFinite I
  choose b hn hR using h
  refine ⟨∏ i, b i, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hn i), ?_⟩
  intro i
  exact ⟨b i, Finset.dvd_prod_of_mem _ (mem_univ i), hR i⟩

#print axioms rpd_common_multiple
end RPD

namespace New.Data
variable {P : Parameters} (D : Data P)

abbrev RpdMainIndex := {a : D.LiftIndex × D.CriticalPair // a.2.IsMainPair a.1}

def RpdGoodLocal (j : D.LiftIndex) (B : ℕ) : Prop :=
  (D.descentPair (1 : D.Twist) j).RpdUniformLocalCertificate B

def RpdMainLocal (a : D.RpdMainIndex) (B : ℕ) : Prop :=
  (a.val.2.lValueData a.property.hasLiftRank (1 : D.Twist)).RpdTrivialUniformLocalCertificate B

def RpdGoodDenominatorZero (j : D.LiftIndex) {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : ℂ ≃+* PadicAlgCl ℓ) : Prop :=
  Selmer.DenominatorLe ι (D.descentPair (1 : D.Twist) j) D.e₀
    (D.goodLift (1 : D.Twist) j).range 0

def RpdMainDenominatorZero (a : D.RpdMainIndex) {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : ℂ ≃+* PadicAlgCl ℓ) : Prop :=
  (a.val.2.lValueData a.property.hasLiftRank (1 : D.Twist)).RpdTrivialDenominatorZero ι

noncomputable abbrev rpdClassCount : ℕ := Nat.card (StdClasses (n := Unit) D.chosenLevel)

theorem rpd_classCount_ne_zero : D.rpdClassCount ≠ 0 := Nat.card_pos.ne'

theorem rpd_goodLocal_denominator_zero (j : D.LiftIndex) (B : ℕ)
    (hB : D.RpdGoodLocal j B) {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ)
    (hG : ¬ ℓ ∣ D.chosenGroupOrder) (hl : ¬ ℓ ∣ B) :
    D.RpdGoodDenominatorZero j ι :=
  rpd_goodLift_denominator_zero_of_localHecke ι j hG (hB ℓ ι hl)

theorem rpd_mainLocal_denominator_zero (a : D.RpdMainIndex) (B : ℕ)
    (hB : D.RpdMainLocal a B) {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ)
    (hG : ¬ ℓ ∣ D.chosenGroupOrder) (hl : ¬ ℓ ∣ B) :
    D.RpdMainDenominatorZero a ι :=
  Selmer.rpd_trivialLift_denominator_zero_of_localHecke ι a.property hG (hB ℓ ι hl)

def RpdUniformDenominatorCertificate (B : ℕ) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ),
    ¬ ℓ ∣ B →
    (∀ j : D.LiftIndex, D.RpdGoodDenominatorZero j ι) ∧
    (∀ a : D.RpdMainIndex, D.RpdMainDenominatorZero a ι) ∧
    ¬ ℓ ∣ D.chosenGroupOrder ∧ padicValNat ℓ D.rpdClassCount = 0

theorem rpd_exists_uniform_denominator_certificate :
    ∃ (w : FinPlace D.E) (B : ℕ), w.q.Prime ∧ star w ≠ w ∧
      w ∉ (D.levelPlaces (1 : D.Twist)).places.conjClosure ∧
      B ≠ 0 ∧ w.q ∣ B ∧ D.chosenGroupOrder ∣ B ∧ D.rpdClassCount ∣ B ∧
      D.RpdUniformDenominatorCertificate B := by
  classical
  obtain ⟨w,hq,hw,hS⟩ := D.rpd_exists_common_auxiliary
  let τ : D.E →+* ℂ := (IsAlgClosed.lift : D.E →ₐ[ℚ] ℂ).toRingHom
  have hg (j : D.LiftIndex) : ∃ b, b ≠ 0 ∧ D.RpdGoodLocal j b := by
    obtain ⟨b,hb,_,h⟩ := D.rpd_goodLift_uniformLocal j τ w hw hq.ne_zero hS
    exact ⟨b,hb,h⟩
  have hm (a : D.RpdMainIndex) : ∃ b, b ≠ 0 ∧ D.RpdMainLocal a b := by
    obtain ⟨b,hb,_,h⟩ := Selmer.rpd_trivialLift_uniformLocal a.property τ w hw hq.ne_zero hS
    exact ⟨b,hb,h⟩
  obtain ⟨Bg,hBg,hg⟩ := RPD.rpd_common_multiple D.RpdGoodLocal hg
  obtain ⟨Bm,hBm,hm⟩ := RPD.rpd_common_multiple D.RpdMainLocal hm
  let B := w.q * D.chosenGroupOrder * D.rpdClassCount * Bg * Bm
  have hB : B ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hq.ne_zero (NeZero.ne _))
      D.rpd_classCount_ne_zero) hBg) hBm
  have hwB : w.q ∣ B := by dsimp [B]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
  have hGB : D.chosenGroupOrder ∣ B := by dsimp [B]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
  have hCB : D.rpdClassCount ∣ B := by dsimp [B]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hgB : Bg ∣ B := by dsimp [B]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hmB : Bm ∣ B := dvd_mul_left _ _
  refine ⟨w,B,hq,hw,hS,hB,hwB,hGB,hCB,?_⟩
  intro ℓ _ ι hl
  have hG : ¬ ℓ ∣ D.chosenGroupOrder := fun h ↦ hl (h.trans hGB)
  refine ⟨?_,?_,hG,padicValNat.eq_zero_of_not_dvd (fun h ↦ hl (h.trans hCB))⟩
  · intro j
    obtain ⟨b,hb,h⟩ := hg j
    exact D.rpd_goodLocal_denominator_zero j b h ι hG (fun hd ↦ hl (hd.trans (hb.trans hgB)))
  · intro a
    obtain ⟨b,hb,h⟩ := hm a
    exact D.rpd_mainLocal_denominator_zero a b h ι hG (fun hd ↦ hl (hd.trans (hb.trans hmB)))

theorem rpd_exists_finite_exceptional_set :
    ∃ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ), ℓ ∉ S →
        (∀ j : D.LiftIndex, D.RpdGoodDenominatorZero j ι) ∧
        (∀ a : D.RpdMainIndex, D.RpdMainDenominatorZero a ι) ∧
        ¬ ℓ ∣ D.chosenGroupOrder ∧ padicValNat ℓ D.rpdClassCount = 0 := by
  obtain ⟨w,B,hq,hw,hS,hB,hwB,hGB,hCB,h⟩ := D.rpd_exists_uniform_denominator_certificate
  refine ⟨B.primeFactors, fun ℓ hℓ ↦ (Nat.mem_primeFactors.mp hℓ).1, ?_⟩
  intro ℓ _ ι hℓ
  exact h ℓ ι (fun hd ↦ hℓ (Nat.mem_primeFactors.mpr ⟨Fact.out,hd,hB⟩))

#print axioms rpd_classCount_ne_zero
#print axioms rpd_goodLocal_denominator_zero
#print axioms rpd_mainLocal_denominator_zero
#print axioms rpd_exists_uniform_denominator_certificate
#print axioms rpd_exists_finite_exceptional_set
end New.Data

