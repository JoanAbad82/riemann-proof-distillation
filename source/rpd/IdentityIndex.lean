import ActualB
import New.UpperBound.Size.ArchimedeanSize
noncomputable section
namespace New.Data
open Submodule Module Finset LevelPlaces.LevelForm
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2000
variable {P : Parameters} (D : Data P)

/-- F08 exact integral-translation transfer: a colength bound on the
actual identity image suffices for every translated actual image,
with unchanged determinant budget, at a fixed twist and place. -/
theorem rpd_actualImage_colength_translate (c : ℂ) (ξ : D.MFoldTwist)
    (κ : PrimePadicIso) (s : D.chosenGL) (a : κ.integers)
    (h : ColengthDvd (D.RpdActualLiftImage c 1 ξ κ)
        (D.targetLattice.lattice ξ κ) a) :
    ColengthDvd (D.RpdActualLiftImage c s ξ κ)
      (D.targetLattice.lattice ξ κ) a := by
  let M := D.RpdRamifiedIntegralAt κ
  let N := D.targetLattice.lattice ξ κ
  let F (t : D.chosenGL) := (((D.targetLattice.lift ξ).comp
    (D.rpdExplicitPoincare c t)).restrictScalars κ.integers)
  have h_transfer (φ : D.ramifiedSourceForms) (hφ : F 1 φ ∈ N) : F s φ ∈ N := by
    let : PadicPlace κ.prime := κ.place
    have h_comm : Commute (D.principalRep (D.spaceY 0) s)
        ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀) := by
      simpa using (D.isCentralProj_e₀.2.commute (.of ℂ D.chosenGL s)).map
        (D.principalRep (D.spaceY 0)).asAlgebraHom
    have h_translate (z : D.principalForms (D.spaceY 0)) :
        (D.goodProjTranslate s z : D.principalForms (D.spaceY 0)) =
          D.principalRep (D.spaceY 0) s (D.goodProjTranslate 1 z) := by
      simpa using congrArg ((Nat.card D.chosenGL : ℂ) • ·) (LinearMap.congr_fun h_comm.eq z).symm
    have heq : (D.rpdExplicitPoincare c s φ : D.principalForms (D.spaceY 0)) =
        D.principalRep (D.spaceY 0) s (D.rpdExplicitPoincare c 1 φ) := by
      simp only [rpdExplicitPoincare,goodPoincare,LinearMap.smul_apply,LinearMap.comp_apply,
        Submodule.coe_smul,map_smul]
      exact congrArg _ (h_translate (D.poincare φ))
    change D.Θ ξ (D.rpdExplicitPoincare c 1 φ) ∈ integralForms κ.place at hφ
    change D.Θ ξ (D.rpdExplicitPoincare c s φ) ∈ integralForms κ.place
    intro g
    have hval : (D.Θ ξ (D.rpdExplicitPoincare c s φ)) g =
        (D.Θ ξ (D.rpdExplicitPoincare c 1 φ)) (g * firstBlockLift ξ.toTameChar s) := by
      change (D.lowerChain ξ.toTameChar (D.rpdExplicitPoincare c s φ).val).val g = _
      rw [heq,lowerChain_principalRep]
      rfl
    rw [hval, ← weylGauge_mul_of_mem_integralAbove
      (hk := stdLevel_le_localLevel (firstBlockLift ξ.toTameChar s).2)]
    exact hφ _
  have h_pre : ColengthDvd M (N.comap (F s)) a :=
    h.comap (F 1) (fun x hx ↦ ⟨x,hx,rfl⟩) (fun x _ hx ↦ h_transfer x hx)
  exact h_pre.map (F s) le_sup_left (map_comap_le _ _)

end New.Data
