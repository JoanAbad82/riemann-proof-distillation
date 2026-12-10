import TerminalArithmetic
import New.UpperBound.Seesaw.SeesawIdentity

noncomputable section
namespace New.Data
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2000
variable {P : Parameters} (D : Data P)

/-- Terminal comparison with both the original seesaw identity and
the simplified certified arithmetic supplier. No outstanding
local-image or seesaw hypothesis. -/
theorem rpd_star_inequality :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  obtain ⟨u,hu⟩ := D.seesaw_identity D.besselForm D.besselPoint
  refine D.rpd_star_inequality_of_common_seesaw (↑(u⁻¹) : ℂ) (Units.ne_zero _) ?_
  intro ϑ
  obtain ⟨Ψ,hΨ,h_eq⟩ := hu ϑ
  refine ⟨Ψ,hΨ,fun φ ↦ ?_⟩
  have he : D.lowerChain ϑ (D.poincare φ) =
      (u : ℂ) • compositeLift ϑ Ψ (φ : D.SourceForm) := h_eq φ
  rw [map_smul D.poincare,map_smul,he,smul_smul]
  simp

#print axioms rpd_star_inequality
end New.Data
