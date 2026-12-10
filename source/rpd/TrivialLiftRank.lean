import UniformKernel
import New.Congruences.GaloisRepresentations.AttachedRepresentations
import New.OneLift.HeckeValues.CharacterLiftNorm

/- F03 candidate, unverified until upstream imports are compiled. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
open Polynomial Module LinearMap Submodule
open scoped Polynomial InnerProductSpace Classical

namespace New.Selmer

variable {P : Parameters} {D : Data P} {p : D.CriticalPair} {j : ℕ}

/-- Actual unscaled main-pair lift spans a one-dimensional space, not just a cyclic subspace.
    Follows from the nonvanishing of the original scaled lift. -/
theorem rpd_trivialLift_span_finrank_untwisted (hp : p.IsMainPair j) :
    Module.finrank ℂ (ℂ ∙ (p.lValueData hp.hasLiftRank (1 : D.Twist)).trivialLift) = 1 := by
  have h_ne : (p.lValueData hp.hasLiftRank (1 : D.Twist)).trivialLift ≠ 0 := by
    intro h
    apply (Data.CriticalPair.trivialLift_ne_zero (p := p) hp.hasLiftRank (1 : D.Twist))
    simp [Data.CriticalPair.trivialLift, h]
  exact finrank_span_singleton h_ne

#print axioms rpd_trivialLift_span_finrank_untwisted


end New.Selmer
