import DirectProduct
open Module Finset Submodule LinearMap
namespace New.Data
noncomputable section
set_option autoImplicit false
variable {P : Parameters} (D : Data P)

/-- Exact equality of the actual ranges for every nonzero scalar in F06.
No original divisibility-error witness or theorem B is needed. -/
theorem rpd_range_explicitPoincare (c : ℂ) (hc : c ≠ 0) (s : D.chosenGL) :
    (D.rpdExplicitPoincare c s).range =
      D.ramifiedSourceForms.map (D.goodPoincare s) := by
  have hp : 0 < D.rpdExplicitInvGainFactor := by
    unfold rpdExplicitInvGainFactor
    apply Finset.prod_pos
    intro l hl
    have hprime : l.Prime := by
      rcases mem_union.1 hl with h | h
      · exact (mem_filter.1 h).2.1
      · rw [mem_singleton.1 h]
        exact D.N_prime
    exact zpow_pos (mod_cast hprime.pos) _
  have hscalar : ((D.rpdExplicitInvGainFactor : ℂ) * c) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hp.ne') hc
  simp [rpdExplicitPoincare, LinearMap.range_smul, LinearMap.range_comp,hscalar]

end
end New.Data
