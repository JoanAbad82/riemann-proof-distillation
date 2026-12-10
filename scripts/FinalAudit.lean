import Main
import Lean
open Lean Elab Command
set_option maxHeartbeats 4000000
#check riemannHypothesis
#check riemannZeta_eq_zero_re
#check LFunction_ne_zero_of_half_lt_re
#check LFunction_eq_zero_re
#check LFunction_eq_zero_re_of_isPrimitive
run_cmd do
  let env ← getEnv
  let roots := [`riemannHypothesis,`riemannZeta_eq_zero_re,
    `LFunction_ne_zero_of_half_lt_re,`LFunction_eq_zero_re,`LFunction_eq_zero_re_of_isPrimitive]
  let required := [`New.grh,`New.eventually_primeRemainder_le_rpow,
    `New.eventually_primeRemainder_natCast_le,`New.Data.primeRemainder_le,
    `New.Data.rpd_star_inequality,`New.Data.rpd_star_inequality_of_common_seesaw,
    `New.Data.seesaw_identity,`New.Data.rpd_star_inequality_of_identity_images,
    `New.Data.rpd_span_short_explicit,`New.Data.rpd_enough_explicit_forms,
    `New.Data.rpd_exists_image_integral_forms_long_closed,
    `New.Data.rpd_actualPoincare_imageIndex_of_local,
    `New.Data.exists_colengthDvd_gaugeLe_compositeLift,
    `New.FrobeniusCycle.elementary_divisors,
    `New.FrobeniusCycle.exists_originFunctions_factorization_det_dvd,
    `New.exists_finset_card_le_smul_top_le_sup_span]
  let forbidden := [`New.star_inequality,`New.Data.divisibilityError,
    `New.Data.normalizedPoincare,`New.Data.indexLe_normalizedPoincare,
    `New.Data.span_short_integralRamified_eq_top,`New.Data.enough_forms,
    `New.Data.integral_forms_long,`New.exists_elementary_divisors_mod_summand,
    `New.card_add_card_le_mul_finrank,`New.card_le_mul_finrank_of_dual_rows,
    `New.exists_mul_inv_eq_mul_diagonal,`New.prod_dvd_pow_sum_card,
    `New.FrobeniusCycle.dvd_of_forall_dvd_mul_inv_apply,`sorryAx]
  -- Full union of proof AND type dependencies, with exact allowed axioms.
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[]
  for root in roots do
    seen := seen.insert root
    pending := pending.push root
  let mut i : Nat := 0
  let mut ax : NameSet := {}
  while i < pending.size do
    let n := pending[i]!
    i := i+1
    let some ci := env.find? n | throwError "missing declaration {n}"
    if let .axiomInfo _ := ci then ax := ax.insert n
    for dep in ci.getUsedConstantsAsSet.toArray do
      if !seen.contains dep then
        seen := seen.insert dep
        pending := pending.push dep
  logInfo m!"FULL_FINAL_UNION visited={seen.toArray.size} missing=0 AXIOMS={ax.toArray}"
  for a in ax.toArray do
    unless [`propext,`Classical.choice,`Quot.sound].contains a do throwError "unexpected axiom {a}"
  for a in [`propext,`Classical.choice,`Quot.sound] do
    unless ax.contains a do throwError "expected axiom absent {a}"
  for n in required do
    logInfo m!"REQUIRED {n}: {seen.contains n}"
    unless seen.contains n do throwError "missing required dependency {n}"
  for n in forbidden do
    logInfo m!"FORBIDDEN {n}: {seen.contains n}; ENV={(env.find? n).isSome}"
    if seen.contains n then throwError "unexpected dependency {n}"
  -- Establish each root's route to the common substitute individually,
  -- stopping at that theorem. The union above already audits all subproofs.
  for root in roots do
    let target := `New.Data.rpd_star_inequality
    let mut visited : NameSet := {}
    let mut parent : Std.HashMap Name Name := {}
    let mut queue : Array Name := #[root]
    visited := visited.insert root
    let mut j : Nat := 0
    let mut found := false
    while j < queue.size do
      let n := queue[j]!
      j := j+1
      if n == target then
        let mut path := #[n]
        let mut cur := n
        while cur != root do
          cur := parent[cur]!
          path := path.push cur
        logInfo m!"ROOT_PATH {root}: {path.reverse}"
        found := true
        break
      let some ci := env.find? n | throwError "missing declaration {n}"
      for dep in ci.getUsedConstantsAsSet.toArray do
        if !visited.contains dep then
          visited := visited.insert dep
          parent := parent.insert dep n
          queue := queue.push dep
    unless found do throwError "root did not reach substitute {root}"
  for n in [`New.IsValuationPair.hermite,`New.IsValuationPair.smith_normal_form,`Submodule.le_of_le_smul_of_le_jacobson_bot] do
    logInfo m!"RETAINED_GLOBAL {n}: {seen.contains n}"
  logInfo "FINAL_FIVE_ROOTS_PASS"
