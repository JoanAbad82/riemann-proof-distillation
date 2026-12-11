# Public-source reproduction update — F28–F29

11 December 2026. Parent public commit: a845361be0a1797c7b56ee7df294c919b0974e40.

The 851-module variant was reconstructed from public sources with a documented syntax correction. A targeted replay of 34 affected modules, with the historical elaboration setting for CoefficientField, exactly reproduces the published 220,349-name proof/type closure and 12,262-module inventory.

## Full reconstruction
F28 used the pinned readable upstream revision, public RPD source overlay, Lean 4.35.0 and isolated copies of the nine pinned external dependency packages (including compiled caches). No historical GRH or RPD project binary was reused. The two public-source modules already rebuilt in F27 were preserved. All 851 project modules were compiled from public sources with a single documented syntax-only correction. The public FinalAudit ran on the fresh Main.olean: five unchanged final theorem types, 16 required dependencies reached, 14 forbidden names absent, exactly the standard axioms, no missing names. Main.olean matched the original F23 hash exactly. This does not imply transitive binary identity: 42 of 53 overlay/patched historical binaries matched and 11 differed.

## Source correction
The original published HybridClosed.lean fails to parse at the documentation comment immediately preceding a scoped variable modifier. The only source edit moves the existing variable modifier before that comment. No statement or proof body changes. Original source SHA-256: 2602c3d47b537b08f56ad0aa1094035c42dc990643f3a96a0434966fb4e13a4e. Corrected source SHA-256: b6977a7b758038c60e3df4f8aebb711589611ce30ad9220fcc2cbd2973894541. The [exact patch](../evidence/F29/HybridClosed.patch) and failed/successful logs are supplied. The inventory scopes the historical manifest match to the original source.

## Exact cause of the two-name difference
The F28 uniform build used -DmaxSynthPendingDepth=3; the original F04 compilation of CoefficientField did not. The fresh F28 closure had 220,347 names versus the 220,349 historical names. The only missing names were RPD.rpdCoefficientField._proof_4 and RPD.rpdCoefficientField._proof_5. No names were added and no shared name changed originating module. Only CoefficientField's reachable count changed (9 to 7). The historical definition uses five generated proof auxiliaries, the uniformly rebuilt one three. The omitted historical declarations have proposition types for SMulMemClass and IsScalarTower.

Using the unchanged public source and freshly compiled dependencies, two isolated compilations were performed: historical settings and F28 settings with only the pending-depth option removed. Both yielded the exact historical CoefficientField.olean SHA-256 74eb7eac17bf50a43d8dc32452d118c3272d5d2f010475c1b1a2481f6219cf24; the uniform F28 result had SHA-256 d4accbdb4f48f60e0922b5cd93b6d9dbc66c4deba66dd25ce454aef1796e0ee8. This controlled option ablation locates the cause. The audit checks the generated auxiliaries are propositions and use only ordinary axioms. The same explicit field formula is proved by reflexivity in both environments. See [semantic check](../scripts/CoefficientSemantic.lean) and recorded outputs. These checks do not claim identical proof bodies for all other declarations.

## Targeted replay
The reverse import closure of CoefficientField contains 34 project modules. F29 preserves all 851 F28 artifacts, uses a separate overlay of the 817 unaffected fresh artifacts, and uses the public-source ablation result for CoefficientField. Remaining affected consumers are rebuilt in dependency order, with no historical project binary imported. Recorded status: PASS_EXACT_PUBLIC_CLOSURE_WITH_DOCUMENTED_SYNTAX_AND_OPTION_CORRECTIONS; 34/34 affected modules completed.

The strict historical closure and module-inventory criteria were met in the corrected, option-matched replay. This is local public-source reconstruction using pinned external library caches, not a reconstruction of every external library or an independent review by another researcher.

## Boundaries
The original F25 comparison and evidence remain unchanged. The update reports the syntax defect, exact option sensitivity, and any remaining exact-match discrepancy. A matching final Main.olean alone does not establish transitive identity. Direct sequential replay is the tested reconstruction approach; the alternative one-command Lake build remains untested. External public-library binaries were reused and their pinned source revisions verified, not independently built. No independent proof of RH/GRH, external reviewer validation, or whole-proof speedup is claimed.
