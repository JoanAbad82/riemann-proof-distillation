# Riemann Proof Distillation

**R01 — preliminary research notes, 2026-12-07.**

Independent, AI-assisted research into conceptual simplification of the announced Alpöge–Claude proof of the Riemann hypothesis. This is not a new proof, an independent certification of the upstream proof, or a claim of originality. No Lean compilation or independent formal verification has been performed by this project.

## Mathematical map

Let d be the target dimension, n the number of independent selected forms, h the main amount, m the lift-chain length, r the total remainder, E = f a (log b)^4, c a logarithmic squared Gram determinant bound, and delta an index bound.

- A: short integral source forms and controlled index (span_short_integralRamified_eq_top, indexLe_normalizedPoincare).
- B: enough translates to span almost all of the target (enough_forms).
- C: lower bound via twisted lattices, auxiliary forms, determinant ratios and arithmetic heights (integral_forms_long).
- Comparison: star_inequality bounds m r by f a (log b)^5 using parameter estimates.
- Analytic reduction: OneSidedBound connects the arithmetic bound to exclusion of zeros right of the critical line; classical RH is the trivial-character case.

A and B supply c <= n(h - m r + E). C supplies d(h - 3E) <= c + 2 delta. Thus n m r <= (n-d)h + (3d+n)E + 2 delta. For h >= 0, E >= 0, delta >= 0 and d/2 <= n <= d with d > 0, m r <= 7E + 4 delta/d. The final bound uses additional upstream parameter estimates. This is a restatement of the existing comparison, not a new proof.

## RPD-H001 — open research question

The weaker interface c + 2 delta >= n h - 3d E suffices for the same relaxed comparison. Could an independent arithmetic proof of this weaker statement avoid or reduce completion to a full basis? This is a question, not an established simplification. Original C assumes n >= (1 - 4/b^2)d; we do not assume that this hypothesis can be removed.

Initial dependency targets: exists_span_isAuxiliaryForm_eq_top, exists_hasSmallRatios_heightLe_liftDeterminant_div, heightLe_chainDeterminant_one_div, TwistedLattice.covolume_add_index_nonneg.

## References and related work

- Levent Alpöge and Claude, announced proof; shortened formal development by Luke Sernau and collaborators: [guide](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md), [index](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md).
- [LongForms.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean), [TwistedLattice.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean), [MainInequality.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean), [ShortAndEnough.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean).
- Michael O. Rubinstein, [An Outline of the Shortened Proof of the Riemann Hypothesis](https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf), v1.5.7, 29 November 2026, sections 9–10 and 14 (mutable URL).
- [Lean community development](https://github.com/leanprover-community/riemann-hypothesis), [Jimmie Adriazola's reconstruction](https://github.com/jimjamzola/RH-Alpoge-Reconstruction), [RH Lean Roadmap](https://rh-lean-roadmap.github.io/rh-lean-roadmap/).

We aim to complement, not duplicate, existing exposition and formal refactoring. Priority is a demonstrably sufficient, mathematically simpler replacement for a particular lemma; line count is not a primary success metric. Related-work coverage is preliminary.

## Reproducibility and license

Canonical source commit: `72fead102f663d5c7a407964a13dc0cf9d977207`. Initial source inspection is static; formal dependency extraction and verification remain pending. Research notes distinguish algebraic deductions, conjectural arithmetic replacements and machine-checked results. Original contributions are licensed under Apache-2.0; third-party material retains its original license and attribution. No upstream source is redistributed here.
