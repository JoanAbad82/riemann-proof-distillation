# Technical report — F23 integration and F25 comparison

## Scope and status

We study the readable edition of the announced Alpöge–Claude argument at upstream commit `72fead102f663d5c7a407964a13dc0cf9d977207`, not a different proof or its compact edition. The objective is mathematical distillation, not merely fewer lines. F23 is a frozen local integration milestone. F25 is a bounded relative comparison. No claim is made of independent proof, priority, external validation or reduction of total mathematical complexity.

## Mathematical contributions

**A — explicit normalization and selected images (F06, F14, F22).** Let $g_p$ denote the explicit gain exponent, obtained by rounding down the difference of the original gain and allowed loss. Replace the opaque choice of error in the original normalized Poincaré construction by a rational factor given by the product of $p^{-g_p}$ over its finite support. The actual local supplier yields a submodule of colength exponent $j \leq \mathrm{allowedLoss}(p)\,\dim(\mathrm{SourceForm})$ and a gauge bound. Transport the colength to the integral ramified source, normalize the chain using the explicit exponent, project to good forms, then push it through the actual lift. At a place and its conjugate use the same selected twist; the two carrying matrices need not coincide. Integral translations extend the identity-image estimate. The original local arithmetic supplier and seesaw are still required.

**B — selection by spectral saturation and contractions (F13).** For the explicit Poincaré images, clip the positive operators $A_s A_s^*$ at identity and use the original near-isometry and second moment estimates. Spectral cutoff of their average and contraction products select a family with the original numerical guarantees: if $d$ is target dimension, $r$ is ramified source dimension, then the selected translates have total source count at most $5d\log(1+2b^2)$, and span dimension at least $(1-4/b^2)d$. This replaces the original spread/greedy selection at the entry point; it does not eliminate the original moment estimates.

**C — actual-image determinant interface (F06).** Rather than request a common index bound over all twists, require determinant-loss bounds for the actual selected independent family $y$ at each place and conjugate. For $n\ge(1-4/b^2)d$, with total index allowance $\delta$, the comparison gives
```
d (mainAmount - 3 f a (log B)^4) <= covolumeBound + 2 delta.
```
Auxiliary completion, height and determinant-ratio estimates remain. The restricted interface is not a proof of a stronger uniform arithmetic estimate.

**F17 — truncated elimination.** For the rectangular residual $D=(I-QR)B$ with $RQ=I$, choose a nonzero pivot dividing all entries, normalize its column, clear the pivot row and recurse until the remaining entries are divisible by the prescribed modulus. Independence of normalized pivot residues gives the original cardinality bound. A unit-determinant matrix absorption argument replaces the former local Nakayama-based absorption. The public signatures of the middle and absorption lemmas remain unchanged. The actual proof reaches neither the former Smith machinery nor Nakayama in the scoped middle/absorption closure, not in the entire proof.

**F18 — determinant/minor factorization.** Use weighted independent rows selected by depth, choose a maximal minor with minimum valuation (dividing every full minor), and apply Cramer factorization to obtain the original factorization and determinant divisibility. The degenerate case is handled by augmenting a spanning independent subfamily to full rank. The exact original endpoint signature and bound are preserved. Hermite/Smith are absent from the scoped replacement endpoint; other library dependencies remain.

These replacements are included in [the source overlay](../source/README.md). The summaries above are explanations of locally checked results, not stand-alone proofs or claims of novel techniques.

## Integration and formal evidence

F22 proves `New.Data.rpd_star_inequality` on the original Parameters and Data, with no additional local-image or seesaw hypotheses:

```
m * totalRemainder <= f * a * logB ^ 5
```

It derives the common nonzero seesaw scalar from the original seesaw identity and uses the certified local arithmetic supplier. F23 changes the import and call in `OneSidedBound.lean` to use `CompleteTerminal` and `D.rpd_star_inequality`. The eleven other newly compiled original consumer modules are byte-identical to upstream.

The five original final declarations (unchanged types) are:

| Declaration | Type |
|---|---|
| riemannHypothesis | RiemannHypothesis |
| riemannZeta_eq_zero_re | RiemannZetaZerosOnLine |
| LFunction_ne_zero_of_half_lt_re | DirichletLNonvanishingRightOfHalf |
| LFunction_eq_zero_re | DirichletLZerosOnLine |
| LFunction_eq_zero_re_of_isPrimitive | PrimitiveDirichletLZerosOnLine |

F23's recorded audit of the union of proof and type dependencies: 220,349 reachable declaration names; zero missing; 16 required dependencies reached; 14 forbidden names absent; exact axiom set `Quot.sound`, `Classical.choice`, `propext`. Each root has a path to the replacement through `New.grh` and `New.Data.primeRemainder_le`. The original main inequality, original A/B/C entry points and `sorryAx` are absent from this closure. This is a local check against the imported compiled environment, not an independent clean-source replay. The full audit output and code are included.

The six original auxiliary declarations absent from the F23 closure, and reached in F25's original baseline:

- `New.exists_elementary_divisors_mod_summand`
- `New.card_add_card_le_mul_finrank`
- `New.card_le_mul_finrank_of_dual_rows`
- `New.exists_mul_inv_eq_mul_diagonal`
- `New.prod_dvd_pow_sum_card`
- `New.FrobeniusCycle.dvd_of_forall_dvd_mul_inv_apply`

Hermite, Smith and Nakayama occur elsewhere in the final closure. Their global elimination is not claimed.

## F25 measurements

See [raw comparison](../evidence/F25/comparison.json), [build samples](../evidence/F25/build-metrics.json) and [benchmark protocol](REPRODUCIBILITY.md). All times are observed local runs, not guarantees. The comparative arms use the same machine (Intel Core i5-14400F, Linux x86-64 in WSL 2), Lean 4.35.0, Mathlib revision and one CPU. Two repetitions in order A-B-B-A; cache not flushed, CPU frequency not controlled. Report second runs with zero major page faults, and retain every first-run sample. The original Edges cold run had 113,604 major faults and took 36.90 s, so comparing that run against the warm variant would be misleading.

| Local mechanism | Metric | Original | Variant |
|---|---|---:|---:|
| F17 middle | Compilation wall (s) | 5.65 | 7.14 |
| | CPU (s) | 5.70 | 7.20 |
| | Peak RSS (KiB) | 6,824,772 | 6,846,372 |
| | Main .olean (bytes) | 1,025,016 | 1,921,624 |
| | Reachable names | 30,075 | 26,117 |
| | Local theorem value syntax occurrences | 1,225,341 | 1,935,738 |
| | Median kernel replay (ms) | 89.651 | 115.217 |
| F18 Edges | Compilation wall (s) | 10.54 | 16.87 |
| | CPU (s) | 9.99 | 17.09 |
| | Peak RSS (KiB) | 6,877,892 | 6,934,176 |
| | Main .olean (bytes) | 2,598,800 | 4,194,960 |
| | Reachable names | 27,430 | 32,651 |
| | Local theorem value syntax occurrences | 2,519,374 | 170,171,329 |
| | Median kernel replay (ms) | 96.345 | 220.592 |

The middle benchmark uses exact source prefixes through the target theorem and the same original Edges artifact in both arms. Edges uses complete original and modified files. Compilation time includes process startup, imports, elaboration, checking and serialization. Kernel replay checks renamed copies of the local reachable theorem values in an existing environment, with imported dependencies trusted. Syntax occurrences count repeated expression subtrees; they are neither physical lines, DAG nodes nor mathematical steps. The five direct final proof terms have the same small syntax sizes and trivial checking costs, which are not representative of the full proof.

The full relative baseline compiled eleven affected original modules (including the original Edges artifact reused from the benchmark) with the other cached imports shared. Both arms have the same five root types and standard axiom set. Common names: 219,852; original-only: 130; variant-only: 497; net +367 (+0.1668%). Names do not establish equality of proof bodies, and private names can change. Project-only .olean totals grow by approximately 0.92%; sidecars and libraries excluded. Three directly modified full files grow from 2,332 to 2,949 physical lines. No percentage reduction in mathematical complexity is inferred.

## Interpretation and limitations

A mathematically direct construction can require a larger formal proof. F17 may reduce explicit algebraic work when few pivots are necessary, but no complete operation-count advantage against optimized Smith factorization is established. F18's search for a suitable minor may be combinatorially expensive. The noncomputable Lean proofs are not executable implementations of these algorithms. F17/F18 local compilation and local kernel replay regress; A/B/C are not individually benchmarked.

We have established structural alternatives and local end-to-end integration, not a shorter global proof or speedup. The original auxiliary completion and much of the automorphic, p-adic, adelic and analytic machinery remain. F16's conventional covolume improvement is outside the certified F23 numerical bound. The original source provenance of some shared compiled modules has not been independently established, and the historical pilot module has a source-manifest gap. No clean reconstruction, independent kernel verification of F23, peer review, or originality claim is made. The evidence records what was checked; it cannot substitute for external review.

## Subsequent reproducibility update (11 December 2026)

The 851-module variant was reconstructed from public sources with a documented syntax correction. A targeted replay of 34 affected modules, with the historical elaboration setting for CoefficientField, exactly reproduces the published 220,349-name proof/type closure and 12,262-module inventory.

The strict historical closure and module-inventory criteria were met in the corrected, option-matched replay. This is local public-source reconstruction using pinned external library caches, not a reconstruction of every external library or an independent review by another researcher. See [the reproduction report](REPRODUCTION_UPDATE.md). The F25 measurements remain historical; no new mathematical improvement or whole-proof acceleration is claimed.
