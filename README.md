# Riemann Proof Distillation

**Research snapshot F23–F25 | reproduction update F28–F29, 11 December 2026**

AI-assisted research into the mathematical structure of the announced Alpöge–Claude proof of the Riemann hypothesis, using the readable Lean development at the pinned upstream revision. Our objective is to identify which constructions are necessary and which can be replaced by more direct arguments.

> This is a derivative research artifact, not a new independent proof of RH or GRH, a claim of priority, or a statement of mathematical community acceptance. The reported formal checks are local and reuse compiled dependencies. External mathematical review and independent rebuilding of external libraries remain outstanding. See the reproduction update.

## Public-source reproduction update (F28–F29)

The 851-module variant was reconstructed from public sources with a documented syntax correction. A targeted replay of 34 affected modules, with the historical elaboration setting for CoefficientField, exactly reproduces the published 220,349-name proof/type closure and 12,262-module inventory.

The strict historical closure and module-inventory criteria were met in the corrected, option-matched replay. This is local public-source reconstruction using pinned external library caches, not a reconstruction of every external library or an independent review by another researcher.

See the [reproduction report](docs/REPRODUCTION_UPDATE.md) and [recorded evidence](evidence/F29/reproduction.json). The original F23/F25 measurements below are historical.

## Main result

F23 integrates alternative arguments into the existing proof chain, retaining the original statements and numerical bounds. In the recorded Lean environment, all five final RH/GRH declarations were accepted. An audit of their combined proof/type dependency closure found exactly the standard axioms `propext`, `Classical.choice`, and `Quot.sound`, with no reachable `sorryAx`. Each final declaration reaches our alternative main inequality, `New.Data.rpd_star_inequality`, without reaching the original `New.star_inequality`.

The mathematical contribution is scoped: a direct rational normalization and selected-image index argument; a spectral contraction-based selection of independent forms; a restricted index interface for the determinant comparison; and two arithmetic replacements using truncated pivots and maximal minors. Six original auxiliary edge lemmas are absent from the final closure. The original theta-lift chain, seesaw, substantial arithmetic and analytic machinery, and some uses of Hermite, Smith and Nakayama remain.

Read the [technical report](docs/TECHNICAL_REPORT.md) for precise statements, constructions and limitations.

## Evaluation: F25

The relative baseline uses the same pinned upstream revision, toolchain, five final roots and shared cached dependencies. It rebuilds the affected original modules in isolation. It is not a clean independent reconstruction of the entire proof.

| Metric | Original baseline | F23 variant |
|---|---:|---:|
| Reachable declaration names (union of five roots) | 219,982 | 220,349 |
| Original-only / variant-only names | 130 | 497 |
| Project modules imported | 803 | 851 |
| Project main .olean bytes (excluding sidecars) | 2,364,532,440 | 2,386,206,232 |
| F17 warm compilation, seconds | 5.65 | 7.14 |
| F18 warm compilation, seconds | 10.54 | 16.87 |

F17 reduces its local theorem's reachable declaration count from 30,075 to 26,117, but local kernel replay is slower. F18 increases its local closure and measured checking cost. The global closure grows by 367 names (+0.1668%). These results support structural replaceability, **not** global simplification or computational acceleration. No comparison of whole-proof clean build time or recursive kernel checking time is claimed.

## Inspect and reproduce

- [Technical report](docs/TECHNICAL_REPORT.md): what changed and what did not.
- [Reproducibility](docs/REPRODUCIBILITY.md): pinned inputs, evidence checks, source overlay and remaining provenance gaps.
- [Evidence](evidence/README.md): recorded audit output, raw benchmark data and dependency inventories.
- [Source overlay](source/README.md): 50 RPD modules and three patches against the pinned readable edition.
- [Attribution and license](NOTICE): upstream proof, AI assistance, Lean and Mathlib; see [LICENSE](LICENSE).
- [Original R01 notes](history/R01.md): preserved historical snapshot; statements about verification reflect the earlier date.

To check the packaged data and integrity without Lean, run with Python 3.11+:

```sh
python3 scripts/verify_evidence.py
```

This verifies file hashes and reported metrics, not mathematical proof correctness. The source inventory contains all 50 RPD module sources, and the static import graph matches the recorded 851 project module names. The initial publication supplied the overlay for prospective reproduction. The update reports the subsequent public-source reconstruction and its exact limits. Please do not interpret a successful data check as independent formal certification.

## Pinned references

- [Readable upstream development, commit 72fead102f663d5c7a407964a13dc0cf9d977207](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh), including [GUIDE](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md), [INDEX](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md) and [NOTICE](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/NOTICE).
- [Alpöge's remark](https://alpo.ge/remark.pdf), linked by the upstream README.
- [Lean 4 v4.35.0](https://github.com/leanprover/lean4/tree/v4.35.0); [Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679).

Project coordination: Joan Abad Batalla (JoanAbad82). Research, formalization and audits are AI-assisted with ChatGPT; no claim that a human has independently reviewed every argument. Original contributions are offered under Apache-2.0; upstream and dependency notices remain applicable.
