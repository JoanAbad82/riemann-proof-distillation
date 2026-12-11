# Reproducibility and evidence boundaries

**Update (F28–F29, 11 December 2026):** The 851-module variant was reconstructed from public sources with a documented syntax correction. A targeted replay of 34 affected modules, with the historical elaboration setting for CoefficientField, exactly reproduces the published 220,349-name proof/type closure and 12,262-module inventory. See [the detailed report](REPRODUCTION_UPDATE.md). The original preparation and comparison records below are historical. The direct sequential replay, not the one-command Lake build, was used.


## 1. Pinned inputs and scope

Upstream: `https://github.com/lsernau/grh-lean`, commit `72fead102f663d5c7a407964a13dc0cf9d977207`, directory `grh/` (readable edition). Lean `leanprover/lean4:v4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The upstream lake manifest pins remaining dependencies. Use the original Statements and Main theorem types. Do not import Challenge.lean.

The archived F23 and F25 internal manifests were checked before the package was assembled. [evidence/provenance.json](../evidence/provenance.json) records their digests and selected file digests. The package manifest verifies only distributed files. Private archives, compiled binaries, absolute local paths, private machine identifiers and credentials are not distributed. Public logs remove the GNU time command line when it contains private paths; their original and distributed hashes are listed separately.

## 2. Reproduce the reported numerical comparisons now

Run `python3 scripts/verify_evidence.py` from any working directory. This uses only Python 3.11+ and its standard library. It verifies the package manifest, reconstructs the five-root union set counts from the two recorded declaration inventories, checks the exact differences, and derives warm timing samples, local medians and changes from the raw data. It checks the recorded audit's required/forbidden counts, roots, axiom set, and baseline/variant distinction. This is a reproducible **evidence/data check**, not a Lean proof check or fresh timing run.

## 3. Source overlay for prospective independent replay

The 50 RPD module sources are included with exact content digests and source lineage in `source/source-inventory.json`. All 48 historical source files were located; 47 match historical source manifests, one pilot (KernelProjection) lacks a matching examined historical source manifest. The two later F22 sources are verified against the frozen manifest. Thus all 50 source files are present for review. The inventory includes the pilot source and its recorded compiled hash but does not establish historical source/binary correspondence. A clean replay should settle that gap.

Three known changed original modules are represented by unified patches, with original and replacement hashes. Source inventory is not proof of complete historical provenance of all shared original-named binaries: F24 located 225 pinned-repository artifacts, 32 direct byte-identical source copies, two changed sources, and 513 artifacts without directly located source copies in the examined phase locations among the 772 original-named handover artifacts. The original sources exist upstream; do not infer that the 513 are modified. A prospective build uses pinned original sources and the three explicit patches rather than trusting those cached artifacts. Compare the resulting graph and proof closure with the evidence; investigate any mismatch rather than silently accepting it.

Use a disposable clone (not an existing working tree with changes). The following is a **prospective recipe**, not a completed clean-source build of this package:

```sh
git clone https://github.com/lsernau/grh-lean.git upstream-rpd-review
git -C upstream-rpd-review checkout --detach 72fead102f663d5c7a407964a13dc0cf9d977207
python3 scripts/prepare_overlay.py upstream-rpd-review
# The default only checks preconditions and patch applicability.
# When ready for a disposable source reconstruction:
python3 scripts/prepare_overlay.py upstream-rpd-review --apply
cd upstream-rpd-review/grh
# Use pinned Lean and Mathlib; follow upstream setup.
lake exe cache get
# Build the modified project with its added RPD library roots.
lake build Main
```

The preparation helper adds the 50 sources at grh/src, applies the three patches and appends a local RPD library declaration to Lake's configuration. It does not install software, download, compile or publish. Candidate preparation verified the exact patches against the pinned checkout, applied the overlay in a disposable local clone, checked all 50 source digests and three modified-file digests, parsed the resulting Lake TOML, and matched the static project import graph (851/851). The subsequent Lake build has not been tested. Network/cache acquisition and builds are deliberate reviewer actions, not performed during this preparation. For reproducible measurements keep environment, version, resource limits and cache state identical in both arms.

To audit the **freshly built variant**, run from its grh directory (use the actual absolute path of this package):

```sh
lake env lean -DmaxHeartbeats=4000000 --tstack=400000 /path/to/package/scripts/FinalAudit.lean
```

Expected F23 record: five root types, all 16 required names, none of 14 forbidden names, exact standard axioms, paths from all roots to `New.Data.rpd_star_inequality`. A changed closure count or failed assertion is a discrepancy to investigate; do not relax the audit to manufacture a pass.

For the original baseline use a second clean checkout of the same upstream revision without overlay. Obtain the same dependency settings and check the same five roots. The provided `FinalMetrics.lean` is adapted from the recorded F25 tool by making output paths relative; create the appropriate `baseline/` or `final-variant/` output directory in each disposable checkout's working directory and run separately under its Lake environment. That adapted export has not been executed during packaging. The recorded F25 baseline was relative to shared cached imports, not a full clean-source build; full clean replay may have additional costs. Do not present a cache-based result as independent source verification.

## 4. Benchmark protocol and limits

F25 used two isolated arm directories with identical shared cached imports. Each compiled full Edges and the exact middle source prefix ending before the colength theorem, both middle arms importing the original Edges. Order A-B-B-A for each mechanism. CPU 0, LEAN_NUM_THREADS=1, same options as upstream (including autoImplicit=false, relaxedAutoImplicit=false, maxSynthPendingDepth=3, pp.unicode.fun=true, maxHeartbeats=4000000, tstack=400000), 120 s cap, memory preflight, GNU time -v. No forced cache flush or fixed CPU frequency. Raw observations including cold executions are distributed. Use warm second runs only when zero major faults; do not claim statistical significance from two repetitions.

`ProofMetrics.lean` and `MiddleMetrics.lean` reproduce the local proof-term metrics once the corresponding benchmark module exists. The middle source extraction uses the exact prefix up to the comment "/-- The colengths add along a product." and closes LinearAlgebra and New namespaces. The local kernel replay calls `addDeclCore` with checking enabled on renamed theorem copies, with other imported proofs trusted. It is not a separate kernel or recursive checking. Direct root replay is too shallow to measure total cost. No end-to-end clean compile timing, full recursive kernel timing, or concrete algebraic algorithm runtime was established.

## 5. Remaining verification

Independent reproduction requires (i) a clean source build using the complete overlay, (ii) exact theorem-type and closure/axiom comparison, (iii) validation of the pilot source lineage and any differing upstream artifact provenance, and (iv) a compatible independent proof checker if making a stronger independent checking claim. F24's checker diagnostics were unsuccessful; they were not mathematical failures of F23. External expert review and related-work/novelty assessment are separate from formal verification.

Do not claim RH or GRH has been independently established by this project. The upstream project reports its own proof and verification; we report the effect of replacing parts of that argument within a locally checked environment.

## 6. Direct sequential reconstruction (F28–F29)

After applying the corrected overlay in a disposable upstream checkout and acquiring the pinned public dependencies, compile all project modules in the distributed static import order. Use the same options as F28 except omit -DmaxSynthPendingDepth=3 only for CoefficientField. F29 verified this change in an isolated reverse-import replay. See scripts/replay_public.py for a portable transcription; this new script has not itself been executed as a single fresh build. Do not copy historical GRH/RPD project binaries. Compare the exact two-column declaration and module inventory sets, not just counts. The historical target remains 220,349 names. The strict historical closure and module-inventory criteria were met in the corrected, option-matched replay. This is local public-source reconstruction using pinned external library caches, not a reconstruction of every external library or an independent review by another researcher.
