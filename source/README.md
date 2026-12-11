# Source review overlay

This directory contains 50 RPD module sources (exact bytes) and three unified patches for the readable upstream edition. The patches explicitly mark modifications to upstream files; original copyright and attribution are retained in the root NOTICE and third_party/upstream directory. The inventory includes original, replacement and recorded compiled hashes. No upstream or RPD compiled binary is distributed.

The source bytes have been checked, including the 48 historical modules recovered from earlier phases and two F22 modules. 49/50 source hashes match the respective historical source manifests. The remaining source, KernelProjection, is present with its observed hash and historical compiled hash, but historical source/binary correspondence is not established.

The three patches pass git apply --check against the pinned checkout. An offline disposable clone test of prepare_overlay.py --apply confirmed exact bytes for the 50 sources and three patched files, only expected changes, and valid Lake TOML. No Lean build was performed. The static import order and closure check are an additional inventory comparison, not a clean build or evidence of source/binary equivalence. A source build with the prospective overlay/Lake configuration has not been run. Read ../docs/REPRODUCIBILITY.md for the required reproduction steps and provenance limitations.

In particular, Edges.lean and ElementaryDivisorTheorem.lean contain the exact F20 changes; OneSidedBound.lean has the exact F23 import/call substitution. All other original source files are supplied by the pinned upstream checkout, not redistributed here. The selected compiled environment used in F23 had historical cached dependencies; do not assume all of those have been independently linked to sources.

## F28–F29 update

HybridClosed is corrected syntactically; both historical and current source hashes are recorded. The historical 49/50 manifest correspondence refers to the original source snapshot. All 50 sources and three original-source patches remain present. See ../docs/REPRODUCTION_UPDATE.md for subsequent reconstruction and exact limits.
