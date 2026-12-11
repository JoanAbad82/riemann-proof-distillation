# Recorded evidence

F23/final-audit.txt contains the final five-root Lean audit, with private path information removed from the timing command. F25/ contains the complete raw comparison JSON, all eight build observations, both final proof/type declaration and module inventories, set differences, final audit output and local proof metrics. The timing logs retain cold samples as well as warm samples.

provenance.json gives original internal and distributed SHA-256 digests, marking any private path redaction and the portable metrics-export adaptation. The internal manifests identify archived evidence; they do not imply that undistributed artifacts are available publicly. The package SHA256SUMS covers every distributed file, including exact source bytes. Run scripts/verify_evidence.py to check the data and reproduce the reported counts and median values, without executing Lean.

These are records of local checks, not a clean independent reconstruction or peer review. No compiled Lean artifacts or original private execution paths are distributed.

## Reproduction update

F29/ contains reconstruction records, the exact correction patch, option-ablation results and term/axiom checks. Historical F23/F25 records remain unchanged. Run scripts/verify_replay.py for the update data checks; this does not execute Lean.
