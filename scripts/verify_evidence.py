#!/usr/bin/env python3
"""Verify distributed files and recompute recorded data. No Lean execution."""
from pathlib import Path
import hashlib
import json
import re
import statistics

P = Path(__file__).resolve().parents[1]
def sha(f):
    with f.open("rb") as s:
        return hashlib.file_digest(s, "sha256").hexdigest()
def read_json(rel):
    return json.loads((P / rel).read_text(encoding="utf-8"))
def inventory(rel):
    result = {}
    for line in (P / rel).read_text(encoding="utf-8").splitlines():
        module, name = line.split("\t", 1)
        assert name not in result, ("duplicate declaration", name)
        result[name] = module
    return result

manifest = {}
for line in (P / "SHA256SUMS").read_text().splitlines():
    digest, rel = line.split("  ", 1)
    assert rel not in manifest and not Path(rel).is_absolute() and ".." not in Path(rel).parts
    f = P / rel
    assert f.is_file() and not f.is_symlink() and sha(f) == digest, rel
    manifest[rel] = digest
actual = {str(f.relative_to(P)).replace("\\", "/") for f in P.rglob("*") if f.is_file() and f.name != "SHA256SUMS" and "__pycache__" not in f.parts}
# Allow later additions to a repository (e.g. original Git metadata), but report manifest scope exactly.
assert set(manifest) <= actual
print(f"PACKAGE_HASHES_PASS files={len(manifest)}")

meta = read_json("evidence/provenance.json")
for f in meta["included_evidence"]:
    assert sha(P / f["file"]) == f["distributed_sha256"], f["file"]
m = read_json("evidence/F25/comparison.json")
raw = read_json("evidence/F25/build-metrics.json")
original = inventory("evidence/F25/baseline-declarations.tsv")
variant = inventory("evidence/F25/variant-declarations.tsv")
a, b = set(original), set(variant)
counts = (len(a), len(b), len(a & b), len(a - b), len(b - a))
assert counts == tuple(m[x] for x in ["original_declarations", "variant_declarations", "common_declaration_names", "original_only_names", "variant_only_names"])
assert counts == (219982,220349,219852,130,497)
assert inventory("evidence/F25/original-only.tsv") == {n:original[n] for n in a-b}
assert inventory("evidence/F25/variant-only.tsv") == {n:variant[n] for n in b-a}
print("CLOSURES_PASS original/variant/common/original_only/variant_only =", counts)
print("Global name count change = %.4f%%" % (100*(len(b)-len(a))/len(a)))
assert len(raw) == 8
for kind in ("Middle", "Edges"):
    vals = []
    for arm in ("original", "variant"):
        samples = [r for r in raw if r["kind"] == kind and r["arm"] == arm]
        assert len(samples)==2 and {r["trial"] for r in samples} == {1,2}
        warm = next(r for r in samples if r["trial"]==2)
        assert warm["major_faults"] == 0
        local = next(r for r in m["local_proof_metrics"] if r["kind"] == kind and r["arm"] == arm)
        assert statistics.median(local["kernel_ms"]) == local["kernel_median_ms"]
        vals.append(warm["wall_s"])
        print(f"{kind} {arm}: wall={warm['wall_s']:.2f}s CPU={warm['cpu_s']:.2f}s RSS={warm['rss_kib']}KiB artifact={warm['artifact_bytes']}B closure={local['closure']} kernel_median={local['kernel_median_ms']:.3f}ms")
    print(f"{kind} warm wall change: {(vals[1]/vals[0]-1)*100:.2f}%")
log = (P / "evidence/F23/final-audit.txt").read_text()
assert "FULL_FINAL_UNION visited=220349 missing=0 AXIOMS=[Quot.sound, Classical.choice, propext]" in log
assert len(re.findall(r"^REQUIRED .*: true$",log,re.M))==16
assert len(re.findall(r"^FORBIDDEN .*: false; ENV=",log,re.M))==14
assert len(re.findall(r"^ROOT_PATH ",log,re.M))==5 and "FINAL_FIVE_ROOTS_PASS" in log
assert "Exit status: 0" in log
oldstar = "New.star_inequality"
newstar = "New.Data.rpd_star_inequality"
assert oldstar in a and oldstar not in b and newstar in b and newstar not in a
helpers = ["New.exists_elementary_divisors_mod_summand", "New.card_add_card_le_mul_finrank", "New.card_le_mul_finrank_of_dual_rows", "New.exists_mul_inv_eq_mul_diagonal", "New.prod_dvd_pow_sum_card", "New.FrobeniusCycle.dvd_of_forall_dvd_mul_inv_apply"]
assert all(n in a and n not in b for n in helpers)
assert "sorryAx" not in a|b
assert not m["full_source_build_time_comparable"] and not m["full_recursive_kernel_time_comparable"]
sources = read_json("source/source-inventory.json")
assert len(sources) == 50 and len({s["module"] for s in sources})==50
assert all(sha(P/s["file"]) == s["sha256"] for s in sources)
assert len([s for s in sources if s["source_manifest_match"]])==49
assert [s["module"] for s in sources if not s["source_manifest_match"]]==["KernelProjection"]
patches = read_json("source/patch-inventory.json")
assert len(patches)==3 and all(sha(P/s["patch"])==s["patch_sha256"] for s in patches)
print("RECORDED_AUDIT_AND_SOURCE_INVENTORY_PASS")
print("RESULT: data integrity and recomputation PASS; not proof checking or independent source replay.")
