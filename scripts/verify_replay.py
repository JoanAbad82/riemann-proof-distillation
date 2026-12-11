#!/usr/bin/env python3
"""Check reproduction evidence data, not Lean proof correctness."""
import hashlib,json
from pathlib import Path
P=Path(__file__).resolve().parents[1]
def load(n):return json.loads((P/n).read_text())
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
d=load('evidence/F29/reproduction.json')
for f in d['evidence_files']:assert sha(P/f['file'])==f['distributed_sha256']
r=load('evidence/F29/F28-rebuilt-artifacts.json');assert len(r)==851
c=d['coefficient_ablation'];assert c['historical_olean_sha256']==c['historical_options_olean_sha256']==c['without_only_pending_depth_olean_sha256']
assert c['uniform_option_olean_sha256']!=c['historical_olean_sha256']
assert c['same_defining_formula_by_rfl_in_both'] and c['auxiliaries_are_propositions']
h=next(v for v in load('source/source-inventory.json') if v['module']=='HybridClosed')
assert sha(P/h['file'])==h['sha256']==d['F28']['hybridclosed_compiled_source_sha256']
assert h['historical_source_sha256']==d['F28']['hybridclosed_public_source_sha256']
assert sha(P/'evidence/F29/HybridClosed.patch')==d['F28']['hybridclosed_patch_sha256']
diff=load('evidence/F29/F28-closure-comparison.json')
assert diff['fresh_count']==220347 and diff['published_count']==220349
assert set(diff['removed'])=={'RPD.rpdCoefficientField._proof_4','RPD.rpdCoefficientField._proof_5'} and not diff['added'] and not diff['changed_module']
log=(P/'evidence/F29/F28-FinalAudit.txt').read_text()
assert 'FULL_FINAL_UNION visited=220347 missing=0 AXIOMS=[Quot.sound, Classical.choice, propext]' in log and 'FINAL_FIVE_ROOTS_PASS' in log
for arm in ['fresh','historical']:assert 'SEMANTIC_CHECK_PASS' in (P/f'evidence/F29/semantic-{arm}.txt').read_text()
a=load('evidence/F29/F29-affected-artifacts.json');assert len(a)==d['F29']['completed_affected_modules']
if d['F29']['exact_closure_match']:
 x=load('evidence/F29/F29-closure-comparison.json')
 assert x['fresh_count']==x['published_count']==220349 and not any(x[k] for k in ['added','removed','module_added','module_removed']) and x['roots_match']
 assert len(a)==34
 def canon(f):return hashlib.sha256(('\n'.join(sorted(f.read_text().splitlines()))+'\n').encode()).hexdigest()
 for k in ['declarations','modules']:assert canon(P/f'evidence/F25/variant-{k}.tsv')==d['F29'][k+'_canonical_sha256']
 l=(P/'evidence/F29/F29-FinalAudit.txt').read_text()
 assert 'FULL_FINAL_UNION visited=220349 missing=0 AXIOMS=[Quot.sound, Classical.choice, propext]' in l and 'FINAL_FIVE_ROOTS_PASS' in l
print('F29_EVIDENCE_DATA_PASS',d['status'],'not a Lean execution')
