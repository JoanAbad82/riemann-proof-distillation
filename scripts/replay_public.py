#!/usr/bin/env python3
"""Portable transcription of F28 settings and F29 exception, not executed as a single fresh build.
Run from the prepared disposable upstream grh directory with pinned public dependencies.
Requires Python 3.11+ and the pinned Lean/Lake already on PATH.
"""
import os,subprocess
from pathlib import Path
RPD=Path(__file__).resolve().parents[1]
U=Path.cwd()
B=U/'.lake/build/lib/lean'
assert (U/'src/Main.lean').is_file()
assert not list(B.rglob('*.olean')), 'Use a fresh project build directory'
env=os.environ.copy()
for key in ['LEAN_PATH','LEAN_SRC_PATH']:env.pop(key,None)
env['LEAN_NUM_THREADS']='1'
order=(RPD/'source/static-import-order.txt').read_text().splitlines()
assert len(order)==len(set(order))==851
for m in order:
 f=Path(m.replace('.','/'))
 a=B/f.with_suffix('.olean');a.parent.mkdir(parents=True,exist_ok=True)
 opts=['-DautoImplicit=false','-DrelaxedAutoImplicit=false','-Dpp.unicode.fun=true','-DmaxHeartbeats=4000000','--tstack=400000']
 if m!='CoefficientField':opts.append('-DmaxSynthPendingDepth=3')
 print('Compile',m,flush=True)
 subprocess.run(['lake','--no-cache','env','lean',*opts,'-R','src','-o',str(a),str(U/'src'/f.with_suffix('.lean'))],env=env,check=True,timeout=900)
 assert a.is_file()
subprocess.run(['lake','--no-cache','env','lean','-DmaxHeartbeats=4000000','--tstack=400000',str(RPD/'scripts/FinalAudit.lean')],env=env,check=True,timeout=300)
(U/'final-variant').mkdir()
subprocess.run(['lake','--no-cache','env','lean','-DmaxHeartbeats=4000000','--tstack=400000',str(RPD/'scripts/FinalMetrics.lean')],env=env,check=True,timeout=300)
for k in ['declarations','modules']:
 a=set((U/'final-variant'/f'{k}.tsv').read_text().splitlines())
 b=set((RPD/'evidence/F25'/f'variant-{k}.tsv').read_text().splitlines())
 assert a==b,(k,'exact historical inventory mismatch',len(a),len(b))
print('EXACT_HISTORICAL_INVENTORIES_MATCH')
