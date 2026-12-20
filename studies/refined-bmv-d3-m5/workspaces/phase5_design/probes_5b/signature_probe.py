"""Collect elaborated type signatures and transitive axiom lists in a fresh temporary build."""
import json
import re
from lean_probe import BASE, HERE, run

core = ['Foundation', 'ArakiLiebThirring']
local = ['Interfaces', 'Schur', 'Walk', 'WalkBridge', 'Quadratic', 'Energy', 'Unordered', 'Spectral']
prelude = (HERE/'Narrow.lean').read_text().split('open Matrix')[0]
files = []
theorems = []
for name in core + local:
    path = (BASE/'lean' if name in core else HERE)/(name+'.lean')
    src = path.read_text()
    if name == 'Foundation':
        src = prelude + src.removeprefix('import Mathlib\n')
    if name in local:
        theorems += re.findall(r'^theorem (\w+)', src, re.M)
    files.append((name,src))
cmds = ['import '+name for name in local] + [
    'open RefinedBMV RefinedBMV.Probe5B',
    '#check RefinedBMV.wordAvg', '#check RefinedBMV.ConjectureE', '#check RefinedBMV.ConjectureL',
    '#check RefinedBMV.Probe5B.TargetR3', '#check RefinedBMV.Probe5B.TargetR5']
for th in theorems:
    cmds.extend(['#check RefinedBMV.Probe5B.'+th, '#print axioms RefinedBMV.Probe5B.'+th])
files.append(('Elaborated','\n'.join(cmds)+'\n'))
info=run(files, frozen=False)
if any(m['exit'] for m in info['modules']):
    raise SystemExit(1)
(HERE/'signatures.json').write_text(json.dumps(info,indent=2,ensure_ascii=False)+'\n')
