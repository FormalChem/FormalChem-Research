"""Collect raw build/audit output. Strict mode requires every declared theorem's origin and audit."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import re

SRC = Path(__file__).resolve().parent
OBJ = SRC / '.olean_alln'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def modules():
    sources = {p.stem: p for p in SRC.glob('*.lean')}
    patterns = ('BoundaryPrefix[0-9]*','BoundaryRow[0-9]*','UniformAxis[0-9]*','RectangleGroup[0-9]*',
                'BoxJetCheck[0-9]*','BoxContraction[0-9]*')
    for pat in patterns:
        for p in OBJ.glob(pat+'.lean'):
            sources[p.stem] = p
    named = ['BoundaryPrefixChecks','BoxSample','StripSample','RectangleTotal','BoxJetInputs','BoxFullSample']
    named += [f'Ordered{i}' for i in (1,2,3,6,8,10,14)]
    named += [f'RectangleAnchor{i}' for i in (0,1,2,3,4,5,6,7,9,10)]
    if (OBJ/'PrefixCost.lean').exists():named.append('PrefixCost')
    for name in named:
        sources[name] = OBJ/f'{name}.lean'
    return sources

def theorems(p):
    namespace=[]
    ans=[]
    for line in p.read_text().splitlines():
        if line.startswith('namespace '):
            namespace.append(line.split()[1])
        elif line.startswith('end ') and namespace and line.split()[1]==namespace[-1]:
            namespace.pop()
        elif m:=re.match(r'^theorem ([\w\x27]+)',line):
            ans.append('.'.join([*namespace,m[1]]))
    return ans

def audited(module,src):
    log=OBJ/f'audit-{module}.log'
    if not log.exists():
        return False
    s=log.read_text()
    names=set(theorems(src))
    origin=set(re.findall(r'^\[verify_axioms\] ([\w.\x27]+): theorem/origin/type checks passed$',s,re.M))
    found={}
    for name,body in re.findall(r'^\[verify_axioms\] ([\w.\x27]+): axioms=\[([^\]]*)\]$',s,re.M):
        found[name]={a.strip() for a in body.split(',') if a.strip()}
    return bool(names) and names==origin==set(found) and all(v<=ALLOWED for v in found.values()) and s.rstrip().splitlines()[-1].startswith('[verify_axioms] PASS:')

def build_log(m):
    picks=[OBJ/f'{m}-build.log',OBJ/f'{m}.log']
    if (x:=re.fullmatch(r'Ordered(\d+)',m)):
        picks.insert(0,OBJ/f'final-ordered-{x[1]}.log')
    alias={'PackedGap':'packed-build','BoundaryGap':'expr-build','BoundaryFiniteChecks':'finite-build'}
    if m in alias:picks.append(OBJ/f'{alias[m]}.log')
    return next((p for p in picks if p.exists()),None)

def main():
    parser=ArgumentParser()
    parser.add_argument('--pending',action='store_true')
    parser.add_argument('--strict',action='store_true')
    a=parser.parse_args()
    sources=modules()
    missing=[]
    unbuilt=[]
    for m,p in sources.items():
        if not (OBJ/f'{m}.olean').is_file():unbuilt.append(m)
        elif not p.is_file() or not audited(m,p):missing.append(m)
    if a.pending:
        print(' '.join(sorted(missing)))
        return
    count=sum(len(theorems(s)) for s in sources.values() if s.exists())
    with (SRC/'verification.log').open('w') as f:
        f.write(f'modules={len(sources)} explicit_theorems={count} missing_objects={len(unbuilt)} missing_audits={len(missing)}\n')
        if unbuilt:f.write('missing_objects '+' '.join(sorted(unbuilt))+'\n')
        if missing:f.write('missing_audits '+' '.join(sorted(missing))+'\n')
        f.write('\nAccepted compile and axiom-audit output, grouped by module.\n')
        for m in sorted(sources):
            for path in [build_log(m),OBJ/f'profile-{m}.log',OBJ/f'audit-{m}.log']:
                if path and path.exists():f.write(f'\n[{path.name}]\n'+path.read_text())
        f.write('\nEarlier attempts and host measurements.\n')
        for name in ('toolchain.log','ordered-14.log','ordered-14-retry.log','ordered-14-sized.log',
                     'RectangleSample.log','RectangleAnchor8.log','BoundaryExpansion-rss-stop.log',
                     'sample-regeneration.log','fullbox-generation.log','flint-install.log'):
            path=OBJ/name
            if path.exists():f.write(f'\n[{name}]\n'+path.read_text())
    print(f'{len(sources)} modules; {count} explicit theorems; {len(unbuilt)} missing objects; {len(missing)} missing audits')
    if a.strict and (unbuilt or missing):raise SystemExit(1)

if __name__=='__main__':main()
