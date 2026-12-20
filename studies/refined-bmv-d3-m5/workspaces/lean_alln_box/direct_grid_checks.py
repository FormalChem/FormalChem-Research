"""Certify the numerical divisions with shared scales and local q-column literals."""
import re
from math import factorial
from emit_tile_stages import SRC,write_module

def replace_blocks(tile,n,k,mode,starts=None):
    t=tile.replace('BoxMargins','BoxTile');rec=t+'Source'+n+'Row'+str(k);z=rec+'Grid'+mode
    c=t+'Source'+n+'Config';layout=(SRC/(t+'Source'+n+'LayoutData.lean')).read_text()
    K,L,d,p,w,stride,jw,step=map(int,re.search(r'BoxSeedLayout := ⟨([\d,]+)⟩',layout)[1].split(','))
    base=(1<<p)*K**k;denom=factorial(K)*factorial(L)*63**k
    raw=z+'Raw';out=z+'Rounded';mode_b='true' if mode=='Major' else 'false'
    begin=list(range(0,L+1,32)) if starts is None else starts
    restore=SRC/'.olean_box'/'full-grid-division-checks';restore.mkdir(exist_ok=True)
    for start in begin:
        name=z+'Checks'+str(start);pold=SRC/(name+'.lean')
        if not (restore/pold.name).exists() and pold.is_file():(restore/pold.name).write_bytes(pold.read_bytes())
        body=['set_option maxHeartbeats 0','set_option maxRecDepth 50000']
        for i in range(start,min(start+32,L+1),8):
            ns=min(8,L+1-i);props=[];proofs=[]
            for l in range(i,i+ns):
                nval=hex(base*L**l);dval=hex(denom*12**l)
                args=f'{raw}{l}.1 {out}{l} {raw}{l}.2 {nval} {dval} {k} {l} {mode_b}'
                props.append(c+'.checkedColumn '+args)
                proofs.append(f'box_checked_column {c} '+args)
            pr=z+'Block'+str(i)
            body.extend([f'private theorem {pr} : '+' ∧\n    '.join(props)+' := by decide +kernel',
                f'theorem {z}Rows{i} : ∀ j : Fin {ns}, {z}CellAt ({i}+j.val) := by',
                '  intro ⟨j,hj⟩','  interval_cases j'])
            for j,e in enumerate(proofs):
                pick='.2'*j+('.1' if j+1<ns else '')
                body.append('  · exact '+e+' '+pr+pick)
        write_module(name,[z+'Check','BoxCachedDivision','Mathlib.Tactic.IntervalCases'],body)

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('tile');p.add_argument('factor');p.add_argument('k',type=int)
    p.add_argument('mode',choices=['Signed','Major']);p.add_argument('starts',nargs='*',type=int)
    a=p.parse_args();replace_blocks(a.tile,a.factor,a.k,a.mode,a.starts or None)
