"""Use the checked majorant word to recover its total by reduction modulo radix minus one."""
from functools import lru_cache
from math import factorial
from pathlib import Path
import re
from emit_tile_stages import SRC

@lru_cache(maxsize=None)
def geometry(tile,n):
    t=tile.replace('BoxMargins','BoxTile')
    text=(SRC/(t+'Source'+n+'LayoutData.lean')).read_text()
    K,L,d,p,w,*_=map(int,re.search(r'BoxSeedLayout := ⟨([\d,]+)⟩',text)[1].split(','))
    W=int(re.search(r'Major : BoxSeedLayout := \{[^}]+jetWidth := (\d+)\}',text)[1])
    return K,L,d,p,w,W

def proofs(tile,n,k):
    t=tile.replace('BoxMargins','BoxTile');record=t+'Source'+n+'Row'+str(k)
    cfg=t+'Source'+n+'Major';raw='('+record+'Raw true)';at=record+'ColumnMajorAt_checked'
    old=['  constructor']
    for routing in (cfg,cfg+'Total'):
        old.extend([f'  · rw [box_material_round {routing} {raw} {k} true _ {at}]','    decide +kernel'])
    K,L,d,p,w,W=geometry(tile,n);shift=W-((L+1)*(d+1)-1).bit_length()-2
    if shift<0:return old,None
    # The quotient of successive q bounds is L/12, so its maximum is at an endpoint.
    for l in (0,L):
        if (1<<(w+p))*K**k*L**l >= (1<<shift)*factorial(K)*factorial(L)*63**k*12**l:
            return old,None
    word=t+'MajorJet'+n+'Row'+str(k);total=record+'KeptMass'
    new=[f'  have word : {cfg}.roundedWord {raw} {k} true={word} := by',
         f'    rw [box_material_round {cfg} {raw} {k} true _ {at}]','    decide +kernel',
         f'  exact ⟨word,box_total_from_checked_word {cfg} {raw} {word} {total} ((1 <<< {shift}:Nat):Int) {k} true',
         '    (by decide +kernel) (by decide +kernel) (by decide +kernel) word (by decide +kernel)⟩']
    return old,new

def adopt(tile,n,k):
    t=tile.replace('BoxMargins','BoxTile');name=t+'Source'+n+'Row'+str(k)+'ColumnMajor'
    file=SRC/(name+'.lean');obj=SRC/'.olean_box'/(name+'.olean')
    if not file.is_file() or obj.is_file():return False
    old,new=proofs(tile,n,k)
    if new is None:return False
    text=file.read_text()
    if 'box_total_from_checked_word' in text:return False
    previous='\n'.join(old)
    if text.count(previous)!=1:raise ValueError(('expected the column replay',name))
    archive=SRC/'.olean_box'/'separate-major-total-replays';archive.mkdir(exist_ok=True)
    save=archive/file.name
    if not save.exists():save.write_text(text)
    file.write_text('import BoxPackedTotal\n'+text.replace(previous,'\n'.join(new)))
    return True
