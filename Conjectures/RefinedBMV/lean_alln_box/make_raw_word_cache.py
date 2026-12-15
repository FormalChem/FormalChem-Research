"""Reify a checked source contraction for use in several independent rounding proofs."""
import argparse
from functools import lru_cache
from emit_tile_stages import SRC,write_module
from make_tile_row_cache import geometry
from make_row_weights import indexed_atoms
from merged_enclosure import as_int,project
from generate_series import axis
from flint import fmpz

@lru_cache(maxsize=1)
def q_words(tile,n):
    _,L,d,w,stride,_,labels=geometry(tile,n)
    return [as_int({stride*l+j:int(v) for l,row in enumerate(axis(label,0,L,d))
                    for j,v in enumerate(row.coeffs()) if v},w) for label in labels]


@lru_cache(maxsize=1)
def fixture(tile,n,k):
    K,L,d,w,stride,betas,qs=geometry(tile,n)
    beta=[as_int({j:v for j,v in enumerate(poly[k]) if v},w) for poly in betas]
    q=q_words(tile,n)
    atoms=indexed_atoms(n);chs=[]
    for major in (False,True):
        g=[fmpz(0) for _ in qs]
        for i,j,e,z in atoms:g[j]+=(beta[i]<<(w*e))*(abs(z)*(-1)**e if major else z)
        raw=sum(a*b for a,b in zip(g,q) if a)
        entries=project(raw,w,list(range(stride*(L+1))))
        if as_int(entries,w)!=raw:raise ArithmeticError("the source radix did not represent the full row")
        chs.append(','.join(f'{i}:{v}' for i,v in sorted(entries.items())))
    return w,chs

def measure(tile,n,k,record):
    w,(s,m)=fixture(tile,n,k);tag=record+'Cached'
    write_module(tag+'Data',['BoxRowLiteral'],[f'def {tag}Signed : Int := boxRowLiteral {w} "{s}"',
        f'def {tag}Major : Int := boxRowLiteral {w} "{m}"'])
    original=(SRC/(record+'Numbers.lean')).read_text().splitlines()
    body=['set_option maxRecDepth 50000','set_option maxHeartbeats 0',
          f'theorem {tag}_signed_source : {record}Raw false={tag}Signed := by decide +kernel',
          f'theorem {tag}_major_source : {record}Raw true={tag}Major := by decide +kernel']
    i=0
    while i<len(original):
        l=original[i];i+=1
        if not l.startswith('theorem '+record+'Numbers_'):continue
        lines=[l]
        while not lines[-1].endswith(':= by'):
            lines.append(original[i]);i+=1
        stmt='\n'.join(lines).replace(record+'Numbers_',tag+'_').replace('('+record+'Raw false)',tag+'Signed').replace('('+record+'Raw true)',tag+'Major')
        body.extend(['',stmt,'  decide +kernel'])
    write_module(tag,[record+'Numbers',tag+'Data'],body)
    return tag

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('tile');p.add_argument('n');p.add_argument('k',type=int);p.add_argument('record')
    a=p.parse_args();print(measure(a.tile,a.n,a.k,a.record))
