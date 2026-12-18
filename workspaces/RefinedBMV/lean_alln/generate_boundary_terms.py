"""Emit the frozen integer monomial tables used by the Lean boundary calculation."""
from pathlib import Path
import sys
from collections import defaultdict
from math import comb

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2] / 'evidence/RefinedBMV/all_n_cubic_v3'))
from finite_form import boundary_parts,boundary_square,multiply

def emit(f, name, poly, factor):
    rows=[]
    for (m,r,u,v,x,d,z,e),c in poly.items():
        assert r==v==x==z==0 and (c*factor).denominator==1
        rows.append((-m,u,d,e,int(c*factor)))
    rows.sort()
    parts=[]
    for i in range(0,len(rows),32):
        part=f'{name}Block{i//32}'
        parts.append(part)
        f.write(f'def {part} : List SparseTerm := [\n')
        f.write(',\n'.join(f'  ⟨⟨{r},{u},{d},{e}⟩,{c}⟩' for r,u,d,e,c in rows[i:i+32])+']\n')
    f.write(f'def {name} := '+' ++ '.join(parts)+'\n\n')

with (HERE/'BoundaryTerms.lean').open('w') as f:
    f.write('import BoundarySparseData\n\nnamespace RefinedBMV.AllNCubic.BoundaryTable\n')
    for name,poly,scale in zip(('hTerms','zTerms','pTerms'),boundary_parts(),(2,4,144)):
        emit(f,name,poly,scale)
    h,z,p=boundary_parts()
    emit(f,'zSquared',multiply(z,z),16)
    emit(f,'hSquared',multiply(h,h),4)
    emit(f,'hCubed',multiply(h,h,h),8)
    emit(f,'squareTerms',boundary_square(),20736)
    f.write('set_option maxRecDepth 10000 in\ntheorem square_count : squareTerms.length = 1175 := by decide +kernel\nend RefinedBMV.AllNCubic.BoundaryTable\n')

with (HERE/'BoundaryRateTable.lean').open('w') as f:
    f.write('import BoundarySparseData\nnamespace RefinedBMV.AllNCubic.BoundaryTable\n')
    expanded=defaultdict(int)
    for (m,_,u,_,_,d,_,e),c in boundary_square().items():
        for j in range(d+1):
            expanded[m,0,u+j,0,0,0,0,d-e]+=int(c*20736)*(-1)**j*comb(d,j)
    emit(f,'rateTerms',{k:v for k,v in expanded.items() if v},1)
    f.write('set_option maxRecDepth 10000 in\ntheorem rate_count : rateTerms.length = 1245 := by decide +kernel\nend RefinedBMV.AllNCubic.BoundaryTable\n')
