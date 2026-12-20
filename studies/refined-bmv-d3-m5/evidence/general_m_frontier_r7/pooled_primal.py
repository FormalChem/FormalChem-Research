"""Jointly allow all powers of the total-sum denominator up to the specified order."""
from dual import layout
from sextic import *
def run(extra):
    sp,keys,rows=layout(6,extra,True)
    sizes=[len(s[2]) for s in sp]
    T=None
    for it in range(8):
        nz=[i for i,r in enumerate(rows) if any(r)]
        keys=[keys[i] for i in nz];rows=[rows[i] for i in nz]
        x,y,info=solve(sizes,rows,120,tolerance=1e-9)
        print(extra,it,sizes,info,flush=True)
        if info['scaled_minimum_eigenvalue']>1e-7 and info['scaled_residual']<1e-6:
            sol=recover_on_common_denominator(rows,x,sizes)
            if not sol:return
            order=[extra]*len(equations(6,extra)[0])+[j for j in range(extra) for _ in equations(6,j)[0]]
            data=[]
            for i,((wa,wc,fs),mat,ds) in enumerate(zip(sp,*sol)):
                if not mat:continue
                data.append(with_explicit_ldl(dict(power=order[i],anchor_powers=(wa,wc),features=[[[*p,c] for p,c in f.items()] for f in fs],transform=T[i] if T else None,matrix=mat,ldl_pivots=ds)))
            (HERE/f'pooled_primal_{extra}.json').write_text(json.dumps(data,default=str)+'\n');return
        if info['scaled_minimum_eigenvalue']<-1e-5 or info['scaled_residual']>1e-4:return
        cut=identify_exposer(rows,sizes,y)
        if not cut:return
        rows,T=restrict(rows,sizes,[cut[0]],T);sizes=[len(t) for t in T]
if __name__=='__main__':
    for e in map(int,sys.argv[1:]):run(e)
