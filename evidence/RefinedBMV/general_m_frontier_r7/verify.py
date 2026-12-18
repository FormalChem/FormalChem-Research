"""Independent exact replay. No numeric, optimization or discovery code is imported."""
import argparse,json
from collections import Counter,defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product,combinations,combinations_with_replacement
from math import comb,prod,lcm,gcd
from pathlib import Path
HERE=Path(__file__).resolve().parent

GRID5_LDL = 'ldl_grid_6_5.json'

def read(n):
    path = HERE/n
    if n == GRID5_LDL and not path.exists():
        # The large derived LDL file may be absent in a source checkout.
        # Reconstruct it in memory. grid() still checks every matrix entry.
        packed = list(map(Q, read('grid_6_5.json')['grams_packed']))
        return [factor(M) for M in gram_matrices(6, 5, packed)]
    return json.loads(path.read_text())
def report(**k):print(json.dumps(k,separators=(',',':')),flush=True)
def powers(total,length):
    if length==1:
        yield (total,);return
    for first in range(total+1):
        for tail in powers(total-first,length-1):yield (first,)+tail

def factor(M):
    s=len(M);D=lcm(*(Q(x).denominator for row in M for x in row))
    A=[[int(x*D) for x in row] for row in M]
    cols=[];piv=[];prev=1
    for k in range(s):
        z=A[k][k];assert z>0,(s,k,z)
        piv.append(z)
        cols.append([A[i][k] for i in range(k+1,s)])
        for i in range(k+1,s):
            for j in range(i,s):
                a,r=divmod(z*A[i][j]-A[i][k]*A[j][k],prev)
                assert r==0
                A[i][j]=A[j][i]=a
        prev=z
    return dict(scale=D,pivots=piv,columns=cols)

def confirm(M,f):
    # Compare every entry of L diag(p_k/(scale*p_(k-1))) L^T exactly.
    # Accumulate with denominator p_(k-1)*p_k per column.
    ps=f['pivots'];cols=f['columns'];scale=f['scale']
    assert len(M)==len(ps)==len(cols) and min(ps)>0 and scale>0
    old=1
    out=[[Q(0) for _ in M] for _ in M]
    for k,(p,c) in enumerate(zip(ps,cols)):
        assert len(c)==len(M)-1-k
        a=[p,*c];den=old*p
        for i,v in enumerate(a,k):
            for j in range(k,i+1):out[i][j]+=Q(v*a[j-k],den)
        old=p
    assert all(out[i][j]==scale*M[i][j] for i in range(len(M)) for j in range(i+1))

@cache
def paths(m,d):
    # Enumerate literal paths and assign packed variables lower-triangle-row first.
    lengths=(m-1)//2
    idx={};blocks=[];words=[]
    for a in range(d):
        for c in ([a] if m%2 else range(d)):
            ps=[p for p in product(range(d),repeat=lengths) if a!=c or any(j!=a for j in p)]
            b=[[-1]*len(ps) for p in ps]
            for i,p in enumerate(ps):
                for j in range(i+1):
                    q=ps[j]
                    key=len(words)
                    words.append((a,)+p+(() if m%2 else (c,))+q[::-1])
                    idx[a,c,p,q]=idx[a,c,q,p]=b[i][j]=b[j][i]=key
            blocks.append(b)
    eq={}
    for w in product(range(d),repeat=m):
        if len(set(w))==1:continue
        vals=[]
        for k in range(m):
            r=w[k:]+w[:k]
            pair=(r[0],r[0],r[1:1+lengths],r[1+lengths:][::-1]) if m%2 else (r[0],r[m//2],r[1:m//2],r[m//2+1:][::-1])
            vals.append(idx.get(pair,-1))
        eq[w]=tuple(vals)
    return blocks,words,eq

def path_identity(m,d,x,weight):
    bs,ww,eq=paths(m,d)
    # Every labeled word, including orientations and cyclic shifts.
    for w,indices in eq.items():
        assert sum(x[i] for i in indices if i>=0)==m*weight(tuple(sorted(w))),(w,indices)
    return len(eq)

def gram_matrices(m,d,x,skip_zero=False):
    bs,ww,eq=paths(m,d)
    for b in bs:
        cols=[i for i in range(len(b)) if not skip_zero or x[b[i][i]]]
        if skip_zero:
            assert all(x[b[i][j]]==0 for i in range(len(b)) if i not in cols for j in range(len(b)))
        if cols:yield [[x[b[i][j]] for j in cols] for i in cols]

def grid(build=False):
    stats=[]
    for fn in sorted(HERE.glob('grid_*.json')):
        rec=read(fn.name);n=rec['n'];m=6;roots=list(map(Q,rec['roots']));d=len(roots)
        @cache
        def ww(s):
            x=[roots[i] for i in s]
            mon=sum(prod(y**(6*j) for y,j in zip(x,p)) for p in powers(n,6))
            return mon/(comb(n+5,5)*prod(y**n for y in x))-1
        packed=list(map(Q,rec['grams_packed']))
        count=path_identity(m,d,packed,ww)
        ff=[]
        stored=read('ldl_'+fn.name) if not build and n==6 else None
        for b,M in enumerate(gram_matrices(m,d,packed)):
            f=stored[b] if stored else factor(M)
            confirm(M,f);ff.append(f)
        if build and n==6:(HERE/('ldl_'+fn.name)).write_text(json.dumps(ff,separators=(',',':'))+'\n')
        stats.append([n,d,len(ff),sum(len(f['pivots']) for f in ff),count])
        report(check='finite_spectrum',n=n,d=d,positive_pivots=stats[-1][3],labeled_nonconstant_words=count,cyclic_residual=0,ldl_matrix_residual=0)
    return stats

def dual(pooled=False):
    for extra in range(int(pooled),4):
        rec=read(('pooled_' if pooled else '')+f'dual_6_{extra}.json');mom={tuple(w[:-1]):w[-1] for w in rec['moments']}
        @cache
        def y(w):return mom.get(min(r[i:]+r[:i] for r in (w,w[::-1]) for i in range(6)),0)
        offset=rec['constant_evaluation_offset']
        val=0
        for v in powers(6,6):
            c=-461 if v==(1,)*6 else 1
            for add in product(range(6),repeat=extra):
                val+=c*(offset+y(tuple(k+add.count(i) for i,k in enumerate(v))))
        assert val==rec['target_pairing'] and val<0
        sizes=[]
        for lev in (range(extra+1) if pooled else [extra]):
            for a,d in ([(0,0),(1,1)] if lev%2==0 else [(1,0),(0,1)]):
                fs=list(powers((6+lev-a-d)//2,4))
                @cache
                def moment(w):
                    return sum(offset+y(tuple(c+q.count(i) for i,c in enumerate(w))) for q in product(range(6),repeat=extra-lev))
                def pair(f,g):return moment((a+f[0]+g[0],f[1],f[2],d+f[3]+g[3],g[2],g[1]))
                mat=[[pair(f,g) for g in fs] for f in fs]
                ff=factor(mat);confirm(mat,ff);sizes.append(len(mat))
        report(check='pooled_polynomial_dual' if pooled else 'polynomial_dual',sum_power=extra,pairing=val,unsplit_positive_block_sizes=sizes,ldl_matrix_residual=0)
        if not pooled and extra==1:
            cols=Counter({tuple(2*a for a in v):1 for v in powers(3,6)});cols[(1,)*6]-=56
            res=sum(c*(offset+y(tuple(x+int(j==i) for i,x in enumerate(w)))) for w,c in cols.items() for j in range(6))
            assert res<0
            report(check='square_root_E36_dual',sum_power=1,pairing=res)

def verify_band():
    records=read('sextic_band.json')
    for k in range(2,7):
        pieces=[r for r in records if r['k']==k]
        p=Q(1,16);count=0;ps=0
        for row in pieces:
            L,R=map(Q,(row['left'],row['right']));assert p==L<R;p=R
            groups=row['pieces'];assert len(groups)==1 and groups[0]['sector']=='all'
            gs=groups[0]['grams'];assert len(gs)==k+1
            # Independently recover the target Bernstein coefficients from evaluations
            # at k+1 points by checking the interpolation identity, including shift.
            from math import factorial
            ww={}
            for w in combinations_with_replacement(range(3),6):
                vals=[]
                for j in range(k+1):
                    t=L+(R-L)*Q(j,k)
                    x=[(0,t,1)[i] for i in w]
                    # Use exact integer sampling of h6(s+x)-462 prod(s+x), then
                    # the closed shift coefficient h_k and elementary polynomial.
                    h=[1]+[0]*k
                    for a in x:
                        for z in range(1,k+1):h[z]+=a*h[z-1]
                    e=sum(prod(x[i] for i in inds) for inds in combinations(range(6),k))
                    vals.append(comb(11,6-k)*h[k]-462*e)
                ww[w]=vals
            size=len(paths(6,3)[1])
            mat=[([Q(g.get(str(i),0)) for i in range(size)]) for g in gs]
            # A cyclic sum on each coefficient, then interpolate the exact target.
            for w,entries in paths(6,3)[2].items():
                co=[sum(a[i] for i in entries if i>=0)/6 for a in mat]
                for j,v in enumerate(ww[tuple(sorted(w))]):
                    assert sum(comb(k,i)*j**i*(k-j)**(k-i)*c for i,c in enumerate(co))==k**k*v
            for a in mat:
                for b in gram_matrices(6,3,a,True):
                    f=factor(b);confirm(b,f);ps+=len(b)
            count+=len(gs)
        assert p==Q(15,16)
        report(check='three_level_sextic_band',shift_degree=k,intervals=len(pieces),bernstein_grams=count,positive_pivots=ps,polynomial_residual=0,ldl_matrix_residual=0)

def variance():
    for m in (5,6):
        rec=read(f'variance_{m}.json');h=Q(rec['spread']);last=Q(1,3);piv=0
        bs,words,eq=paths(m,3)
        for tile in rec['tiles']:
            L,R=map(Q,(tile['left'],tile['right']));assert L==last<R;last=R
            f=list(map(Q,tile['fractions']))
            assert path_identity(m,3,f,lambda w:1)
            inter=[]
            for w,c in zip(words,f):
                gap={frozenset((0,1)):(L,R),frozenset((0,2)):(1,1),frozenset((1,2)):(1-R,1-L)}
                pairs=[gap[frozenset((i,j))] for i,j in combinations(w,2) if i!=j]
                lower=sum(a*a for a,b in pairs);upper=sum(b*b for a,b in pairs)/(1-h)
                inter.append(sorted([lower*c,upper*c]))
            for b in bs:
                mid=[[sum(inter[i])/2 for i in row] for row in b]
                for i,row in enumerate(b):mid[i][i]-=sum((inter[j][1]-inter[j][0])/2 for j in row)
                ff=factor(mid);confirm(mid,ff);piv+=len(b)
        assert last==Q(2,3)
        report(check='all_n_continuum_relative_variance',m=m,tiles=len(rec['tiles']),spread=str(h),positive_pivots=piv,cyclic_fraction_residual=0,ldl_matrix_residual=0)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('exact assertions required')
    import sys
    for part in sys.argv[1:]:
        {'grid':grid,'build_factors':lambda:grid(True),'dual':dual,'pooled':lambda:dual(True),'band':verify_band,'variance':variance}[part]()
