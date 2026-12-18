"""All-n and continuum certificates using a relative enclosure of the Jensen gap."""
from ordered_gram import *
def variance(w,t):
    h=(F(0),t,F(1))
    return sum((h[i]-h[j])**2 for i,j in combinations_with_replacement(w,2))

def bounds(w,L,R,E):
    # Minimum/maximum of the convex sum of squared gaps on [L,R].
    # Repeated-label terms are zero.
    lo=hi=F(0)
    for i,j in combinations_with_replacement(sorted(w),2):
        if i==j:continue
        a,b={(0,1):(L,R),(1,2):(1-R,1-L),(0,2):(F(1),F(1))}[i,j]
        lo+=a*a;hi+=b*b
    return lo,E*hi

def blocks_and_order(m,d):
    bs,vs,eq=structure(m)
    order=[int(p) for b in bs for i,r in enumerate(b) for p in r[i:]]
    return bs,vs,eq,order

def piece(m,L,R,spread):
    bs,vs,eq,order=blocks_and_order(m,3)
    T=(L+R)/2
    mult=list(combinations_with_replacement(range(3),m))
    # exp(spread) <= 1/(1-spread); recenter by multiplying all W by 2/(1+E).
    E=1/(1-spread)
    v={w:variance(w,T) for w in mult}
    mat,info=gram(m,v)
    if mat is None:return None
    frac=[F(mat.get(i,'0'))/v[tuple(sorted(w))] for i,w in enumerate(vs)]
    # Coarser rational fractions, orbit correction keeps the exact target.
    frac=[F(round(c*100000),100000) for c in frac]
    for w,row in eq:
        j=max(row,key=row.get);frac[j]+=(m-sum(frac[i]*a for i,a in row.items()))/row[j]
    inter={w:bounds(w,L,R,E) for w in mult}
    for b in bs:
        s=len(b);mid=[[0]*s for _ in b];rad=[0]*s
        for i in range(s):
            for j in range(s):
                k=int(b[i,j]);l,h=inter[tuple(sorted(vs[k]))]
                mid[i][j]=frac[k]*(l+h)/2
                rad[i]+=abs(frac[k])*(h-l)/2
        for i in range(s):mid[i][i]-=rad[i]
        if not ldl(mid):return None
    return dict(left=str(L),right=str(R),fractions=[str(c) for c in frac])
def cover_variance(m,L,R,spread,records,depth=0):
    tile=piece(m,L,R,spread)
    if tile:
        records.append(tile);return
    if depth>=12:raise ValueError((m,L,R,spread))
    C=(L+R)/2
    cover_variance(m,L,C,spread,records,depth+1);cover_variance(m,C,R,spread,records,depth+1)
if __name__=='__main__':
    for m in map(int,sys.argv[1:]):
        for spread in (F(1,25),F(1,100),F(1,500)):
            try:
                rows=[]
                cover_variance(m,F(1,3),F(2,3),spread,rows)
                print(m,spread,len(rows),flush=True)
                (HERE/f'variance_{m}.json').write_text(json.dumps(dict(m=m,spread=str(spread),tiles=rows),separators=(',',':'))+'\n')
                break
            except ValueError as e:print('not certified',e,flush=True)
