"""Emit integer residuals of the largest tensor leaves, independently in two bases."""
import json
from math import comb
from flint import fmpz_mat
from high_degree import TRACK, S, Q, transform, up, Cover

def affine(d,l,h,r):
    # Column k represents (l/r + x*(h-l)/r)^k times r^d.
    return fmpz_mat([[comb(k,i)*l**(k-i)*(h-l)**i*r**(d-k) if i<=k else 0
                      for k in range(d+1)] for i in range(d+1)])

def matrix(m):
    return '['+',\n'.join('['+','.join(str(x) for x in row)+']' for row in m.tolist())+']'

def leaves(panel,d):
    a,b,c,e,code=panel
    it=iter(code)
    def sub(a,b,c,e,k,l,r,m,n,depth):
        if next(it)=='0':
            yield a,b,c,e,k,l,r,m,n,depth
            return
        if depth%2==0:
            t=(a+b)//2
            yield from sub(a,t,c,e,2*k,2*l,l+r,2*m,2*n,depth+1)
            yield from sub(t,b,c,e,2*k,l+r,2*r,2*m,2*n,depth+1)
        else:
            t=(c+e)//2
            yield from sub(a,b,c,t,2*k,2*l,2*r,2*m,m+n,depth+1)
            yield from sub(a,b,t,e,2*k,2*l,2*r,m+n,2*n,depth+1)
    yield from sub(a,b,c,e,1,-1,1,-1,1,0)
    assert next(it,None) is None

def tensors(cover,panel,leaf):
    d=cover.d
    a,b,c,e,k,l,r,m,n,depth=leaf
    rhs=cover.e.floor(c,e)+a**6*cover.e.floor(a*c//Q,up(b*e,Q))//Q**6
    den,A,B,_=transform(d)
    local=affine(d,l,r,k)*cover.jet*affine(d,m,n,k).transpose()
    power=local*(-b*b)
    power[0,0]+=rhs*S*Q*k**(2*d)
    # On [0,1] the coefficient of x^j at Bernstein index i is C(i,j)/C(d,j).
    scale=int(den**0.5)
    assert scale*scale==den
    H=fmpz_mat([[comb(i,j)*(scale//comb(d,j)) for j in range(d+1)] for i in range(d+1)])
    bern=H*power*H.transpose()
    assert min(bern.entries())>=0
    return bern,power*den

def emit(d,goal,count=16):
    data=json.loads((TRACK/'cover'/f'{goal}_d{d}.json').read_text())
    cover=Cover(d,goal)
    T=fmpz_mat([[comb(d,j)*comb(d-j,i-j)*(-1)**(i-j) if j<=i else 0
                  for j in range(d+1)] for i in range(d+1)])
    panels=sorted(enumerate(data['panels']),key=lambda p:p[1][4].count('0'),reverse=True)
    name=f'M1IntD{d}G{goal.replace(".","")}'
    out=['import M1IntBernstein','set_option autoImplicit false','set_option Elab.async false',
         'set_option maxHeartbeats 200000000','set_option maxRecDepth 200000',
         'open PerdewSunSchurPSD.M1IntCore','namespace '+name,'def T : MatrixZ := '+matrix(T)]
    total=0
    for ix,panel in panels:
        cover.jet=fmpz_mat(cover.model(*panel[:4])[0])
        for j,leaf in sorted(enumerate(leaves(panel,d)),key=lambda x:-x[1][-1]):
            B,P=tensors(cover,panel,leaf)
            assert T*B*T.transpose()==P
            out.append(f'-- panel {ix}, leaf {j}, depth {leaf[-1]}')
            out.append(f'def b{total} : MatrixZ := '+matrix(B))
            out.append(f'def p{total} : MatrixZ := '+matrix(P))
            out.append(f'theorem ok{total} : certified {d+1} T b{total} p{total} = true := by decide +kernel')
            total+=1
            if total==count: break
        if total==count: break
    out.append('end '+name)
    (TRACK/'proto'/(name+'.lean')).write_text('\n'.join(out)+'\n')
    print(name,flush=True)

if __name__=='__main__':
    import sys
    emit(int(sys.argv[1]),sys.argv[2])
