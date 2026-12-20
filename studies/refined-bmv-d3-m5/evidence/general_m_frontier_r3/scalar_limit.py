"""Sharp projective maximum for the equal-log-gap Hessian, over all three edge moduli."""
from fractions import Fraction as Q
from itertools import combinations,permutations
import json
import sympy as sp
from certify import chart,EDGES

def run():
    x,y,z=sp.symbols('x y z')
    p=(x,y,z)
    def weight(*idx):return sum((i-j)**2 for i,j in combinations(idx,2))
    mat=sp.zeros(3)
    v=sp.Matrix([weight(i,i,*[j for j in range(3) if j!=i]) for i in range(3)])
    c=0
    for e,(i,j) in enumerate(EDGES):
        h=Q(weight(i,i,j,j),2)
        mat[i,i]+=p[e]*weight(i,i,i,j)
        mat[j,j]+=p[e]*weight(i,j,j,j)
        mat[i,j]=mat[j,i]=h*p[e]
        c+=h*p[e]**2+v[3-i-j]*p[(e+1)%3]*p[(e+2)%3]
    N=x*y*z*v.dot(mat.adjugate()*v)
    D=c*mat.det()
    t=sp.symbols('t')
    g=128*t*t+60*t-47
    def reduced(poly):
        return sp.rem(poly,g,t).expand()
    top=reduced(N.subs({x:1,y:t,z:1}))
    bot=reduced(D.subs({x:1,y:t,z:1}))
    tt=(-15+sp.sqrt(1729))/64
    assert sp.simplify(g.subs(t,tt))==0 and Q(41,100)<tt<Q(42,100)
    gap=sp.Poly(top*D-bot*N,x,y,z).as_dict()
    def sign(poly):
        q=sp.Poly(reduced(poly),t)
        if q.is_zero:return 0
        slope,intercept=q.nth(1),q.nth(0)
        # Exact algebraic sign via the isolating interval; refine if necessary.
        lo=min(intercept+slope*Q(41,100),intercept+slope*Q(42,100))
        hi=max(intercept+slope*Q(41,100),intercept+slope*Q(42,100))
        if lo>0:return 1
        if hi<0:return -1
        return int(sp.sign(sp.radsimp((intercept+slope*tt).expand())))
    count=[0,0]
    for order in permutations(range(3)):
        table={}
        for k,val in gap.items():
            a=reduced(val*t**k[1])
            for ex,j in chart(k,order).items():table[ex]=table.get(ex,0)+j*a
        for poly in table.values():
            sg=sign(poly)
            assert sg>=0, (order,poly)
            count[sg]+=1
    gamma=sp.radsimp((top/bot).subs(t,tt)).expand()
    print(json.dumps(dict(quadratic_gap_spectrum=[0,1,2],exact_maximum=str(gamma),
                          maximum_decimal=str(gamma.evalf(38)),attaining_p=["1",str(tt),"1"],
                          chart_positive=count[1],chart_zero=count[0],chart_negative=0)))

if __name__=='__main__':run()
