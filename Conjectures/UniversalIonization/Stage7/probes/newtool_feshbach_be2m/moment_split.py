"""One admissible third-radius moment and a rational ceiling on the separated bound."""
from fractions import Fraction as F
from math import comb,factorial
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent
U=F(-5340487529285657357740361,369386059221814466028288)
def integral(n,z):
    return F(factorial(n))/z**(n+1)

def triangle(i,a,j,b):
    # Outer integral x^i e^-ax, inner integral from 0 to x of y^j e^-by.
    return integral(j,b)*(integral(i,a)-sum(b**k*integral(i+k,a+b)/factorial(k) for k in range(j+1)))

def product(p,q):
    return [(c*d,n+m+2,a+b) for c,n,a in p for d,m,b in q]

def moment(p,k):
    return sum(c*integral(n+k,a) for c,n,a in product(p,p))

def rep(p,q,l=0,exchange=False):
    first,second=(product(p,q),product(p,q)) if exchange else (product(p,p),product(q,q))
    return sum(x*y*(triangle(i-l-1,a,j+l,b)+triangle(j-l-1,b,i+l,a))
               for x,i,a in first for y,j,b in second)/(moment(p,0)*moment(q,0))

def determinant(zeta,beta):
    s1=[(1,0,zeta)]
    s2=[(1,0,zeta/2),(-zeta/2,1,zeta/2)]
    p=[(1,1,zeta/2)]
    one=F(0)
    for orb,n in [(s1,1),(s2,2),(p,2)]:
        e=-zeta*zeta/(2*n*n)
        norm=moment(orb,0)
        one+=2*(e+(zeta-4)*moment(orb,-1)/norm
                +(e*moment(orb,2)+zeta*moment(orb,1))/(norm*beta))
    interaction=rep(s1,s1)+rep(s2,s2)+rep(p,p)+F(4,25)*rep(p,p,2)
    for a,b,l in [(s1,s2,0),(s1,p,1),(s2,p,1)]:
        interaction+=4*rep(a,b)-F(2,2*l+1)*rep(a,b,l,True)
    return one,interaction

def main():
    pair=json.loads((ROOT/'pair_ims.json').read_text())['pair'][-1]
    r=F(25);b=F(35,2)
    cost=6*F(355,113)**2/(8*(r-b)**2)
    floors=[]
    for k,inside in enumerate([0,-8,F(pair['lower'])]):
        m=6-k
        outer=-sum(max(0,4-k*b/(b+r)-F(i,2))/b for i in range(m))
        floors.append(inside+outer-cost-U)
    delta=min(floors)
    assert delta>0
    # On supp (r_(3)-25)_+, all IMS sectors have k<=2. The Agmon identity gives
    # delta <(r_(3)-25)_+^2> <= 1/2 for a bound eigenfunction E<=U.
    beta=F(16); upper_root2=F(141422,100000)
    assert upper_root2**2>2
    thomson_upper=F(3,2)+6*upper_root2
    slope_upper=12*upper_root2-21
    trials=[]
    for kernel in ['full','localized_r_le_1']:
        for eta in map(F,['0','0.25','0.5','1']):
            choices=[]
            for zi in range(20,41):
                zeta=F(zi,10);one,v=determinant(zeta,beta)
                # 0<=V_loc<=V_full; this deliberately coarse cost is a rigorous trial upper.
                spec=one+eta*v
                geo=slope_upper*r/beta+thomson_upper/r*(1-eta if kernel=='full' else 1)
                choices.append((spec+geo-U,zeta,spec,geo))
            net,zeta,spec,geo=min(choices)
            trials.append(dict(kernel=kernel,eta=str(eta),zeta=str(zeta),spectral_upper=str(spec),
                               net_upper_per_beta=str(net),net_upper_float=float(net),
                               geometry_upper_per_beta=str(geo)))
    data=dict(beta=str(beta),R1=str(b),R2=str(r),threshold=str(U),ordered_radius=3,
              sector_bounds=[str(x) for x in floors],delta=str(delta),gap_float=float(delta),
              inequality='delta*E[(r_(3)-25)_+^2] <= 1/2',
              net_upper='for any nonnegative multiplier, even dropping its negative constant',
              trials=trials)
    print(float(delta),[(x['kernel'],x['eta'],x['net_upper_float']) for x in trials])
    (ROOT/'moment_split.json').write_text(json.dumps(data,indent=2)+'\n')
if __name__=='__main__':
    main()
