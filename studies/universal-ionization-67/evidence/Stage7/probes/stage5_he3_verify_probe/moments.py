from verify import *
from math import comb
rows=[[0,0,0,178,10000000],[0,0,1,178,4929841],[1,0,0,418,-620274],[0,2,0,205,4241229],[0,0,2,217,-4935316],[0,0,0,246,2874609],[0,2,1,280,-7845353],[0,0,4,358,-5410873],[0,0,1,236,1390767],[0,2,2,335,8901178],[1,0,2,254,1979844],[0,0,3,308,5663851],[2,0,3,275,119169],[3,2,0,208,33061],[0,4,1,189,3777],[1,2,1,215,-90309],[1,4,0,327,-373310],[0,2,3,390,-4522426],[0,0,2,955,-1784509],[0,0,5,416,2667120],[0,4,1,327,350977],[0,2,1,533,-687765]]
terms=[(i,j,k,Q(b,100),c) for i,j,k,b,c in rows]
def projected(terms,l):
    # Integral in r with weight r^(2+l) exp(-2r). Angular average of u^k
    # equals [(r+R)^(k+2)-|r-R|^(k+2)] / [2rR(k+2)].
    out=defaultdict(int)
    for i,j,k,a,c in terms:
        for p in range(i+1):
            for q in range(j+1):
                for u in range(k+3):
                    n=p+q+u+1+l
                    m=i+j+k+2-p-q-u-1
                    val=Q(c*comb(i,p)*comb(j,q)*(-1)**(j-q)*comb(k+2,u),2*(k+2))
                    below=1-(-1)**u
                    above=1-(-1)**(k+2-u)
                    v=val*factorial(n)/(a+2)**(n+1)
                    out[a,m]+=v*below
                    for w in range(n+1):
                        out[2*a+2,m+w]+=v*(above-below)*(a+2)**w/factorial(w)
    return {k:v for k,v in out.items() if v}

def moments(terms,den):
    def raw(k):
        # r=(s+t)/2. Only even powers of t survive.
        m={(k-l,l,0):Q(comb(k,l),2**k) for l in range(0,k+1,2)}
        return sum(integrate(mul(mul(D,m),{(i+x,j+y,h+z):Q(c*d)}),(a+b)/2)
                   for i,j,h,a,c in terms for x,y,z,b,d in terms)/den
    def proj(k,l=0):
        B=projected(terms,k)
        # Use Arb on this long double sum; all entries are exact rationals.
        return 32*sum(ball(v*w*factorial(m+n+2+l)/(a+b)**(m+n+3+l))
                      for (a,m),v in A.items() for (b,n),w in B.items())/ball(den/16)
    A=projected(terms,0)
    p=proj(0); p2=proj(2); p4=proj(4)
    gg=32*sum(integrate(mul(D,{(i,j,k):Q(c)}),(a+2)/2) for i,j,k,a,c in terms)/16
    gg2=ball(gg**2/(den/16))
    m2,m4=ball(raw(2)),ball(raw(4))
    return dict(gg2=gg2,p=p,t=1-p,m2=m2,m4=m4,p2=p2,p4=p4,
                otherq2=m2-proj(0,2),otherq4=m4-proj(0,4),q2=m2-2*p2+ball(Q(3,4))*p,q4=m4-2*p4+ball(Q(45,32))*p)
if __name__=='__main__':
    v=verify_multi(terms)
    for k,x in moments(terms,v['norm_squared_reduced']).items(): print(k,x.str(14))
