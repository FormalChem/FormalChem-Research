"""Universal power upper bound by exact signs of shell-trial polynomials.
The logarithmic exponent ranges over the entire half-line via X=(27/25)^(s-1).
"""
from fractions import Fraction as F
from math import factorial, comb
import json
from pathlib import Path
def check():
    data=json.loads(Path('weight_trials.json').read_text())
    b=F(27,25)
    assert F(data['q'])==b
    degs=data['angular_degrees_signed']
    nr=data['radii']
    def moments(k,l):
        m=abs(k)
        return (F(factorial(m)*factorial(m+1),factorial(m-l)*factorial(m+l+1))*
                (-1 if k<0 and l%2 else 1)) if l<=m else F(0)
    nl=max(map(abs,degs))+1
    moments=[[moments(k,l) for l in range(nl)] for k in degs]
    def trial(masses):
        counts=[round(x*10**8) for x in masses]
        mass=[[F(a,sum(counts)) for a in counts[i:i+len(degs)]] for i in range(0,len(counts),len(degs))]
        M=[[sum(a*m[l] for a,m in zip(row,moments)) for l in range(nl)] for row in mass]
        n=[sum(b**min(0,i-j)*sum(M[i][l]*M[j][l]*b**(-abs(i-j)*l) for l in range(nl))
               for j in range(nr)) for i in range(nr)]
        return n,[row[0] for row in M],counts
    trials=[trial(x) for x in data['trial_masses']]
    # For sup over [1,infty), let z=1/X. Reverse coefficients and check [0,1].
    def bern(n,d,q):
        a=[q*y-x for x,y in zip(reversed(n),reversed(d))]
        return [sum(a[j]*F(comb(k,j),comb(nr-1,j)) for j in range(k+1)) for k in range(nr)]
    def cover(q,depthmax=15):
        def bisect(polys,lo,hi,depth):
            for i,p in enumerate(polys):
                if min(p)>=0: return [[str(lo),str(hi),i]]
            if depth==depthmax:return None
            left=[]; right=[]
            for p in polys:
                rows=[p]
                while len(rows[-1])>1:
                    v=rows[-1]
                    rows.append([(a+b)/2 for a,b in zip(v,v[1:])])
                left.append([v[0] for v in rows]); right.append([v[-1] for v in reversed(rows)])
            mid=(lo+hi)/2
            L=bisect(left,lo,mid,depth+1)
            if L is None:return None
            R=bisect(right,mid,hi,depth+1)
            return L+R if R is not None else None
        return bisect([bern(n,d,q) for n,d,c in trials],F(0),F(1),0)
    # Select trial ceiling on a fine grid, then prove the rounded value on every real X.
    import numpy as np
    z=np.linspace(.0001,1,3000)
    vals=[]
    for n,d,c in trials:
        # Discard the common leading zero powers in z (zero outer populations).
        i=max(i for i,x in enumerate(d) if x)
        vals.append(np.polyval(list(map(float,n[:i+1])),z)/np.polyval(list(map(float,d[:i+1])),z))
    q=F(int(np.ceil(np.max(np.min(vals,axis=0))*10000)),10000)
    while True:
        proof=cover(q)
        if proof is not None:break
        q+=F(1,10000)
    out={'all_s_ge_1_upper':str(q),'inverse_lower':str(1/q),'radius_ratio':str(b),
         'coordinate':'z=(27/25)^(1-s)','signed_angular_degrees':degs,
         'bernstein_intervals':proof,'counts_by_trial':{i:trials[i][2] for _,_,i in proof}}
    out['integer_power_trial_upper']={}
    for s in (3,4,5,6):
        X=b**(s-1)
        powers=[X**j for j in range(nr)]
        value,i=min((sum(a*x for a,x in zip(n,powers))/sum(a*x for a,x in zip(d,powers)),i)
                    for i,(n,d,c) in enumerate(trials))
        bound=F(-((-value.numerator*10**6)//value.denominator),10**6)
        out['integer_power_trial_upper'][s]={'upper':str(bound),'trial':i}
        out['counts_by_trial'][i]=trials[i][2]
    Path('ceiling.json').write_text(json.dumps(out,indent=2)+'\n')
    print('all-power ceiling',q,1/float(q),len(proof))

if __name__=='__main__':check()
