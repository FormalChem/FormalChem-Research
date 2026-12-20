"""Lower comparison on the continuum ball, with a rational piecewise-FEM Sturm count.
Works also on the complement of the doubly occupied Dirichlet nuclear 1s.
"""
import json
from fractions import Fraction as F
from functools import lru_cache
from math import comb,floor,ceil
from pathlib import Path
import numpy as np
from scipy.linalg import eigh_tridiagonal

ROOT=Path(__file__).resolve().parent
SCALE=10**20

def aux(n,radius):
    # A positive density in the Laplace transform of 1/(r+s). Masses are free dual parameters.
    return [(F(2),F(2,5)),(F(2),F(2)),(F(n-4),F(radius,2))]

def constant(charges):
    return sum(c*d/(a+b) for c,a in charges for d,b in charges)/2

def estimate(n,radius,theta,l,levels=3):
    size=3200
    h=radius/(size+1)
    x=h*np.arange(1,size+1)
    a=1-float(theta)
    v=a*l*(l+1)/(2*x**2)-(4*a+0.25)/x
    for c,s in aux(n,radius):
        v+=float(c)/(x+float(s))
    return eigh_tridiagonal(v+a/h**2,np.full(size-1,-a/(2*h**2)),
                            select='i',select_range=(0,levels-1),eigvals_only=True)

def inertia(diag,off):
    def up(x,y):
        return -((-x)//y)
    lo,hi=diag[0]
    count=0
    for i in range(len(diag)):
        if lo<=0<=hi:
            raise ArithmeticError('zero pivot interval')
        count+=int(hi<0)
        if i+1==len(diag):
            break
        low,high=off[i]
        small=0 if low<=0<=high else min(low**2,high**2)
        big=max(low**2,high**2)
        d,e=diag[i+1]
        if hi<0:
            lo,hi=d-up(small,lo),e-big//hi
        else:
            lo,hi=d-up(big,lo),e-small//hi
    return count

@lru_cache(None)
def grid(r):
    left=F(1,4096)
    nodes=[F(0),left]
    while left<r:
        right=min(2*left,F(r))
        nodes.extend(left+(right-left)*i/96 for i in range(1,97))
        left=right
    return nodes

@lru_cache(None)
def pieces(n,r,theta,l):
    nodes=grid(r); alpha=(1-theta)/2; z=4*(1-theta)+F(1,4)
    charge=aux(n,r)
    out=[]
    for x,y in zip(nodes,nodes[1:]):
        h=y-x
        if x:
            v=alpha*l*(l+1)/y**2-z/x+sum(c/(y+s) for c,s in charge)
        else:
            v=None
        out.append((h,alpha/h,v))
    return alpha,z,out

def count(n,r,theta,l,threshold):
    alpha,z,intervals=pieces(n,r,theta,l)
    diag=[[0,0] for _ in range(len(intervals)+1)]
    off=[]
    for i,(h,kin,v) in enumerate(intervals):
        if i==0:
            # Singular cell: integral |u|^2/r <= h*integral |u'|^2;
            # integral |u|^2 <= h^2/2 * integral |u'|^2, u(0)=0.
            left=alpha-z*h-max(0,threshold)*h*h/2
            assert left>0
            diag[1]=[floor(SCALE*left/h),ceil(SCALE*left/h)]
            continue
        v-=threshold
        if v>0 and v*h*h>alpha:
            v=F(0)
        eps=max(F(1,2000),abs(v)*h*h/alpha)
        assert abs(v)*(1+1/eps)*h*h < 9*alpha
        # u=linear interpolant + Dirichlet bubble; their derivatives are orthogonal.
        # Young, and Dirichlet Poincare with pi^2>9, control the bubble.
        v-=eps*abs(v)
        mass=v*h/6
        entry=SCALE*(kin+2*mass)
        for j in (i,i+1):
            diag[j][0]+=floor(entry);diag[j][1]+=ceil(entry)
        entry=SCALE*(mass-kin)
        off.append((floor(entry),ceil(entry)))
    return inertia(diag[1:-1],off[:-1])

def floors(n,r,theta,ls,guess):
    out=[]
    for l,vals in zip(ls,guess):
        row=[]
        for j,val in enumerate(vals):
            # Directed search: only the final certified inequality is used.
            e=F(floor(float(val)*100),100)
            step=F(1,50)
            while count(n,r,theta,l,e)>j:
                e-=step
                step*=2
            row.append(e)
        out.append(row)
    return out

def filling(rows,n,twice_s=0):
    # Higher l use the l=2 ground floor; higher radial modes use the last available floor.
    levels=[]
    for l,row in enumerate(rows):
        for val in row:
            levels.extend([val]*(2*l+1))
        levels.extend([row[-1]]*n)
    levels.extend([rows[-1][0]]*n)
    levels.sort()
    up=(n+twice_s)//2
    return sum(levels[:up])+sum(levels[:n-up])

def main():
    rows=[]
    for r in (8,12,16,20,25):
        for n in (4,5,6):
            charges=aux(n,r); cost=constant(charges)
            for comp in (False,True):
                trials=[]
                for theta in (map(F,['0.2','0.4','0.6','0.75','0.85','0.9']) if comp else [F(0)]):
                    guess=[estimate(n,r,theta,l) for l in range(3)]
                    core=theta*(-8-2*(n-1)) if comp else 0
                    value=core+filling(guess,n,n%2)-cost
                    trials.append((value,theta,guess,core))
                _,theta,guess,core=max(trials,key=lambda x:x[0])
                spec=floors(n,r,theta,range(3),guess)
                bounds={str(s):str(core+filling(spec,n,s)-cost) for s in range(n%2,n+1,2)}
                row=dict(R=r,N=n,core_hole_complement=comp,theta=str(theta),constant=str(cost),
                         l_0_1_2_floors=[[str(x) for x in l] for l in spec],twice_spin_bounds=bounds,
                         unrestricted_lower=float(F(bounds[str(n%2)])))
                rows.append(row);print(r,n,comp,row['unrestricted_lower'],flush=True)
        (ROOT/'continuum.json').write_text(json.dumps(rows,indent=2)+'\n')
if __name__=='__main__':
    main()
