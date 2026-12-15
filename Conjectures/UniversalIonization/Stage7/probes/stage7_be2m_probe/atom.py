"""Hylleraas-Temple and whole-space three/four-electron Coulomb lower bounds."""
from pathlib import Path
import sys
from fractions import Fraction as F
from itertools import product
import json
import numpy as np
from scipy.linalg import eigh
from gmpy2 import mpq as Q
from flint import ctx

PROBES = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROBES / "stage6_be2m_probe"))
import core
from core import hy
from weighted import bd


def temple(terms, a=Q(39,10)):
    # D H_4 = D H_2 - 8 s u. Ground spin singlet, separator -10
    # by the two spin-orbitals in shell 1 and electron repulsion >= 0.
    ctx.prec = 192
    p = {(i,j,k):Q(v) for i,j,k,v in terms}
    dp = hy.mul(hy.D,p)
    hp = hy.add(hy.image(p,a),hy.mul({(1,0,1):-8},p))
    den = hy.integrate(hy.mul(p,dp),a)
    E = hy.integrate(hy.mul(p,hp),a)/den
    r = hy.add(hp,hy.scale(dp,-E))
    coeff = [x/den for x in hy.square_terms(hy.mul(r,r),a)]
    lo,hi = hy.enclosure(hy.combine(coeff),18)
    if not (den>0 and E < -10 and 0<lo<=hi):
        raise ArithmeticError("Temple assumptions")
    def moment(n):
        return hy.integrate(hy.mul(hy.mul(p,dp),{(n,0,0):1}),a)/den
    return dict(terms=terms, exponent=a, norm=den, mean=E, separator=-10,
                variance_coeff_1_log2_pi2=coeff, variance_interval=[lo,hi],
                lower=E-hi/(-10-E), s_mean=moment(1), s_variance=moment(2)-moment(1)**2)


def compact(degree=4):
    # Minimize <(H-L)(H+10)> with L close to the expected ground energy.
    # This floating proposal is re-integrated from its rational coefficients.
    a = Q(39,10)
    labels = [(i,j,k) for i,j,k in product(range(degree+1),repeat=3)
              if i+j+k<=degree and j%2==0]
    basis = [{label:Q(1)} for label in labels]
    dp = [hy.mul(hy.D,p) for p in basis]
    hp = [hy.add(hy.image(p,a),hy.mul({(1,0,1):-8},p)) for p in basis]
    def moment(p,q):
        return hy.integrate(hy.mul(p,q),a)
    S = np.array([[float(moment(p,d)) for p in basis] for d in dp])
    def loss(i,j):
        v = hy.combine(hy.square_terms(hy.mul(hp[i],hp[j]),a))
        return float(v+hy.ball(Q('23.656')*moment(basis[i],hp[j])+
                               Q('136.56')*moment(basis[i],dp[j])))
    mat = np.array([[loss(i,j) for j in range(len(labels))] for i in range(len(labels))])
    y = eigh(mat,S,subset_by_index=[0,0])[1][:,0]
    return temple([[*label,str(Q(round(10**8*z/y[0]),10**8))] for label,z in zip(labels,y)])


def absolute(k):
    # Reuse the Stage 5 Laplace proposals. No finite-ball assumption or IMS.
    # Only the first two s levels and first p floor can enter for k<=4.
    v = json.loads((PROBES/'stage5_be2m_and_2p_probe/laplace.json').read_text())[f'{k}_0']['z']
    co,loss,C,_,L = bd.choose(v,k,0,12,0)
    if loss or any(L):
        raise ArithmeticError("unexpected kinetic correction")
    end = 64
    tail = -Q(4,end)
    for x,a,b,c,d in co:
        y = x*end**2
        u = bd.upper((-bd.A(y)).exp())
        tail += min(0,a)*u-abs(b)*(y+1)*u-(abs(c)+abs(d)*(y+1))*u**2
    mesh = bd.cells(co,112,end,Q(0))
    rows = []
    floors = {3:('-5.19','-0.66','-0.52'),4:('-4.71','-0.34','-0.20')}[k]
    for (l,j),t in zip([(0,0),(0,1),(1,0)],map(Q,floors)):
        index = bd.sturm(mesh,loss,l,t,True)
        if index>j or t>=tail:
            raise ArithmeticError((k,l,j,t,index,float(tail)))
        rows.append([l,j,t,index])
    s,a,p = map(Q,floors)
    return dict(k=k,subdivisions=112,end=end,tail=tail,constant=C,sturm=rows,
                lower=2*s+(k-2)*min(a,p)-C)


if __name__=='__main__':
    for deg in [3,4,5,6]:
        p = compact(deg)
        print('compact',len(p['terms']),float(p['lower']),flush=True)
    for k in [3,4]:
        print('absolute',k,float(absolute(k)['lower']),flush=True)
