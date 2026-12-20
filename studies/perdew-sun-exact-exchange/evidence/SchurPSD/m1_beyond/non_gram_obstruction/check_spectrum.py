"""Verify the continuum high-frequency tail and a compact two-band negative direction."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import mpmath as mp
import numpy as np

HERE=Path(__file__).resolve().parent


def verify():
    mp.iv.dps=45; iv=mp.iv
    def q(x):
        v=F(x);return iv.mpf(v.numerator)/v.denominator
    z=np.load(HERE/'restricted.npz')
    x=[F.from_float(float(v)) for v in z['x']]
    n=11;R=[F(i,10) for i in range(22)];s=F(2,25);a=8;t=F(21,25)**10
    if len(x)!=n*len(R)+1 or min(x)<0 or x[-1]<=0:raise ValueError('input')
    shell=[x[i*len(R):(i+1)*len(R)] for i in range(n)]
    # Row sum in log k: both outgoing and incoming coefficients have magnitude
    # theta^(7/2)|phat|. Bound all adverse Gaussian terms, including both copies
    # of theta=1, by 2S exp(-beta k^2). The normalized diagonal exponential
    # contributes 2 x[-1] a^4/(a^2+k^2)^2 >= x[-1] a^4/(2 k^4) for k>=a.
    total=sum(F(21,25)**(3*j)*sum(row) for j,row in enumerate(shell))
    beta=s**2*t**2/2
    power=10;K=a
    while 4*total*factorial(power)>=x[-1]*a**4*beta**power*K**(2*power-4):K+=1
    print('exp-stabilized row diagonal dominance for all k >=',K)
    # An explicit log-unitary test, constant 1 on log([27,27+1e-8]), -5 on
    # its translate by -log(theta_10), zero elsewhere. No other displacement connects
    # the windows. The ratio below bounds the normalized quadratic form at every
    # base frequency of this entire band, with zero contact coefficient.
    if not (F(27)+F(1,10**8)<F(27)*25/21):raise ValueError('overlap')
    k=iv.mpf([q(27).a,q(F(27)+F(1,10**8)).b])
    def phat(j,k):
        v=iv.exp(-(q(s)*k)**2/2)*sum(q(w)*(iv.sin(q(r)*k)/(q(r)*k) if r else 1)
                                      for r,w in zip(R,shell[j]))
        if j==0:v+=q(x[-1])*(a*a/(a*a+k*k))**2
        return v
    E=(2*phat(0,k)-10*q(t)**q('7/2')*phat(10,k)+50*phat(0,k/q(t)))/26
    print('two-band H(0,psi)/||psi||^2',E)
    if not E<q('-0.00000118'):raise ValueError('spectral exclusion')


if __name__=='__main__':verify()
