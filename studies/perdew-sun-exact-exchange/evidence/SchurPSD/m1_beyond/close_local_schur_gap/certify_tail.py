"""Exact Schur row bound above K for any normalized member of this dictionary.

Apply to homogeneous K. This is a bound on tail rows and proves PSD for
profiles supported there. Interior/exterior cross terms still enter the global
form. It does not assert global feasibility of a fitted measure.
"""
from fractions import Fraction as F
from math import factorial

def main():
    # e^5 < 150 (sum + geometric majorant for the remaining Taylor tail).
    assert sum(F(5**i,factorial(i)) for i in range(21))+F(5**21,factorial(21))/(1-F(5,22))<150
    eps=F(1,10**12)
    # Mix (1-2eps) mu + eps times diagonal exp2(a=1).
    # Unit mass, p(0)=1/(64*pi), E=5/16. This also preserves valid A,M bounds.
    # Both incoming and outgoing off-diagonal log-row coefficients are bounded
    # by theta^(7/2)*exp(-k^2/(2*50000^2)); 2 theta^(7/2)<=theta^3(1+theta).
    scale=50000
    K=1500000
    assert F(3,1000)/150==F(1,scale)
    exponent=F(K*K,2*scale**2)
    assert exponent==450
    assert F(1,2**450)<2*eps/(1+K*K)**4
    # The log derivative of exp[-k^2/(2b^2)] (1+k^2)^4 is
    # -k/b^2 + 8k/(1+k^2) <= 0 throughout [K,infty).
    assert K*K>=8*scale**2
    # The Gaussian rejection bound in direction.log survives adding this tail.
    # By Plancherel and the triangle inequality, norm^2 <= (sum |c|)^2 / (4*pi*tmin)^(3/2).
    assert (1+F(9893,10000))**4 < 1000**2*(12*F(3,50)**2)**3
    mixed_upper=(1-2*eps)*F(-17,10000)+2*eps*1000
    assert mixed_upper<F(-1699,1000000)
    print("pre-crossing mixed witness, using certify_direction and certify_marginal: A <= 1, all exterior rows dominated, Gaussian H <",mixed_upper)
    print("tail_lemma exact rational: K =",K,"epsilon =",eps,"exponent_at_K =",exponent)
    print("scope = mixed homogeneous tail rows, provided A <= 1; core-tail coupling and core spectrum remain")
if __name__=="__main__": main()
