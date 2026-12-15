"""Exact scalar algebra and constants for the uniform unbounded spectral region."""
from fractions import Fraction as Q
import json
import sympy as sp


def run():
    F,n,u,v=sp.symbols('F n u v',positive=True)
    d=u-1
    a=F*u*((n+2)*(n+1)-(2*n+2)*d+2*d*d)/2
    b=F*u**3
    h=F*u**2*(n+1-2*d)/2
    assert sp.expand(a-h*h/b-F*u*(n+1)*(n+3)/4)==0
    vj=F*u*u*v
    vk=F*u*v*v
    vi=F*u*v*(n+1-(u-1)-(v-1))
    hk=h.subs(u,v)
    bk=b.subs(u,v)
    assert sp.cancel(vk**2/bk-vj)==sp.cancel(vj**2/b-vk)==0
    assert sp.expand(vi-h*vj/b-hk*vk/bk)==0
    x,y,s,t=sp.symbols('x y s t',positive=True)
    ma=sp.Matrix([[a*x+(t+hk**2/bk)*y,h*x,hk*y],[h*x,b*x,0],[hk*y,0,bk*y]])
    V,A,B=sp.symbols("V A B")
    rhs=A**2*y/b+B**2*x/bk+(V-h*A/b-hk*B/bk)**2*x*y/((a-h**2/b)*x+t*y)
    # Independent matrix-vector verification by back-substitution.
    top=(V-h*A/b-hk*B/bk)/((a-h*h/b)*x+t*y)
    vec=sp.Matrix([top,A/(b*x)-h*top/b,B/(bk*y)-hk*top/bk])
    assert all(sp.cancel(f)==0 for f in ma*vec-sp.Matrix([V,A,B]))
    assert sp.cancel(x*y*sp.Matrix([V,A,B]).dot(vec)-rhs)==0
    # Integer/rational checks for every numerical constant in the tail and star bounds.
    assert 16*6*5+1<=512
    assert 512*8==4096
    assert 577*4096*32<=2**27
    assert 577*4096<=2**22
    assert 1153*4096<=2**23
    assert 2**22+32*(2**23)**2<=2**52
    assert 3**32*80<2**60
    assert 32**2*4 < 2**16
    assert 2**84*2**15 < 2**(4096*(32-15)//128)
    assert Q(1,4)-Q(15,128)==Q(17,128)
    assert 4096<=2**(4096//128)
    # At a binary collision, the derivative of v_k^2/b_k-v_j vanishes.
    B0,D0,e=sp.symbols("B0 D0 e",positive=True)
    for residual in ((B0+2*D0*e)**2/(B0+3*D0*e)-(B0+D0*e),
                     (B0+D0*e)**2/B0-(B0+2*D0*e)):
        assert residual.subs(e,0)==sp.diff(residual,e).subs(e,0)==0
    print(json.dumps(dict(exact=True,residue_identities=3,star_Schur_identity=True,
                          centered_high_root="1",finite_normalization="1/binom(n+3,3)",
                          alpha_min=4096,beta_min="0",beta_max="exp(alpha/128)",
                          final_check="2^99 exp(-17*alpha/128)<1",collision_first_derivatives=2)))

if __name__=='__main__':run()
