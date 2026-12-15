"""Continuous beta/eta ceiling using a neutral determinant and two diffuse s electrons."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import json
from moment_split import U,integral,moment,rep,product

def derivative(p):
    return [(c*n,n-1,a) for c,n,a in p if n]+[(-a*c,n,a) for c,n,a in p]

def exp_negative(a):
    # 0 <= a/16 <= 1; alternating Taylor bounds, then monotone powering.
    assert 0<=a<=16
    partial=sum((-a/16)**k/factorial(k) for k in range(25))
    return (partial+(-a/16)**25/factorial(25))**16,partial**16

def tail(p,shift):
    lo=hi=F(0)
    for c,n,a in product(p,p):
        n+=shift
        fac=c*integral(n,a)*sum(a**j/factorial(j) for j in range(n+1))
        el,eh=exp_negative(a)
        lo+=fac*(el if fac>=0 else eh)
        hi+=fac*(eh if fac>=0 else el)
    norm=moment(p,0)
    return lo/norm,hi/norm

def main():
    s=[(F(1),0,F(4))]
    v=[(F(1),1,F(1)),(-F(1536,625),0,F(4))]
    assert sum(c*integral(n,a) for c,n,a in product(s,v))==0
    coul=rep(s,s)+rep(v,v)+4*rep(s,v)-2*rep(s,v,exchange=True)
    ordinary=sum((moment(derivative(p),0)-8*moment(p,-1))/moment(p,0) for p in (s,v))
    assert ordinary+coul==U
    kw=sum(moment(derivative(p),2)/moment(p,0)-3 for p in (s,v))
    # Each diffuse reduced radial orbital is sqrt(2/L) sin(pi*(r-L)/L) in [L,2L].
    # Its weighted kinetic tends to (7*pi^2/6-1/4); Gram-Schmidt corrections to the
    # occupied exponential orbitals vanish exponentially. Repulsion with diffuse sites tends to 0.
    kmax=kw+2*(7*F(355,113)**2/6-F(1,4))
    coreprob=1-tail(s,0)[1]
    valinv=tail(v,-1)[0]
    loss=2*coreprob*valinv
    # Newton's shell average on r_1s <=1<r_2s is precisely 1/r_2s;
    # the two opposite-spin 1s,2s pairs give this missing positive interaction.
    loss=F((loss*10**8).__floor__(),10**8)
    W=F(3,2)+6*F(141422,100000)
    R=F(25);coef=kmax+(2*W-24)*R
    ref=F('-14.667356')
    assert coef<0 and loss>W/R+U-ref
    data=dict(neutral_trial=str(U),neutral_ee=str(coul),neutral_weighted_kinetic=str(kw),
              total_weighted_kinetic_upper=str(kmax),omitted_repulsion_lower=str(loss),
              weight_dimension_constant_upper=str(coef),weight_dimension_constant_float=float(coef),
              Thomson_over_R_upper=str(W/R),trial_minus_reference=str(U-ref),
              full_formula='M/beta <= U_trial - U_ref + C/beta -(1-eta)*(V_neutral-W_upper/R)',
              localized_formula='M/beta <= U_trial - U_ref + C/beta + W_upper/R -(1-eta)*V_neutral-eta*loss_lower',
              localized_all_beta_eta_ceiling_vs_reference=str(U-ref+W/R-loss),
              localized_all_beta_eta_ceiling_float=float(U-ref+W/R-loss),
              full_beta_cap_vs_reference=str(-coef/(U-ref)),
              full_beta_cap_float=float(-coef/(U-ref)),full_eta_cap_vs_reference=str(1-(U-ref)/(coul-W/R)),
              full_eta_cap_float=float(1-(U-ref)/(coul-W/R)))
    print(data)
    (Path(__file__).resolve().parent/'diffuse_ceiling.json').write_text(json.dumps(data,indent=2)+'\n')
if __name__=='__main__':
    main()
