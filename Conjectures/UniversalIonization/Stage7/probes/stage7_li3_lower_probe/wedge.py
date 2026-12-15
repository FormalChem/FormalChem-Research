"""Numerical exploration of a positive constant added to each repulsion.

Adapt Hao Liang, https://arxiv.org/pdf/2611.19370v2 equations 6.9-6.15.
Let psi=a_up^*(f)Phi+eta, f perpendicular to g=1s(3), eta orthogonal
to the creation range with this constraint. For the true pair ground
state Phi and p=|<gg,Phi>|^2, the double 1s occupation of eta is <=1-p.
Indeed a_up^*(f)Phi = sqrt(p) a_up^*(f)|gg> + remainder in 1s-count <=1,
and the remainder map has norm <=sqrt(1-p). Apply the orthogonality and
Cauchy to the double-occupation part of eta. Thus H_bare on eta is at
least -27/4-27/8*(1-p). All three pair repulsions can be retained.

Write E=E(3,2), z=target, Delta=E-z, gamma=R*R the trace-one marginal.
If 3b <= -27/4-27/8*(1-p)-z, use W=1/d+b in each square. The cross
term from the added constant cancels by orthogonality. Set A=Tr_y
gamma(y,y)/W, L(x,y)=gamma(x,y)/W(x,y). For u+v perpendicular to g
the resulting lower expression is
 h3[f]+(Delta-2b)||f||^2 + <Rf,(h3-E-Delta+b)Rf>
 + 2 Re (<f,u>+<(I-gamma)f,v>) - <u,A u> - <v,(A-L)v>.
Here h3 is a ONE-electron operator. Bound h3 in the R term by -9/2.
Maximize over u,v with the one linear constraint. This leaves a one-body
Schur complement. Unlike a fixed pair Hartree model it includes exchange.
The scans approximate gamma via CI, use radial discretization and do
not certify the resulting one-body lower bound. Only the core estimates
and the allowed b check in rigorous() are interval/rational certificates.
"""
from pairs import PROBES, Q, TARGET, hy, separator
from flint import arb,ctx
import sys
import numpy as np
from scipy.linalg import eigh,null_space
from scipy.special import roots_legendre, eval_legendre
sys.path.insert(0,str(PROBES/'stage6_li5_uncond_probe'))
from trial import CI
from search import shared

def rigorous(r):
    ctx.prec=192
    s=separator(1,1,3); t=separator(-1,1,3)
    li=r['li_plus'][-1]
    excited=min(s['floor'],t['floor'])
    E=li['mean'];lo=E-li['variance'][1]/(excited-E)
    # |<gg,true>| >= sqrt(p*(1-eps))-sqrt((1-p)*eps)
    eps=(E-lo)/(excited-lo)
    p=li['bare_core_overlap_squared']
    pp=hy.enclosure(((arb(str(p*(1-eps)))).sqrt()-arb(str((1-p)*eps)).sqrt())**2,15)[0]
    assert p>eps and pp>Q(95,100)
    def gap(p):return -Q(27,4)-Q(27,8)*(1-p)-TARGET
    b=Q(1,5)
    assert gap(pp)>3*b
    tail=[]
    for core in r['li_plus']:
        # f_R escapes with h f_R -> 0. At infinity the wedge Q residual
        # tends to (H2-mean)Phi wedge f_R. Hence using ONLY this scalar
        # Q gap has the following necessary sign test at infinity.
        delta=gap(core['bare_core_overlap_squared'])
        a=core['mean']-TARGET
        tail.append(dict(terms=len(core['coefficients']),gap=delta,
                         escape_test=[a-v/delta for v in reversed(core['variance'])]))
    return dict(singlet=s,triplet=t,true_pair_interval=[lo,E],gap_at_least=excited-E,
                true_pair_pp_lower=pp,eta_floor=gap(pp)+TARGET,
                constant_per_pair=b,positive_eta_slack=gap(pp)-3*b,
                fixed_pair_base_Q_floor=excited-Q(9,2),scalar_gap_necessary=tail,
                fixed_pair_escape=-9,antisymmetrized_core_escape=-9+Q(15,8)/3)

def scan(n=400,bvals=(0,.2)):
    basis=shared([.5,4],[[4,5],[3,5],[2,4],[1,3],[1,2]])
    ci=CI(basis)
    val,u=eigh(ci.one+ci.V,subset_by_index=[0,0])
    step=17/(n+1); x=np.arange(1,n+1)*step
    g=x*np.exp(-3*x);g/=np.linalg.norm(g)
    Q0=null_space(g[None,:])
    # Radial functions with Jacobian absorbed. Each gamma_l has multiplicity 2l+1.
    gam=[]
    for l,(group,A,block) in enumerate(zip(basis,ci.A,ci.blocks)):
        R=np.array([x**(p+1)*np.exp(-z*x)*np.sqrt(step) for p,z in group]).T@A.T
        C=u[block,0].reshape(len(group),-1)
        gam.append(R@C@C.T@R.T/(2*l+1))
    G=sum((2*l+1)*a for l,a in enumerate(gam))
    rho=G.diagonal().copy()
    gam=[v/rho.sum() for v in gam];rho/=rho.sum()
    H=np.diag(1/step**2-3/x)+np.diag(np.full(n-1,-.5/step**2),1)
    H+=np.triu(H,1).T
    out=[]
    N=25; nodes,weights=roots_legendre(N)
    for b in bvals:
        D=np.zeros_like(G); L=[np.zeros_like(G),np.zeros_like(G)]
        # Average over d from |x-y| to x+y. The density is d/(2xy).
        hi=x[:,None]+x;lo=abs(x[:,None]-x);xy=x[:,None]*x
        for y,w in zip(nodes,weights):
            d=(hi+lo+y*(hi-lo))/2
            t=(x[:,None]**2+x**2-d**2)/(2*xy)
            J=w*d*d*(hi-lo)/(4*xy*(1+b*d))
            D+=J
            U=J*sum((2*l+1)*a*eval_legendre(l,t) for l,a in enumerate(gam))
            L[0]+=U; L[1]+=U*t
        A=np.diag(D@rho)
        I=np.eye(n)
        E=-7.28022;delta=E+7.49702
        for l in (0,1):
            P=Q0 if l==0 else I
            h=H+np.diag(l*(l+1)/(2*x*x))
            K=I-gam[l]
            U=np.diag(1/A.diagonal())
            V=np.linalg.inv(A-L[l])
            F=U+K@V@K
            if not l:
                c=(U+K@V)@g
                F-=np.outer(c,c)/(g@(U+V)@g)
            base=P.T@(h+(-4.5-E-delta+b)*gam[l])@P
            both=P.T@(2*I-gam[l])@P
            equal=both@np.linalg.inv(P.T@(2*A-L[l])@P)@both
            def low(T):return float(eigh(base+T,subset_by_index=[0,0])[0][0]-2*b+delta)
            out.append(dict(l=l,b=b,independent_slack=low(P.T@F@P),equal_slack=low(equal)))
    return dict(points=n,ci_pair=float(val[0]),rows=out)

if __name__=='__main__':
    from pairs import run
    a=rigorous(run())
    print('pp, slack',float(a['true_pair_pp_lower']),float(a['positive_eta_slack']),flush=True)
    for n in (200,400,700):
        print(scan(n),flush=True)
