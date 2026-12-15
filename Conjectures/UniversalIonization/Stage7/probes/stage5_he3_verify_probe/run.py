"""Offline entry point, independent of scipy proposals. Invoke with python -B."""
from moments import terms,moments
from verify import *
from continuum import bridge,scalars,weight_inputs,legacy_transfer
import quartic

def certify(v,m,b,d):
    e=v['energy']
    s=v['variance_interval'][1]
    gap=b-e
    lower=e-s/gap
    infid=(e-lower)/(b-lower)
    assert gap>0 and lower>target and 2*infid/(2-infid)<d*d
    # Gap applied to clipped coordinates gives <r²> <= 3/(2 gap).
    # Apply to clipped |r|² minus mean for m4; similarly for D=z1+z2.
    m4=Q(21,4)/gap**2
    delta=ball(d)
    t=(m['t'].sqrt()+delta)**2
    missed=((1-m['gg2']).sqrt()+delta)**2
    m2=m['m2']+delta*(m['m4'].sqrt()+ball(m4).sqrt())
    mplus=m['otherq2']+delta*(m['otherq4'].sqrt()+ball(m4).sqrt())
    dip=ball(v['dipole2'])+delta*(ball(v['dipole4']).sqrt()+ball(5/gap**2).sqrt())
    alpha=2*dip/ball(gap)
    same_lower=m["q2"]-delta*(m["q4"].sqrt()+ball(m4).sqrt()+ball(Q(45,32)).sqrt())
    assert same_lower>ball(Q(41,500))
    eps=ball(Q(19,200))
    pq=((m["p"]-m["gg2"]).sqrt()+delta)**2
    qq=((1-2*m["p"]+m["gg2"]).sqrt()+delta)**2
    factor=2*(1-eps)*(pq/eps+qq/(1+eps))/(1-missed)
    assert factor<1
    assert t<ball(Q(1,16)) and missed<ball(Q(19,200))
    assert m2<ball(Q(13,10)) and mplus<ball(Q(41,500))
    if b==beta: assert alpha<ball(Q(2364153,1000000))
    return dict(separator=b,temple_lower_interval=enclosure(ball(lower),17),
                margin_over_bazley=enclosure(ball(lower-target),17),
                sufficient_rounded_floor=enclosure(ball(lower),8)[0],
                variance_capacity_interval=enclosure(ball((e-target)*gap),17),
                gap_lower_interval=enclosure(ball(gap)),infidelity_upper=enclosure(ball(infid))[1],
                phase_aligned_distance_upper=d,Tr_Q_gamma_upper=enclosure(t)[1],
                missed_1s_squared_configuration_upper=enclosure(missed)[1],
                same_coordinate_projected_r2_lower=enclosure(same_lower)[0],
                eta_occupancy_factor_upper=enclosure(factor)[1],eta_total_1s_occupancy_upper=Q(219,200),
                one_electron_r2_upper=enclosure(m2)[1],r2_other_Q_upper=enclosure(mplus)[1],
                dipole_squared_upper=enclosure(dip)[1],polarizability_upper=enclosure(alpha)[1])

def shell():
    # The block Schur constants are separate from the bare separator proof.
    def lap(n,a): return Q(factorial(n),a**(n+1))
    def direct(n):
        return 4*lap(n+3,2)+lap(n+1,2)-lap(n+1,6)-lap(n+2,6)
    x=direct(0)-2*direct(1)+direct(2)
    y=-Q(256,729)*(lap(2,6)+6*lap(3,6)+9*lap(4,6))
    t=Q(47,15)
    a,b=Q(16,5),Q(144,5)
    assert x==Q(1007,324) and y==-Q(448,19683)
    assert x+abs(y)<t and Q(35,4)<t*t and Q(105,2)<Q(29,4)**2
    slack=(b-Q(29,4))*(a-t)-Q(45,4)+t*t
    assert b-Q(29,4)>2*t and slack==Q(1,225)
    assert -2-Q(1,2)+1/a==-2-Q(2,9)+1/b==beta<-2-Q(1,8)
    return dict(direct=x,exchange=y,schur_slack=slack,
                status="scalar constants verified; continuum shell min-max not formalized or needed for the bare separator")

def main():
    oldv=verify(old,Q(9,5))
    assert oldv['energy']==-Q(247101313344273,85106498713900)
    assert oldv['dipole2']==Q(413811874590775,551490111666072)
    assert oldv['dipole4']==Q(32048644901145875,14890233014983944)
    v=verify_multi(terms)
    second=independent_image(terms)
    rational=rational_replay(v)
    assert v['pass_energy'] and v['pass_floor'] and len(terms)==22
    assert all(i>=0 and j%2==0 and k>=0 and a>0 for i,j,k,a,c in terms)
    m=moments(terms,v['norm_squared_reduced'])
    bare=certify(v,m,-Q(5,2),Q(3,500))
    improved=certify(v,m,beta,Q(1,300))
    transfer=legacy_transfer(oldv,bare["sufficient_rounded_floor"])
    s=scalars()
    s["weight_inputs"]=weight_inputs()
    assert s['eta_shift']-oldv['energy']>Q(1,200)
    s['eta_minus_legacy_trial']=s['eta_shift']-oldv['energy']
    s['eta_minus_new_trial']=enclosure(ball(s['eta_shift']-v['energy']))
    z=quartic.check()
    out=dict(verdict="NO-GO for unconditional Stage 6 on current evidence",neutral="GO",
             independent_radius_images=second,rational_replay=rational,precision_bits=ctx.prec,units="Hartree",target=target,
             arithmetic="gmpy2 rational monomial integrals, variance coefficients in order 1, log(2), pi^2, python-flint Arb outward bounds. Each interval has two rational endpoints. No optimizer in verification.",
             trial_format="Rows [i,j,k,a,c] mean c*s^i*t^j*u^k*exp(-a*s). Legacy rows omit the common exponent. Variance is squared residual divided by norm squared. Default Temple separator in trial records is -35/16.",
             analytic_inputs={
                 "domain":"Nonnegative powers and positive exponents give exponentially decaying H² functions. Off collisions second derivatives grow at most as a polynomial times 1+1/r1+1/r2+1/u locally, square integrable in codimension three. First derivatives are locally bounded; excised tube flux vanishes. Even t gives symmetric space, tensor with the normalized antisymmetric spin singlet.",
                 "bare_separator":"Dropping the positive repulsion gives h(1)+h(2). The rank-one 1s squared singlet is the only configuration below -2-1/2, by the hydrogenic spectrum and Pauli. Min-max and the trial below -5/2 give a simple isolated ground level. Integrating (lambda-E0)(lambda-beta)>=0 against the trial spectral measure yields Temple. No external helium lower bound.",
                 "moments":"P projects onto the normalized 1s orbital, Q=1-P, gamma is the trace-one spatial marginal. t=Tr(Q gamma), gg2=1s squared configuration probability, q2=<Q1 r1² Q1>, otherq2=<Q1 r2² Q1>. They differ. The latter is bounded without identifying it with an unspecified source-paper moment.",
                 "errors":"Phase alignment gives distance²<=2p/(2-p) for infidelity p. Projection norms change by at most distance. For moments use |Delta<A>|<=distance*(||A trial||+||A ground||). Clipped-coordinate ground state identity gives <r^4><=21/(4 gap²), <D^4><=5/gap², D=z1+z2. D Phi is odd and orthogonal to the ground state, so alpha<=2<D²>/gap by spectral calculus."
             },legacy_eight=oldv,trial_22=v,bare_separator=bare,sharper_separator_conditional=improved,
             legacy_transfer=transfer,shell=shell(),trial_spatial_moments={k:enclosure(x) for k,x in m.items()},
             conventional_quartic=dict(**z,conclusion="No common-exponent t-even quartic can reach the requested floor by Temple with this separator: <(H-target)(H-beta)> is strictly positive. No exclusion for other methods or other supports."),
             scalar_bounds=s,continuous_form=bridge,lean_build="not_run")
    Path(__file__).with_name("results.json").write_text(json.dumps(out,indent=2,default=str,ensure_ascii=False)+"\n")
    for k in ('energy_interval','variance_interval','residual_norm_interval'):
        print(k,*(str(x) for x in v[k]))
    for a in [bare,improved]:
        print('separator',a['separator'],'floor',a['sufficient_rounded_floor'],'distance',a['phase_aligned_distance_upper'])
    print('quartic matrices',z['coefficient_matrices'],'radial',s['constrained_radial']['passed'],'three-body',bridge['status'])
if __name__=='__main__': main()
