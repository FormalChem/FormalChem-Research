"""Comparison experiments. The point-charge runs do not assert an operator inequality for Be."""
import sys
from pathlib import Path
from fractions import Fraction as F
from math import floor
from core import ceilroot
from exterior import PI,exterior
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'be_dianion_breakthrough'))
from radial import count,finite_difference

def screened(R,ims):
    # Laplace in r+s, or 1/(r+s) >= a/((r+a)(s+a)). Pauli counts 2s + min(s,p) for three particles.
    # Optimize via a bounded list of proposals. Recount all occupied floors exactly.
    candidates=[]
    for a in [R,2*R,3*R]:
        for raw in range(3,19):
            t=F(raw,12)
            if t<F(1,2):continue
            setting=(0,F(12),ims,F(a),t)
            vals=[]
            for ell in [0,1]:
                hints=finite_difference(1,None,ell,start=float(R),n=730,levels=2-ell,screening=setting)
                for v in hints:vals.extend([v]*(4*ell+2))
            candidates.append((sum(sorted(vals+[0]*3)[:3])-float(t*t/(2*a)),setting))
    _,setting=max(candidates)
    values=[];spec=[]
    for ell in [0,1]:
        hints=finite_difference(1,None,ell,start=float(R),n=3600,levels=2-ell,screening=setting)
        for j in range(2-ell):
            e=hints[j] if len(hints)>j else 0
            v=F(min(-20,floor(e*10000)-5),10000)
            while (idx:=count(1,None,ell,v,lower=True,start=F(R),subdivisions=192,screening=setting))>j:
                v-=F(1,2000)
            spec.append([ell,j,v,idx])
            values.extend([v]*(4*ell+2))
    return dict(R=R,setting=setting,sturm=spec,subdivisions=192,lower=sum(sorted(values)[:3])-setting[4]**2/(2*setting[3]))

def ideal(U,g):
    records=[]
    for R in [3,4,5,6]:
        row=screened(R,F(0))
        row['margin_if_E3_ge_minus14_32476']=F('-14.32476')-U+row['lower']
        row['margin_with_proven_relative_gap']=g+row['lower']
        records.append(row)
    ims=PI**2/200
    m=screened(6,ims)
    m['margin_with_proven_relative_gap_and_worst_inner_IMS']=m['lower']+g-3*ims
    eps=F(7,200);L=1000
    defect=F(1,2*L)+eps**2-eps*F(9,20)*F(333,106)/20
    norm=6*(1+eps)**2+F(L,3)
    assert defect<0 and 1-PI**2/200>F(9,10) and ims<F(1,12)
    return dict(k3_point_monopole_no_IMS=records,k3_point_monopole_with_IMS=m,
                k4_free_exterior_two_after_IMS_upper=defect/norm,k4_trial=dict(epsilon=eps,L=L,numerator_upper=defect,norm_sq_upper=norm),
                k5_ideal_monopole_shell_potential_floor=F(1,12)-ims,k5_ideal_exterior_infimum=0,
                scope='Ideal radial monopoles only. Cross potentials have no such uniform pointwise lower bound. Neutral core energy cannot pay a strictly positive uniform exterior gap at infinity.')

def escape():
    # normalized by R^(p-1); actual quadratic form on disjoint packets with shrinking angular widths
    from flint import arb,ctx
    ctx.prec=160
    def enclosure(x):
        m=10**16
        return [F(int((x*m).lower().floor().unique_fmpz()),m),F(int((x*m).upper().ceil().unique_fmpz()),m)]
    q=arb(2).sqrt();r=arb(3).sqrt()
    values=[12*q-21,2*r+6*q-14,3*arb(6).sqrt()-8,2*r-3,arb(1),arb(1),arb(0)]
    return dict(power_range=['3/2','3'],shell_coefficients=[dict(k=i,coefficient=enclosure(x)) for i,x in enumerate(values)],
                two_pinned_infimum='-infinity',units='coefficient of R^(p-1), no Hartree interpretation',
                geometry=['octahedron','triangular bipyramid','regular tetrahedron','equilateral','antipodal','one','none'])
