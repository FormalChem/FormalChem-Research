"""Offline verification. Only the exported rational fixtures are proof inputs."""
from fractions import Fraction as F
import math
from pathlib import Path
import re
import sys
from time import monotonic
from flint import ctx
from certify_laguerre import (PI_HI,canonical,continuum,cube_sign,decimal,negative_tests,
                              pi_interval,protocol,require,strict,write_json)
from point_arb import Kernel,audit,marginal_audit
from lift_arb import gram_audit,laguerre_audit,sign_audit


def root_floor(x,n=36):
    # Rational bisection with the final bracketing inequalities replayed.
    s=10**n
    a,b=0,2*s
    while a+1<b:
        mid=(a+b)//2
        if mid**3*x.denominator<=s**3*x.numerator:
            a=mid
        else:
            b=mid
    require(F(a,s)**3<=x<F(b,s)**3,'cube root bracket')
    return F(a,s),F(b,s)


def up(q):
    x=float(q)
    return x if F(x)>=q else math.nextafter(x,math.inf)


def comparison(q):
    lo,hi=pi_interval()
    rhs=81*1174**3
    margin=rhs-32*hi*1000**3*q**3
    sign=cube_sign(q)
    require((sign==-1)==(margin>0) and sign!=0,'undecided cubic sign')
    # C_PS^3=81*1174^3/(32*pi*1000^3), F_x^3=32*pi*C^3/81.
    a=root_floor(rhs/(32*hi*1000**3))[0]
    b=root_floor(rhs/(32*lo*1000**3))[1]
    fx=root_floor(32*hi*q**3/81)[1]
    require(32*hi*1000**3*a**3<rhs<32*lo*1000**3*b**3,'target bracket')
    require((q<a and fx<F(1174,1000)) if sign<0 else q>b,'threshold consistency')
    return dict(upper_exact=canonical(q),upper_float=up(q),upper_decimal=decimal(q,36,True),
                F_x_upper=up(fx),F_x_upper_decimal=decimal(fx,36,True),
                C_PS_interval=[decimal(a,36),decimal(b,36)],
                gap_to_CPS=float(a-q),gap_convention='C_PS minus upper_exact',
                gap_exact_lower=canonical(a-q),cube_sign=sign,
                cube_test_exact_margin=canonical(margin),
                cube_margin_formula='81*1174^3 - 32*pi_hi*1000^3*upper_exact^3',
                pi_lo=canonical(lo),pi_hi=canonical(hi),machin_terms_per_atan=32,
                objective_pi_upper=canonical(PI_HI))


def run(mode):
    start=monotonic()
    times={}
    def timed(label,fun,*args):
        tic=monotonic()
        value=fun(*args)
        times[label]=round(monotonic()-tic,3)
        print(label,'PASS seconds',times[label],flush=True)
        return value

    z=strict('record_cert.json')
    _,q,contact=protocol(z)
    require(contact==F(-1,262144),'slowest contact')
    threshold=comparison(q)
    print('upper_exact',q,'cube_sign',threshold['cube_sign'],flush=True)
    negatives=timed('negative_tests',negative_tests,z)
    covers={}
    for method in ('conservative','standard'):
        price,info=timed(method,continuum,z,method)
        require(price==q,'cover cost mismatch')
        cover,count,ratio,margin=re.fullmatch(
            r'(.+ radial tail slabs (\d+) .+) tail_slab max_ratio_upper (\S+) min_margin_lower (\S+)',
            info['cover']).groups()
        info['cover']=cover
        info['tail_slab']=dict(slabs=int(count),max_ratio_upper=float.fromhex(ratio),
                               min_margin_lower=float.fromhex(margin))
        covers[method]=info
    with ctx.workprec(192):
        K=Kernel(z)
        corners=timed('point_arb',audit,K)
        psd=timed('hermitian_psd',gram_audit,K)
        sign=timed('sign_audit',sign_audit,K,q)
        lag=timed('laguerre_d56',laguerre_audit)
        margins=timed('marginal_arb',marginal_audit,K,covers['conservative']['marginal_cells'])
    verdict='M1_CERTIFIED_BELOW_PS' if threshold['cube_sign']==-1 else 'M1_CERTIFIED_ABOVE_PS'
    notes=dict(verdict=verdict,**threshold,
               scope='M1 exchange upper bound, single spin, 0<=gamma<=1, rho=diag(gamma), finite integral rho^(4/3)',
               proof='C++17 x86-64 SSE2 directed rounding, exact fractions, analytic Gram lift',
               leaf_count=covers['conservative']['leaf_count'],
               standard_leaf_count=covers['standard']['leaf_count'],
               conservative_remainder_check='PASS',coverage=covers,
               slowest_contact_exact=canonical(contact),slowest_contact_sign_audit=sign,
               hermitian_psd=psd,laguerre_d56_arb_audit=lag,point_arb=corners,
               marginal_audit=margins,negative_tests=negatives,
               replay_command='bash replay.sh verify',wall_seconds=round(monotonic()-start,3),
               timings_seconds=times,wall_scope='verification after compilation',
               not_run=['Lean verification of this certificate','optimality proof','GPU','Slurm'])
    write_json('.work/verified.json',notes)
    if mode=='issue':
        write_json('summary.json',notes)
    recorded=strict('summary.json')
    for key in ('wall_seconds','timings_seconds'):
        del recorded[key],notes[key]
    require(recorded==notes,'certification record mismatch')
    print(verdict,'upper',threshold['upper_decimal'],'F_x <=',threshold['F_x_upper_decimal'],flush=True)
    print('leaves conservative',notes['leaf_count'],'standard',notes['standard_leaf_count'],flush=True)


if __name__=='__main__':
    require(len(sys.argv)==2 and sys.argv[1] in ('issue','verify'),'mode')
    run(sys.argv[1])
