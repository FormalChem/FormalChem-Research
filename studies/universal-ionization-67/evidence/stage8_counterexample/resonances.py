"""Outgoing s-wave matching for the square-well plus repulsive Coulomb model."""
import json
from pathlib import Path

import mpmath as mp
from flint import ctx, acb, arb, fmpq as Q

mp.mp.dps = 92
ctx.prec = 640


def proposal(r, depth):
    v = mp.mpf(str(depth.numerator))/mp.mpf(str(depth.denominator))
    def mismatch(e):
        k = mp.sqrt(2*e)
        x = r*mp.sqrt(2*(e+v))
        w = -2j*k*r
        a = 1+1j/k
        return x*mp.cot(x)-(1-w/2-w*a*mp.hyperu(a+1,3,w)/mp.hyperu(a,2,w))
    return mp.findroot(mismatch, (v*(.04-.003j),v*(.1-.004j)),tol=mp.mpf("1e-75"))


def pole(row):
    r = row["R_bohr"]
    crit = row["square_well_s"]["depth_critical_Ha"]
    depth = Q(9*crit["lower_numerator"],10*crit["denominator"])
    p = proposal(r,depth)
    re, im = mp.nstr(p.real,78),mp.nstr(p.imag,78)
    center = acb(arb(re),arb(im))
    def determinant(e):
        k = (2*e).sqrt()
        x = r*(2*(e+acb(depth))).sqrt()
        w = -2j*k*r
        a = 1+1j/k
        return ((x*x.cos()-(1-w/2)*x.sin())*w.hypgeom_u(a,2)
                + x.sin()*w*a*w.hypgeom_u(a+1,3))
    # Cauchy estimates on the Taylor series of the analytic determinant.
    # Both square roots take their principal value. Re(E)>0 puts w in
    # the open lower half-plane, away from the U cut. No division by U.
    H, h, radius = arb("1e-8"),arb("1e-52"),arb("1e-30")
    box = center+acb(arb(0,H),arb(0,H))
    if not (box.real>0 and center.imag + radius<0):
        raise ArithmeticError("pole region")
    maximum = determinant(box).abs_upper()
    def tail(d):
        return maximum*(d/H)**2/(1-d/H)
    value = determinant(center)
    lower = (determinant(center+h)-value).abs_lower()/h-tail(h)/h
    if not (lower*radius > value.abs_upper()+tail(radius)):
        raise ArithmeticError((r,maximum,lower,value.abs_upper(),tail(radius)))
    return dict(R_bohr=r,depth_Ha=str(depth),real_Ha=re,imaginary_Ha=im,
                full_width_approx_Ha=mp.nstr(-2*p.imag,20), radius_Ha="1e-30",
                cauchy_bound=str(maximum.str(12)),derivative_floor=str(lower.str(12)),
                constant_bound=str(value.abs_upper().str(12)),zeros_in_disk=1)


if __name__=="__main__":
    path = Path(__file__).with_name("barrier_diagnostics.json")
    data = json.loads(path.read_text())
    data["coulomb_reference"] = "https://dlmf.nist.gov/33.22"
    poles = []
    for row in data["rows"][:5]:
        poles.append(pole(row))
        print(poles[-1],flush=True)
    data["resonance_poles"] = dict(model="same square_well_s, depth=0.9*lower endpoint of critical depth",
        outgoing="exp(-w/2)*w*U(a,2,w), w=-2*i*R*sqrt(2E), a=1+i/sqrt(2E)",
        determinant="(x*cos x-(1-w/2)*sin x)*U(a,2,w)+sin(x)*w*a*U(a+1,3,w), x=R*sqrt(2(E+depth))",
        method="Acb determinant bound M on disk H=1e-8 via rectangle. Cauchy nonlinear remainder <= M*(d/H)^2/(1-d/H). Lower bound derivative by forward difference h=1e-52 minus remainder(h)/h. Rouche on d=1e-30",
        arb_bits=ctx.prec,rows=poles)
    path.write_text(json.dumps(data,indent=2)+"\n")
