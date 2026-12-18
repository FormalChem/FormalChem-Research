"""Projected angular operators. Numerical diagnostics, no interval enclosures."""
import numpy as np
from scipy.special import roots_legendre

from kernels import C0


def angular_modes(b, mellin, order, ell_max):
    """Radial matrices of a F a. Separate the 1/d singularity analytically.

    The angular mean of P_l(cos(theta))/d is (min/max)^l / ((2l+1)max).
    For l>L, subtract all computed projections from the regular part.
    Cauchy-Schwarz on the remainder gives RMS/sqrt(2L+3).
    Take the Perron root of the resulting entrywise absolute envelope.
    """
    r = b.r
    i, j = np.triu_indices(len(r))
    hi, lo = r[j], r[i]
    big = np.maximum(b.a[i], b.a[j])
    t = np.minimum(b.a[i], b.a[j])/big
    g = np.sqrt(b.m/b.a)
    d0 = hi-lo
    z, w = roots_legendre(order)
    d = d0[:, None]+lo[:, None]*(1+z)
    cos = 1-(d-d0[:, None])*(d+d0[:, None])/(2*hi*lo)[:, None]
    sing = mellin(t, np.zeros_like(t))
    regular = mellin(t[:, None], big[:, None]*d) - sing[:, None]
    remainder = ((regular**2/d) @ w)/(2*hi)
    weighted = regular*w
    factor = .5*g[i]*g[j]
    def matrix(data):
        out = np.zeros((len(r),)*2)
        out[i, j] = out[j, i] = factor*data
        return out
    lp = ell_max+1
    p, old = np.ones_like(d), np.zeros_like(d)
    # Midpoint error at s=r. For K_l the jump of d_s K_l is -1/r^2
    # independently of l. The diagonal correction to the composite rule is
    # jump * dr^2 / 12. Keep both estimates for radial refinement diagnostics.
    dr = b.m/(4*np.pi*r*r*b.a**3)
    shift = -.5*g*g*sing[i == j]*dr/(12*r*r)
    e, raw = [], []
    for ell in range(ell_max+1):
        reg = .5*np.sum(weighted*p, axis=1)/hi
        entry = sing*(lo/hi)**ell/((2*ell+1)*hi)+reg
        remainder -= (2*ell+1)*reg**2
        M = matrix(entry)
        raw.append(float(-np.linalg.eigvalsh(M)[0]))
        M.flat[::len(r)+1] += shift
        e.append(float(-np.linalg.eigvalsh(M)[0]))
        p, old = ((2*ell+1)*cos*p-ell*old)/(ell+1), p
    rms = np.sqrt(np.maximum(remainder, 0))
    tail = matrix(np.abs(sing)*(lo/hi)**lp/((2*lp+1)*hi)+rms/np.sqrt(2*lp+1))
    tail_norm = np.linalg.eigvalsh(tail)[-1]
    need = max(0, max(e), tail_norm)
    return dict(c=min(C0, need), estimated_need=need, minus_min_eigs=e, ell_max=ell_max,
                uncorrected_c=max(max(raw), tail_norm, 0),
                tail_bound=tail_norm, order=order, min_bessel_remainder=remainder.min())

