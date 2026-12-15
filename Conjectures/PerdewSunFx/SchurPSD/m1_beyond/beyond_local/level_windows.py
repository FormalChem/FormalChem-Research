"""Cut bounds from correlations of disjoint density levels under a spherical displacement.

At scale s write A=1_{1 <= a/s < exp(w)}, B=1_{exp(-d) <= a/s < exp(w-d)}.
Take d >= w. T_s is convolution by a probability shell s^3 K(s r). Its
Fourier multiplier is an average of sinc and lies in [m,1], m=-0.218.
For q>0, polarize the two disjoint fields sqrt(q) A +/- B/sqrt(q):
  2 <A,T_s B> <= (1-m)/2 (q |A| + |B|/q).
Integrate against s^4 ds/s. The optimal q is exp(2d), and the cost
per integral(a^4) is (1-m)*exp(2d)*(1-exp(-4w))/4.
The kernel M is the resulting sum of the two ordered cross terms. All
inequalities hold in R^3, including when a vanishes. Volume truncation
and monotone convergence handle unbounded domains. The local comparator L
is the symmetrized integral of K_s (q A^2+B^2/q) at the endpoints,
with the SAME integral cost as M. M<L away from its cross window and
M can exceed L inside it. This redistribution is what can cut a pair LP.
"""
from pathlib import Path
import numpy as np
from scipy.optimize import brentq

DATA = Path(__file__).resolve().parents[1]
LOWER = -0.218


def sinc_floor():
    x = brentq(lambda t: t*np.cos(t)-np.sin(t), np.pi, 1.5*np.pi)
    # tan(x)=x at the extrema. All subsequent lobes have |sinc| <= 1/(2pi).
    return np.sin(x)/x


def interval_shell(u, low, high, inner, outer):
    """Integral of s^6 K(su) ds between the two endpoint density cutoffs."""
    u, low, high = np.broadcast_arrays(u, low, high)
    if inner <= 0 or outer <= inner:
        raise ValueError("shell radii must satisfy 0 < inner < outer")
    positive = u > 0
    safe_u = np.where(positive, u, 1.)
    lo = np.maximum(low, inner/safe_u)
    hi = np.minimum(high, outer/safe_u)
    return np.where(positive & (hi > lo), (hi**7 - lo**7) *
                    3/(28*np.pi*(outer**3-inner**3)), 0.)


def cross(theta, u, w, d, inner, outer):
    if d < w:
        raise ValueError("overlapping level intervals")
    lower = np.exp(-w)
    return interval_shell(u, np.maximum(lower, theta*np.exp(d-w)),
                          np.minimum(1., theta*np.exp(d)), inner, outer)


def cost(w, d):
    return (1-LOWER)*np.exp(2*d)*(-np.expm1(-4*w))/4


def comparator(theta, u, w, d, inner, outer):
    def endpoint(a):
        return (np.exp(2*d)*interval_shell(u, a*np.exp(-w), a, inner, outer)
                + np.exp(-2*d)*interval_shell(u, a*np.exp(d-w), a*np.exp(d), inner, outer))
    return (1-LOWER)*(endpoint(1.) + endpoint(theta))/4


def price_bank():
    assert LOWER <= sinc_floor() < -0.217
    with np.load(DATA/'mellin_mod_converged.npz') as data:
        mu, ts, us = data['mu2d'], data['theta_grid'], data['u_grid']
        mask = mu > 0
        t, u = np.broadcast_arrays(ts[:, None], us)
        t, u, weight = t[mask], u[mask], mu[mask]
        energy = np.sum(weight*t**3)
        assert abs(energy - data['C']) < 1e-9
    rays = []
    for w in (.08,.13,.2,.3,.45,.65,.85):
        for d in np.arange(w, 1.65, .085):
            for ratio in (1.12, 1.35, 1.7):
                for center in np.geomspace(.20, 1.35, 28):
                    inner, outer = center/ratio**.5, center*ratio**.5
                    value = cross(t,u,w,d,inner,outer)
                    price = float((2*u*weight)@value/cost(w,d))
                    rays.append((price, w, d, inner, outer))
    return sorted(rays, reverse=True), energy, np.sum((weight*t**3)[t<1])/energy


if __name__ == '__main__':
    rays, energy, share = price_bank()
    print('stored grid witness energy, mixed fraction', energy, share)
    print('best integral / universal cap, (w,d,Rmin,Rmax)', rays[0])


def hat_grid(z, knots):
    """Ordinary linear hats including no extrapolation at either end."""
    idx = np.searchsorted(knots, z, side='right')-1
    keep = (idx>=0) & (idx<len(knots)-1)
    i = np.clip(idx, 0, len(knots)-2)
    f = np.clip((z-knots[i])/(knots[i+1]-knots[i]),0,1)
    return i, keep*(1-f), keep*f


def normalized_resolvent(mu, theta, u, knots):
    """Matrix for a radius-one spherical displacement with marks v(a/s).

    Let M=(|v(u)v(theta*u)|-v(u)v(theta*u))/(4 pi r^7). Then
    int M <= (1-m) int a^4 * int v(z)^2/z^5 dz. For two NONNEGATIVE
    interpolants f,g on disjoint hat supports use v=f-g. In this case
    M = 2*(f(u)g(tu)+g(u)f(tu))/(4 pi r^7). Columns below give the
    numerator before sign selection and denominator without (1-m).
    """
    from scipy.special import roots_legendre
    n = len(knots)
    mat = np.zeros((n, n))
    good = (u > 0) & (mu > 0)
    x, y, weight = u[good], theta[good]*u[good], mu[good]/(2*np.pi*u[good]**6)
    ix, a, b = hat_grid(x, knots)
    iy, c, d = hat_grid(y, knots)
    for di, va in enumerate((a,b)):
        for dj, vb in enumerate((c,d)):
            np.add.at(mat, (ix+di,iy+dj), weight*va*vb)
    quad, weights = roots_legendre(16)
    cost_mat = np.zeros_like(mat)
    for i,(lo,hi) in enumerate(zip(knots,knots[1:])):
        z = (lo+hi)/2 + quad*(hi-lo)/2
        v = np.array([(1-quad)/2,(1+quad)/2])
        cost_mat[i:i+2,i:i+2] += (v*(weights*(hi-lo)/2/z**5))@v.T
    return mat+mat.T, cost_mat


def sign_price(mu, t, u, knots, seed):
    """Select alternating/disordered disjoint marks; v is zero at sign switches."""
    from scipy.linalg import eigh
    rng = np.random.default_rng(seed)
    mat, denom = normalized_resolvent(mu,t,u,knots)
    n = len(knots)
    best = (0.,np.zeros(n))
    for repeat in range(320):
        if repeat<60:
            period = 3+(repeat//6)
            signs = np.sign(np.sin((np.arange(n)+.2+repeat%6)*np.pi/period))
        else:
            signs = rng.choice([-1.,1.],n)
        switches = (signs[1:]!=signs[:-1]).nonzero()[0]
        signs[switches] = 0
        signs[[0,-1]] = 0
        keep = np.flatnonzero(signs)
        if len(keep)<2 or np.all(signs[keep]==signs[keep[0]]):
            continue
        cross_mask = signs[:,None]*signs[None,:]<0
        b = denom[np.ix_(keep,keep)]
        a = (mat*cross_mask)[np.ix_(keep,keep)]
        _, v = eigh(a,b,subset_by_index=(len(keep)-1,len(keep)-1))
        # A normalized positive trial. Numerical optimization is just a lower bound on best price.
        amp = np.zeros(n)
        amp[keep]=np.abs(v[:,0])
        price = float(amp@(mat*cross_mask)@amp/(amp@denom@amp)/(1-LOWER))
        if price > best[0]:
            best = (price, signs*amp)
    return best


def discrete_pairs():
    with np.load(DATA/'mellin_mod_converged.npz') as data:
        t,u=np.broadcast_arrays(data['theta_grid'][:,None],data['u_grid'])
        return data['mu2d'].ravel(),t.ravel(),u.ravel()


def continuous_pairs(order):
    """Quadrature for the mixed-theta part of the saved bin density.
    The equal-theta bins and smooth Gaussians all live at theta=1, which contributes
    zero to every disjoint-mark cut, so can be left out of the pricing sum.
    The factor 4*pi*u converts p dtheta du to the stored dual row convention.
    """
    from scipy.special import roots_legendre
    with np.load(DATA/'primal_mod.npz') as d:
        ts,us,p = d['th_edges'],d['u_edges'],d['p_sol']
    q,wt=roots_legendre(order)
    def nodes(edges):
        h=np.diff(edges)[:,None]/2
        return (edges[:-1,None]+h*(q+1)).ravel(), (h*wt).ravel()
    t,tw=nodes(ts)
    u,uw=nodes(us)
    vals=p[:(len(ts)-1)*(len(us)-1)].reshape(len(ts)-1,-1)
    mu=np.repeat(np.repeat(vals,order,axis=0),order,axis=1)*tw[:,None]*(4*np.pi*u*uw)
    t,u=np.broadcast_arrays(t[:,None],u[None,:])
    return mu.ravel(),t.ravel(),u.ravel()


def radial_mark_price(amp,knots,mu,t,u):
    mat,cost_mat=normalized_resolvent(mu,t,u,knots)
    opposite = amp[:,None]*amp[None,:]<0
    return (np.abs(amp)@(mat*opposite)@np.abs(amp)/((1-LOWER)*(amp@cost_mat@amp)))


def kernel_mark(amp, knots, theta, u):
    """2*u*M(1,theta,u)/cap. It multiplies the same LP rows as the saved dual weights."""
    _, cm = normalized_resolvent(np.array([]),np.array([]),np.array([]),knots)
    norm=(1-LOWER)*(amp@cm@amp)
    x=np.interp(u,knots,amp,left=0.,right=0.)
    y=np.interp(theta*u,knots,amp,left=0.,right=0.)
    value=np.maximum(0.,-2*x*y)
    return value / (2*np.pi*norm*np.where(u>0,u,1.)**6)
