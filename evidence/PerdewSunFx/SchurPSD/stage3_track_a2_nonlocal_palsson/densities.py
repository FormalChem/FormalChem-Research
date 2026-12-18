"""Radial profiles and nonconcentric three-dimensional mixtures."""
from itertools import combinations
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.special import roots_legendre

from solver import Problem, Shells

lane = solve_ivp(lambda r, y: [y[1], -2*y[1]/r-y[0]**3], (1e-7, 7),
                 [1-1e-14/6, -1e-7/3], method='DOP853', dense_output=True,
                 rtol=1e-13, atol=1e-15)
ZERO = brentq(lambda r: lane.sol(r)[0], 6.8, 7.)
LANE_MASS = 4*np.pi*(-lane.sol(ZERO)[1])/ZERO


def lane_rho(r):
    return np.maximum(lane.sol(ZERO*np.ravel(r))[0], 0).reshape(np.shape(r))**3/LANE_MASS


def radial(n, name, N, radius=1., params=None):
    edges = {'core_halo': [0., .16, 1.], 'steep': [0., .045, .19, 1.],
             'double_shell': [0., .24, .29, .78, .86, 1.]}.get(name, [0., 1.])
    chunks = np.array_split(np.arange(n), len(edges)-1)
    r, dr = [], []
    for chunk, lo, hi in zip(chunks, edges, edges[1:]):
        step = (hi-lo)/len(chunk)
        r.extend(lo+step*(np.arange(len(chunk))+.5))
        dr.extend([step]*len(chunk))
    r, dr = np.array(r), np.array(dr)
    if name == 'uniform':
        rho = np.ones_like(r)
    elif name == 'lane':
        rho = lane_rho(r)
    elif name == 'core_halo':
        rho = np.where(r < .16, 320., 1.)
    elif name == 'steep':
        rho = np.select([r < .045, r < .19], [15000., 55.], 1.)
    elif name == 'double_shell':
        rho = .002+((r > .24) & (r < .29))*8+((r > .78) & (r < .86))
    elif name == 'exponential':
        rho = np.exp(-26*r)
    elif name == 'gaussian':
        rho = np.exp(-36*r*r)
    elif name == 'cusp':
        dr, r = dr*2*r, r*r
        rho = r**(-.8)*np.exp(-24*r)
    elif name == 'layers':
        rho = .12+(1+.88*np.cos(12*np.pi*r))**2
    elif name == 'log_spline':
        rho = np.exp(np.interp(r, np.linspace(0, 1, len(params)), params))
    elif name == 'lane_warp':
        rho = lane_rho(r)*np.exp(np.interp(r, np.linspace(0, 1, len(params)), params))
    else:
        raise ValueError(name)
    volume = 4*np.pi*r**2*dr
    rho *= N/(volume @ rho)
    return Shells(radius*r, rho*volume, np.cbrt(rho)/radius)


def overlap(d, order):
    """Pair excess I for unit LE balls. Separations ensure no triple interiors."""
    if d >= 2:
        return 0.
    v, w = roots_legendre(order)
    z = (v+1)*.5
    r = (d-1+(2-d)*z)[:, None]
    s = (d-r)+(1-d+r)*z
    x, y = lane_rho(r), lane_rho(s)
    diff = (x+y)**(4/3) - x**(4/3) - y**(4/3)
    return float((np.pi/(2*d))*(2-d)*(w @ ((r*s*(1-d+r))*diff) @ w))


def droplets(n, count, d):
    """Segment, equilateral triangle, regular tetrahedron, cube. Radius one."""
    pairs = [(0, 0, d, count*(count-1)//2)] if count != 8 else [
        (0, 0, d, 12), (0, 0, np.sqrt(2.)*d, 12), (0, 0, np.sqrt(3.)*d, 4)]
    if (count in (3, 4) and d < np.sqrt(3.)) or (count == 8 and d < np.sqrt(2.)) or d < 1:
        raise ValueError('outside pair-only overlap regime')
    b = radial(n, 'lane', 1.)
    I = count*b.I + sum(w*overlap(c, n) for _, _, c, w in pairs)
    return Problem([b], [count], pairs, I)


def cloud(n, params):
    """Four disjoint supports. Variable radii, masses, profiles and angles in 3D."""
    q = np.asarray(params)
    radii = np.exp(np.r_[0., q[:3]])
    mass = np.exp(q[3:7])
    t, u, v = q[7:10]
    centers = np.array([[0., 0., 0.], [1., 0., 0.], [t, u, 0.], [.4, .36, v]])
    edges = list(combinations(range(4), 2))
    lengths = np.array([np.linalg.norm(centers[i]-centers[j]) for i, j in edges])
    scale = max((radii[i]+radii[j])/l for (i, j), l in zip(edges, lengths))
    pairs = [(i, j, l*scale*q[10], 1) for (i, j), l in zip(edges, lengths)]
    shapes = [radial(n, 'lane_warp', mass[i], radii[i], [0., q[11+i], q[15], q[16]])
              for i in range(4)]
    return Problem(shapes, pairs=pairs)

