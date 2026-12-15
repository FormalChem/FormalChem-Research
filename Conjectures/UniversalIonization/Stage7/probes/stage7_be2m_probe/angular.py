"""Six-particle angular square completion and the screened weighted radial form."""
from pathlib import Path
import sys

import numpy as np
from scipy.linalg import eigh_tridiagonal
from gmpy2 import mpq as Q
from flint import ctx

PROBES = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROBES / 'stage6_be2m_probe'))
import powers
from weighted import bd

# p=3/2, u_i=sqrt(r_i), X=sum r_i. A_lij=(u_i+u_j) sum_k a_kl v_ij^k
# is PSD: (sqrt(r)+sqrt(s))/(r+s) = (1+v)/(sqrt(r)+sqrt(s)),
# v=2 sqrt(rs)/(r+s). Use Schur products of Cauchy kernels. Diagonal
# 2 C_l u_i. Take the normalized real spherical harmonic feature Phi_l.
# Then Phi_l(n).Phi_l(m)=P_l(n.m), -Delta Phi_l=L_l Phi_l, L_l=l(l+1).
# For any unit tangent e, |dPhi_l(e)|^2=P_l'(1)=L_l/2.
#
# Reserve c_il=theta_l/(2 u_i) of the angular kinetic on sphere i for l.
# Use exp(-Phi_l(n_i).w_il), w_il=t_l/(2 L_l c_il) sum_{j!=i} A_lij Phi_l(n_j).
# Its Laplacian term cancels t_l times the off-diagonal Gram sum. Write
# Q_l=sum A_lij P_lij>=0. In the gradient one can add j=i since Phi.dPhi=0.
# Cauchy in the Gram space gives c_il |d log|^2 <=
# t_l^2 A_lii Q_l/(8 L_l c_il). The remaining (1-t_l) Q_l/2 pays for
# all gradients if (1-t_l) = t_l^2 X C_l/(L_l theta_l).
# Choose theta_l to attain a rational t_l at X0. The root t_l(X) is convex
# decreasing, so its tangent gives a lower bound on the diagonal gain
# sum_l C_l t_l(X) sum_i u_i. Use X sum_i u_i <= 6 sum_i r_i^(3/2).
COEFF = {(0,0):740251, (2,1):214550, (3,1):94530, (2,2):38784,
         (3,2):31757, (3,5):5826, (5,6):2734}
GEO = powers.geo
C = {l:Q(sum(a for (k,j),a in COEFF.items() if j==l),GEO.DEN) for l in [1,2,5,6]}
GAMMA = 5*Q(COEFF[0,0],GEO.DEN)-sum(C.values())


def gram():
    # Squared pair-ratio minorant on the unit square:
    # 4 (1-v^2 w) P(v,2w-1)^2 <= (2-v)^2. All Bernstein operations
    # are on integers. Positivity of the unsquared P is not required.
    poly = {(k,j):sum(COEFF.get((k,l),0)*GEO.LEGENDRE[l][j] for l in range(j,7))
            for k in range(6) for j in range(7)}
    rem = GEO.multiply({(0,0):-4,(2,1):4},GEO.multiply(poly,poly))
    for i,v in enumerate([4,-4,1]):
        rem[i,0] = rem.get((i,0),0)+GEO.DEN**2*v
    todo = [(GEO.bernstein(rem),0)]
    leaves = depth = 0
    while todo:
        rows,n = todo.pop()
        if all(min(row)>=0 for row in rows):
            leaves += 1
            depth = max(depth,n)
        elif n>=40:
            raise ArithmeticError("pair minorant")
        elif n%2:
            todo.extend((list(zip(*r)),n+1) for r in GEO.bisect_rows(list(zip(*rows))))
        else:
            todo.extend((r,n+1) for r in GEO.bisect_rows(rows))
    return dict(den=GEO.DEN,coeffs=[[*k,v] for k,v in COEFF.items()],
                leaves=leaves,max_depth=depth,gamma=GAMMA)


T = dict(zip(C,map(Q,['.216','.411','.690','.734'])))


def tangent(theta):
    weights = {l:C[l]*t*t/(l*(l+1)*(1-t)) for l,t in T.items()}
    x = theta/sum(weights.values())
    h = sum(C[l]*t*(1-t)/(2-t) for l,t in T.items())/x
    boost = sum(C[l]*t for l,t in T.items())+h*x
    return x, h, boost, 6*h, {l:x*a for l,a in weights.items()}


def preview(b, d, theta, lam, U, M=40, n=1200, start=None):
    # Finite differences only propose Laplace and spectral parameters.
    x, h, boost, fee = map(float, tangent(theta)[:4])
    D = d - 3*lam**2 - fee
    G = 4 - float(GAMMA) - boost - .75*lam
    r = 15*np.arange(1,n+1)/(n+1)
    step = 15/(n+1)
    a = 4*(np.arange(M+1)/M)**2
    z = (a[:-1]**2+a[:-1]*a[1:]+a[1:]**2)/3
    w = 2*np.diff(a)/np.sqrt(np.pi)
    y = np.outer(r**2, z)
    P = np.exp(-y)
    B = y*P**2
    K = (b+(r-step/2)**1.5)/(2*b*step**2)
    diag = K+(b+(r+step/2)**1.5)/(2*b*step**2)-4/r
    diag += (D*r**1.5-G*r**.5-3/16/r**.5)/b
    ang = 1/r**2+(1-theta)/(b*np.sqrt(r))
    def fun(v, full=False):
        m, u = v.reshape(2,-1)
        W = w*np.exp(-u)
        F0 = P*m-.5*P**2
        V = F0@((1+u)*W)-B@W
        constant = .5*np.sum((1+u)*W*m*m)
        rows = []
        for l,k in [(0,3), (1,1)]:
            ev, vec = eigh_tridiagonal(diag+V+l*ang,-K[1:],select='i',select_range=(0,k-1))
            for j in range(k):
                rows.extend([(ev[j],l,j,vec[:,j]**2)]*(4*l+2))
        occupied = sorted(rows,key=lambda row:row[0])[:6]
        rho = sum(row[-1] for row in occupied)
        value = sum(row[0] for row in occupied)-constant
        if full:
            return b*(value-U+d-3*lam**2), [(float(v),l,j) for v,l,j,_ in occupied]
        dm = (rho@P-m)*(1+u)*W
        du = (rho@B-u*(rho@F0-.5*m*m))*W
        return -value, -np.r_[dm,du]
    from scipy.optimize import minimize
    init = np.r_[2*np.exp(-.13*z)+4*np.exp(-6*z),.25*z]
    res = minimize(fun,init if start is None else start,jac=True,method='L-BFGS-B',
                   bounds=[(0,6)]*M+[(0,22)]*M,options={'maxiter':70,'ftol':1e-10,'maxcor':25})
    return res.x,fun(res.x,True)


def inertia(mesh, beta, D, G, theta, ell, tau):
    """Stage 6 cell comparison, retaining 1-theta of the r^(3/2) centrifugal term."""
    down, up = powers.down, powers.up
    h = mesh[0][1]
    # Dirichlet u(0)=0, |u(r)|^2 <= r * integral_0^h |u'|^2.
    edge = (Q(1,2)-4*h-(max(tau,0)+G*up(h)/beta)*h*h/2-h*up(h)/(8*beta))/h
    if edge <= 0 or min(mesh[0][2:]) < 0:
        raise ArithmeticError("first cell")
    diag = [bd.interval(bd.S*edge)]
    off = []
    L = Q(ell*(ell+1),2)
    A0 = (1-theta)*L-Q(3,16)
    for a,r,u,v in mesh[1:]:
        K = (1+a*down(a)/beta)/2
        m = (a+r)/2
        h = r-a
        def pot(x,w):
            # Tangents for convex summands, chords for concave summands.
            extra = -G*(x+m)/(2*down(m))+D*down(m)*(3*x-m)/2
            extra += A0/down(x) if A0 <= 0 else A0*(3*m-x)/(2*m*up(m))
            return w-4/x+L/m**2*(1-2*(x-m)/m)-tau+extra/beta
        left,right = pot(a,u),pot(r,v)
        if min(left,right)>=0 and max(left,right)*h*h>=K/2:
            left=right=Q(0)
        c = max(abs(left),abs(right))
        eps = max(Q(1,10**8),c*h*h/(8*K))
        if 3*a<m or 3*m<r or c*(1+1/eps)*h*h>=9*K:
            raise ArithmeticError("cell remainder")
        left -= c*eps
        right -= c*eps
        x,y = bd.interval(bd.S*(K/h+h*(3*left+right)/12))
        diag[-1] = (diag[-1][0]+x,diag[-1][1]+y)
        diag.append(bd.interval(bd.S*(K/h+h*(left+3*right)/12)))
        off.append(bd.interval(bd.S*(h*(left+right)/12-K/h)))
    return bd.inertia(diag,off)


def certify(U, d=Q('.1095'), sub=512, z=None, levels=None):
    ctx.prec = 160
    U = Q(str(U))
    beta, theta, lam = map(Q, ['.077', '.233', '.041'])
    proof = gram()
    x, h, boost, fee, splits = tangent(theta)
    D0 = d-3*lam**2
    D = D0-fee
    G = 4-GAMMA-boost-3*lam/4
    if z is None:
        v, _ = preview(*map(float,(beta,d,theta,lam,U)), M=64, n=1600)
        z = [int(round(y*10**6)) for y in v]
    n = len(z)//2
    co = []
    constant = Q(0)
    for i in range(n):
        a,b = 4*Q(i,n)**2, 4*Q(i+1,n)**2
        m,u = Q(z[i],10**6),Q(z[n+i],10**6)
        X = (a*a+a*b+b*b)/3
        w = bd.lower(2*bd.A(b-a)*(-bd.A(u)).exp()/bd.arb.pi().sqrt())
        if w<=0 or min(m,u)<0:
            raise ArithmeticError("Laplace tangent")
        constant += w*(1+u)*m*m/2
        co.append((X,w*(1+u)*m,Q(0),-w*(1+u)/2,-w))
    end = 25
    mesh = bd.cells(co,sub,end,Q(0))
    tail = -Q(4,end)+(D*125-5*G-Q(3,80))/beta+sum(c+w/5 for _,_,_,c,w in co)
    if not 3*D*end>G>0:
        raise ArithmeticError("tail monotonicity")
    rows = []
    vals = []
    if levels is None:
        levels = ['-7.813','.789','5','3.969']
    for (l,j),value in zip([(0,0),(0,1),(0,2),(1,0)],levels,strict=True):
        tau = Q(value)
        idx = inertia(mesh,beta,D,G,theta,l,tau)
        print('index', l, j, tau, idx, flush=True)
        if tau>=tail or idx>j:
            raise ArithmeticError((l,j,tau,idx,tail))
        vals.extend([tau]*(2 if l==0 and j<2 else 6))
        rows.append([l,j,str(tau),idx])
    occ = sum(sorted(vals)[:6])
    residual = beta*(occ-constant-U+D0)
    return dict(p='3/2', beta=beta,theta=theta,t=T,theta_by_l=splits,lambda_gradient=lam,
                gram=proof, X0=x,tangent_abs_slope=h, gamma_increment=boost,
                d_cost=fee, D0=D0,D=D,G=G, d=d, coefficients_micro=z,
                constant=constant,subdivisions=sub,mesh_cells=len(mesh),
                tail_start=end,tail_floor=tail,sturm=rows,occupation=occ,
                weighted_residual=residual,global_margin_Ha=-d if residual>0 else None)
