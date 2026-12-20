"""Sufficient rational certificate on each whole radial rectangle, -1 <= t <= 1.

With D=x²+y²-2xyt and Y=m+ux+vy-g*t+B*(3t²-1), verify
    (x²+y²+beta)² - D Y² >= 0.
Hence for positive distance, Y <= (x²+y²+beta)/sqrt(D), even if Y < 0.
x,y use tensor Bernstein degree (4,4). Each coefficient is certified for
all t by exact midpoint subdivision of degree 3 or 5 Bernstein rows.
"""
from functools import lru_cache
from math import comb, lcm

from forest import Q, geo, positive

GRID = 1000000


@lru_cache(maxsize=4096)
def moments(l,h):
    # 12 times the degree-4 Bernstein coefficients of x^p.
    return [[(12//comb(4,p))*sum(comb(k,j)*comb(4-k,p-j)*l**(p-j)*h**j
                                 for j in range(p+1)) for p in range(5)]
            for k in range(5)]


@lru_cache(maxsize=8192)
def radial(first,second):
    scale = lcm(*(x.denominator for x in first+second),geo.BETA.denominator)
    xs,ys = [moments(*(int(x*scale) for x in pair)) for pair in (first,second)]
    b = int(geo.BETA*scale**2)
    rows = []
    for x in xs:
        for y in ys:
            # Each row contains coefficients times 144 in scaled radii.
            a = (x[4]*12+2*x[2]*y[2]+12*y[4]+24*b*(x[2]+y[2])+144*b*b)
            d = 12*(x[2]+y[2]), 2*x[1]*y[1]
            dx = 12*x[3]+x[1]*y[2], 2*x[2]*y[1]
            dy = 12*y[3]+x[2]*y[1], 2*x[1]*y[2]
            dxx = 12*x[4]+x[2]*y[2], 2*x[3]*y[1]
            dxy = x[3]*y[1]+x[1]*y[3], 2*x[2]*y[2]
            dyy = 12*y[4]+x[2]*y[2], 2*x[1]*y[3]
            rows.append((a,*d,*dx,*dy,*dxx,*dxy,*dyy))
    return scale,rows


def valid_pair(first, second, u, v, m, g, B):
    scale, rows = radial(first,second)
    # Use z=(t+1)/2. Multiply Y by scale*den, D by scale².
    den = lcm(u.denominator,v.denominator,m.denominator,g.denominator,B.denominator)
    i,j = int(u*den),int(v*den)
    ii,ij,jj = i*i,2*i*j,j*j
    a,b,c = [int(k*den)*scale for k in (m+g+2*B,-2*g-12*B,12*B)]
    aa,ab,bb,bc,cc = a*a,2*a*b,b*b+2*a*c,2*b*c,c*c
    dd = den*den
    for A,d,e,r,s,h,k,w,x,y,z,l,n in rows:
        # D*(ux+vy) and D*(ux+vy)^2 in scaled variables.
        p,q = i*r+j*h,i*s+j*k
        f,t = ii*w+ij*y+jj*l, ii*x+ij*z+jj*n
        d,e,p,q,f,t = d+e,-2*e,p+q,-2*q,f+t,-2*t
        r0 = A*dd-d*aa-2*p*a-f
        r1 = -d*ab-e*aa-2*(p*b+q*a)-t
        r2 = -d*bb-e*ab-2*(p*c+q*b)
        r3 = -d*bc-e*bb-2*q*c
        if not c:
            row = [3*r0,3*r0+r1,3*r0+2*r1+r2,3*(r0+r1+r2+r3)]
        else:
            r4,r5 = -d*cc-e*bc,-e*cc
            row = [10*r0,10*r0+2*r1,10*r0+4*r1+r2,10*r0+6*r1+3*r2+r3,
                   10*r0+8*r1+6*r2+4*r3+2*r4,10*(r0+r1+r2+r3+r4+r5)]
        if not positive(row,10):
            return False
    return True


def field(box,dual):
    K,s,U,V = dual
    c = [(1+geo.BETA/hi**2)/4 for _,hi in box]
    mat = [[Q(0)]*5 for _ in box]
    for (i,j),k in zip(geo.PAIRS,K):
        mat[i][j] = mat[j][i] = k
    const = -sum(c[i]*(sum(k*k for k in row)+s[i]**2) for i,row in enumerate(mat))
    const -= sum(v*v for row in U+V for v in row)
    angular = []
    for i,j in geo.PAIRS:
        g = -2*(c[i]*(1-s[i])+c[j]*(1-s[j]))*mat[i][j]
        g -= 2*sum(c[k]*mat[k][i]*mat[k][j] for k in range(5))
        g -= 2*sum(row[i]*row[j] for row in U)
        B = sum((row[i]*row[j] for row in V),Q(0))
        angular.append((g,B))
    return const,angular


def certify(box,dual,planes):
    const, angular = field(box,dual)
    slope = [Q(-geo.Z)]*5
    for (i,j),(u,v,m) in zip(geo.PAIRS,planes):
        slope[i] += u
        slope[j] += v
        const += m
    bound = const + sum(geo.min_1d_q(i,*box[i],s) for i,s in enumerate(slope))
    if bound < geo.TARGET:
        return None
    for idx,((i,j),(g,B)) in enumerate(zip(geo.PAIRS,angular)):
        u,v,m = planes[idx]
        # Sampling may miss an angular minimum. Lower m only with spare margin.
        for loss in (0,10,100,1000,10000,100000):
            delta = Q(loss,GRID)
            if bound-delta < geo.TARGET:
                return None
            if valid_pair(box[i],box[j],u,v,m-delta,g,B):
                planes[idx] = (u,v,m-delta)
                bound -= delta
                break
        else:
            return None
    return bound
