"""Bounded numerical searches. Only rational witness checks can refute a candidate."""

from decimal import Decimal as D, localcontext
from math import comb, factorial
from random import Random
from time import monotonic


LABELS = ('dx_exp_3', 'dx_exp_2', 'diagonal_weight', 'reverse_weight')


def difference_jet(function, a, b):
    gap = a-b
    fa, fb = function(a), function(b)
    h = (fa[0]-fb[0])/gap
    ha, hb = (fa[1]-h)/gap, (h-fb[1])/gap
    haa, hab, hbb = (fa[2]-2*ha)/gap, (ha-hb)/gap, (2*hb-fb[2])/gap
    haab, habb = (haa-2*hab)/gap, (2*hab-hbb)/gap
    return (h,ha,hb,haa,hab,hbb,haab,habb),fa,fb


def point(n, alpha, beta):
    center = (-(alpha+beta)/3).exp()

    def normalized_diag(f, s, reverse=False):
        c = (-s/(3 if reverse else D(3)/2)).exp()
        r = D(1 if reverse else 2)/3
        return f[0]-c, f[1]+r*c, f[2]-r*r*c

    if n is None:
        def function(s):
            tail = (-s).exp()
            derivatives = [2*(tail-1)] + [2*(-1)**j*tail for j in range(1,4)]
            return [sum(comb(i,j)*derivatives[j]*(-1)**(i-j)*factorial(i-j)
                        /s**(i-j+1) for j in range(i+1)) for i in range(4)]

        jets, a, b = difference_jet(function,alpha,beta)
        fa = normalized_diag(a[1:],alpha)
        fb = normalized_diag(b[1:],beta)

        def diag(s, reverse=False):
            if not reverse:
                return normalized_diag(function(s)[1:],s)
            return normalized_diag(
                [2*sum(comb(k,j)*(-1)**(k-j)*factorial(k-j)
                       *((s-1+(-s).exp()) if j == 0 else (1-(-s).exp()) if j == 1
                         else (-1)**j*(-s).exp())*(k-j+1)/s**(k-j+2)
                       for j in range(k+1)) for k in range(3)],s,True)
    else:
        mass = comb(n+2,2)
        eps = D(1)/n

        def function(s):
            power = s**(n+2)
            numerator = [s-power,1-(n+2)*power/s]
            numerator += [-factorial(j)*comb(n+2,j)*power/s**j for j in (2,3)]
            return [sum(comb(i,j)*numerator[j]*factorial(i-j)/(1-s)**(i-j+1)
                        for j in range(i+1))/mass for i in range(4)]

        a, b = (-eps*alpha).exp(), (-eps*beta).exp()
        (h,ha,hb,haa,hab,hbb,haab,habb),ga,gb = difference_jet(function,a,b)
        ea, eb = -eps*a, -eps*b
        jets = (h,ea*ha,eb*hb,ea*(ea*haa-eps*ha),ea*eb*hab,eb*(eb*hbb-eps*hb),
                ea*eb*(ea*haab-eps*hab),ea*eb*(eb*habb-eps*hab))

        def diag_from_g(s, t, g):
            k = -eps*t
            return normalized_diag((g[1],k*g[2],k*(k*g[3]-eps*g[2])),s)

        fa, fb = diag_from_g(alpha,a,ga), diag_from_g(beta,b,gb)

        def diag(s, reverse=False):
            t = (-eps*s).exp()
            if not reverse:
                return diag_from_g(s,t,function(t))
            tail = t**(n+2)
            h = (n+1-(n+2)*t+tail)/mass
            dh = (-(n+2)+(n+2)*tail/t)/mass
            ddh = (n+2)*(n+1)*tail/(t*t*mass)
            h0 = h/(1-t)**2
            h1 = dh/(1-t)**2+2*h/(1-t)**3
            h2 = ddh/(1-t)**2+4*dh/(1-t)**3+6*h/(1-t)**4
            k = -eps*t
            return normalized_diag((h0,k*h1,k*(k*h2-eps*h1)),s,True)

    def logs(f):
        f0, f1, f2 = f
        l = f1/(2*f0)
        return l, f2/(2*f0)-2*l*l

    h, ha, hb, haa, hab, hbb, haab, habb = (
        jet-(-D(1)/3)**order*center
        for jet,order in zip(jets,(0,1,1,2,2,2,3,3),strict=True))
    m = D('0.5')
    la, dla = logs(fa)
    lb, dlb = logs(fb)
    root = (fa[0]*fb[0]).sqrt()
    z = hab+hbb+m*(ha+2*hb)+m*m*h
    za = haab+habb+m*(haa+2*hab)+m*m*ha
    p = (la+lb+m)*(lb+m)+dlb
    pa = dla*(lb+m)
    values = {}
    for den in (3,2):
        u = za+z/den
        v = -root*(pa+(la+D(1)/den)*p)
        values[f'dx_exp_{den}'] = (u+v)/(abs(u)+abs(v))
    for name in LABELS[2:]:
        rev = name == 'reverse_weight'
        vshift = m-(logs(diag(alpha,True))[0] if rev else la)
        yshift = m+logs(diag(alpha-beta,rev))[0]
        u = hab+hbb+vshift*hb+yshift*(ha+hb)+vshift*yshift*h
        v = -root*((la+lb+vshift)*(lb+yshift)+dlb)
        values[name] = (u+v)/(abs(u)+abs(v))
    return values


def scan(seconds=100):
    started = monotonic()
    rng = Random(1719)
    counts = {key: 0 for key in LABELS}
    worst = {key: (D('Infinity'), None) for key in LABELS}
    witnesses = {}
    degrees = [None]+list(range(1,1001))
    visited = set()
    points = [
        ('1e-12','1e-12'), ('1e-8','1'), ('1','1e-12'), ('100','1e-8'),
        ('100','1'), ('100','100'), ('100','1000'), ('1e-8','1000'),
        ('10','0.3'), ('6','20'), ('1','7'), ('15','1'),
    ]

    def check(n,beta,q):
        beta,q = D(beta),D(q)
        with localcontext() as ctx:
            ctx.prec = 155
            values = point(n,beta+q,beta)
        visited.add(n)
        for name,value in values.items():
            counts[name] += 1
            if value < worst[name][0]:
                worst[name] = (value,(n,str(beta),str(q)))
            if value < D('-1e-60') and name not in witnesses:
                witnesses[name] = (n,str(beta),str(q),str(value))
                print('candidate lead',name,witnesses[name],flush=True)

    for n in degrees:
        for beta,q in points:
            if monotonic()-started >= seconds:
                break
            check(n,beta,q)
        else:
            continue
        break
    for _ in range(50000):
        if monotonic()-started >= seconds:
            break
        n = rng.choice(degrees)
        check(n,repr(10**rng.uniform(-8,2.45)),repr(10**rng.uniform(-11,3)))
    print('exploration degrees',len(visited),'counts',counts,flush=True)
    print('smallest numerical margins', {name:(f'{v:.8E}',p) for name,(v,p) in worst.items()},
          flush=True)


if __name__ == '__main__':
    scan()
