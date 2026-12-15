"""Continuum energy brackets independent of the floating CI calculations."""
from functools import cache
from itertools import product
from math import comb, factorial
from atomic_ci import HERE, json, np, save, hydrogenic_floor
from flint import arb, ctx, fmpq as Q
from pyscf.data import elements
from scipy.optimize import minimize
from sympy.physics.wigner import wigner_3j

ctx.prec = 256
DEN = 10**12


def rounded(x, up=False):
    x = arb(x)*DEN
    end = x.upper().ceil() if up else x.lower().floor()
    return Q(int(end.unique_fmpz()),DEN)


def screened_lower(z,n):
    # For r,s>=0, 1/(r+s) is a Gram kernel of exp(-r*t). Subtract
    # a shell of weight q at R. Removing diagonal terms gives
    # W >= q sum_i 1/(r_i+R) - q^2/(4R) - sum_i 1/(4r_i).
    # q/(r+R) >= q(2h-h^2)/r - qRh^2/r^2 by a square.
    # Each partial-wave min-max level may use a different h.
    labels = [(i,l) for i in range(1,13) for l in range(i)]
    principal, ell = np.array(labels).T[:,:,None]
    multiplicity = (4*ell+2).ravel()
    t = (ell+.5)**2/2 * np.linspace(0,.999,96)
    m = principal-ell-.5+np.sqrt((ell+.5)**2-2*t)

    def estimate(x, return_h=False):
        q,r = x
        h = np.minimum(1.,np.sqrt(t/(q*r)))
        levels = (z+.25-q*h*(2-h))**2/(2*m**2)
        if return_h:
            return h[np.arange(len(labels)),np.argmin(levels,axis=1)]
        vals = np.repeat(levels.min(axis=1),multiplicity)
        return np.partition(-vals,n-1)[:n].sum()*-1+q*q/(4*r)

    opt = minimize(estimate,[z*.48,.2],method="Nelder-Mead",
                   bounds=[(.01,z),(.001,10)],options={"maxiter":150})
    q,R = [Q(round(x*10**6),10**6) for x in opt.x]
    choices = estimate([float(arb(q)),float(arb(R))],True)
    levels = []
    for (i,l),x in zip(labels,choices):
        h = Q(int(x*10**8),10**8)
        radicand = (l+Q(1,2))**2-2*q*R*h**2
        if not (radicand>0 and 0<=h<=1 and 0<q<=z):
            raise ArithmeticError("subcritical comparison")
        charge = z+Q(1,4)-q*h*(2-h)
        m_eff = arb(i-l)-arb(1)/2+arb(radicand).sqrt()
        e = rounded(-arb(charge)**2/(2*m_eff**2))
        levels.append((e,i,l,h,4*l+2))
    # The unscreened comparison h=0 bounds all omitted principal levels.
    tail = -(z+Q(1,4))**2/(2*13**2)
    levels.append((tail,13,0,Q(0),n))
    remaining = n
    bound = -q*q/(4*R)
    for e,i,l,h,count in sorted(levels):
        take = min(remaining,count)
        bound += take*e
        remaining -= take
        if remaining==0:
            break
    return bound, dict(q=str(q),R=str(R),h_numerators=[int(h*10**8) for _,_,_,h,_ in levels[:-1]],
                       lower_Ha=str(rounded(bound)))


@cache
def radial(n,l):
    # Unnormalized hydrogenic radial polynomial, unit charge.
    p = {j+l:Q((-1)**j*comb(n+l,n-l-1-j),factorial(j))*Q(2,n)**j
         for j in range(n-l)}
    norm = sum(a*b*moment(i+j+2,Q(2,n)) for i,a in p.items() for j,b in p.items())
    return p,norm


@cache
def moment(n,x):
    return factorial(n)/x**(n+1)


@cache
def triangle(i,j,x,y):
    # r>s, t=r-s. All exponents and moments are rational.
    return sum(comb(i,k)*moment(k,x)*moment(i+j-k,x+y) for k in range(i+1))


def density(a,b):
    u,v = radial(*a)[0],radial(*b)[0]
    p = {}
    for (i,x),(j,y) in product(u.items(),v.items()):
        p[i+j] = p.get(i+j,0)+x*y
    return p,Q(1,a[0])+Q(1,b[0])


def interaction(d1,d2,k):
    left,x = d1
    right,y = d2
    return sum(u*v*(triangle(i+1-k,j+2+k,x,y)+triangle(j+1-k,i+2+k,y,x))
               for i,u in left.items() for j,v in right.items())


@cache
def slater(a,b):
    norm = radial(*a)[1]*radial(*b)[1]
    J = interaction(density(a,a),density(b,b),0)/norm
    ab = density(a,b)
    l,m = a[1],b[1]
    K = sum(Q(str(wigner_3j(l,m,k,0,0,0)**2))*interaction(ab,ab,k)
            for k in range(abs(l-m),l+m+1,2))/norm
    return J,K


@cache
def filling(n):
    counts = list(elements.CONFIGURATION[min(n,118)])
    counts[0] += max(0,n-118)
    occupied = {}
    T = Q(0)
    for l, count in enumerate(counts):
        k,d = l+1, 2*l+1
        while count:
            a = min(count,d)
            b = min(count-a,d)
            occupied[k,l] = (a,b)
            T += Q(a+b,2*k*k)
            k += 1
            count -= a+b
    W = Q(0)
    for i,j in product(occupied,repeat=2):
        J,K = slater(i,j)
        d = 2*i[1]+1
        for s,t in product((0,1),repeat=2):
            a,b = occupied[i][s],occupied[j][t]
            if i==j and s==t:
                # Uniform fixed-size subset. J-K vanishes on the diagonal.
                if a>=2:
                    W += Q(a*(a-1)*d,d-1)*(J-K)
            else:
                W += a*b*(J-(s==t)*K)
    return T,W/2


def upper(z,n):
    T,W = filling(n)
    strength = 2*z*T-W
    if not strength>0:
        raise ArithmeticError("dilation")
    return -strength**2/(4*T)


def sector(z,n,old):
    lower, details = screened_lower(z,n)
    pauli = Q(str(hydrogenic_floor(z,n)))
    floor = max(lower,pauli)
    trial = upper(z,n)
    best = min(old,trial)
    if z==2 and n>=2:
        floor = max(floor,Q(-1451869,500000))
    return best, dict(N=n,hydrogenic_floor_Ha=str(pauli),screen=details,
                      compact_trial_Ha=str(rounded(trial,True)),
                      interval_Ha=[str(rounded(floor)),str(rounded(best,True))])


def run():
    trials = json.loads((HERE/"continuum_trials.json").read_text())
    rows = []
    for z in range(1,119):
        u = upper(z,z)
        if z==1:
            _,hi,den = trials["2"]["H_minus_Ha"]
            u = min(u,Q(hi,den))
        if z==2:
            u = min(u,Q(-2903723928250691,10**15))
        if z==3:
            u = min(u,Q(-374851,50000))
        u1, mono = sector(z,z+1,u)
        u2, di = sector(z,z+2,u1)
        gap = Q(di["interval_Ha"][0])-Q(mono["interval_Ha"][1])
        if z<=3:
            gap = Q(0)
        rows.append(dict(Z=z,monoanion=mono,dianion=di,gap_interval_Ha=[str(gap),"0"],
                         compact_di_minus_L_mono_Ha=str(Q(di["compact_trial_Ha"])-Q(mono["interval_Ha"][0]))))
        if z%10==0:
            print(z,di['interval_Ha'],flush=True)
    return dict(arb_bits=ctx.prec,rounding_denominator=DEN,rows=rows,
                upper=dict(orbital="hydrogenic n,l,m with common optimized dilation (2*Z*T-W)/(2*T)",
                           populations="pyscf.data.elements.CONFIGURATION by N, beyond 118 add 8s",
                           spin="fill alpha first per subshell, uniform fixed-count subsets per spin",
                           W="exact rational Slater-Condon angular average, exchange weight (l l' k;0 0 0)^2",
                           extension="E(N)<=E(N-1), minimum over neutral through target with sharper H-, He, Li- trials"),
                lower=dict(gram="W >= q*sum_i 1/(r_i+R)-q^2/(4R)-sum_i 1/(4*r_i)",
                           comparison="q/(r+R)>=q*(2*h-h^2)/r-q*R*h^2/r^2",
                           radial="Friedrichs Coulomb with effective L+1/2=sqrt((ell+1/2)^2-2*q*R*h^2)",
                           level="-(Z+1/4-q*h*(2-h))^2/(2*(n-ell+L)^2), multiplicity 4*ell+2",
                           h_order="n from 1 to 12, ell from 0 to n-1, denominator 10^8, h=0 for n>=13",
                           selection="individual min-max lower bounds sorted with multiplicity, subtract q^2/(4R), take max with Pauli and applicable He bound"),
                gap="E_di-E_mono in [L_di-U_mono,0], exact equality by existing results at Z=1,2,3")


if __name__=="__main__":
    save("shell_bounds.json",run())
