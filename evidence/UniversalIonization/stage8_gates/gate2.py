"""Pair multipliers. Exact identities and separate finite-configuration statistics."""
from fractions import Fraction as F
from math import sqrt

from orbitals import np, write
from scipy.spatial.transform import Rotation

SEED = 89341
OCT = np.vstack((np.eye(3), -np.eye(3)))
MODELS = ("radial_pairs", "soft_nearest", "soft_field", "threshold_field")


def samples(n, rng, kind):
    if kind == "octahedra":
        k, rem = divmod(n, 6)
        parts = [OCT]*k + [OCT[[0,3]]]*(rem//2) + [OCT[:1]]*(rem%2)
        return np.vstack([Rotation.random(random_state=rng).apply(p) for p in parts])
    x = rng.normal(size=(n,3))
    if kind == "gaussian":
        return x
    x /= np.linalg.norm(x, axis=1)[:,None]
    if kind == "log_radii":
        return x*np.exp(rng.uniform(-3,3,(n,1)))
    if kind == "two_shells":
        return x*rng.choice([1., 1.7],(n,1))
    if kind == "fibonacci":
        k = np.arange(n)+.5
        z, a = 2*k/n-1, 2*np.pi*k/((sqrt(5)+1)/2)
        return np.column_stack((np.sqrt(1-z*z)*np.cos(a),np.sqrt(1-z*z)*np.sin(a),z))
    return x


def multipliers(x):
    n = len(x)
    idx = np.arange(n)
    r = np.linalg.norm(x, axis=1)
    e = x/r[:, None]
    delta = x[:, None, :]-x[None, :, :]
    sq = (delta*delta).sum(axis=2)
    sq[idx,idx] = np.inf
    true = r*(1/np.sqrt(sq)).sum(axis=1)
    # g_i = r_i^a f_i. J[i,j] = grad_{x_j} f_i.
    def measure(f, J, a):
        g = r**a*f
        jac = r[:,None,None]**a*J
        jac[idx,idx] += (a*g/r)[:,None]*e
        own = float(.5*np.sum(jac[idx,idx]**2))
        cost = float(.5*np.sum(jac*jac))
        w = g*g/r
        margin = float(w@(true-(n-2)))
        return dict(potential=margin, kinetic_own=own, kinetic_all=cost,
                    kinetic_cross=cost-own, net=margin-cost, norm=float(sum(w)),
                    beta_N=float(w@true/(n*w.sum())),
                    row_max=float(max(true)/n), row_min=float(min(true)/n))
    # h_ij = r_i^2/(r_i^2+r_j^2)
    den = r[:,None]**2+r[None,:]**2
    h = r[:,None]**2/den
    j = -(2*h*(1-h)/r[None,:])[:,:,None]*e
    j[idx,idx] += (np.sum(2*h*(1-h),axis=1)/r)[:,None]*e
    yield measure(.5+(h.sum(axis=1)-.5)/(n-1), j/(n-1), 1.)
    # f_i = 1 + exp(-min_j d_ij^2/r_i^2), smooth soft minimum.
    y = sq/r[:,None]**2
    prob = np.exp(-12*(y-y.min(axis=1)[:,None]))
    norm = prob.sum(axis=1)
    prob /= norm[:,None]
    y[idx,idx] = 0.
    soft = y.copy()
    soft[idx,idx] = np.inf
    f = np.exp(-soft.min(axis=1))*norm**(1/12)
    j = 2*prob[:,:,None]*delta/r[:,None,None]**2
    j[idx,idx] = -j.sum(axis=1)+(2*np.sum(prob*y,axis=1)/r)[:,None]*e
    yield measure(1+f, f[:,None,None]*j, 1.)
    # s_ij = r_i/sqrt(d_ij^2+epsilon^2 r_i^2)
    eps = n**(-1/12)/64
    inv = 1/np.sqrt(sq+(eps*r[:,None])**2)
    score = r*inv.sum(axis=1)/n
    j = (r[:,None]*inv**3)[:,:,None]*delta/n
    j[idx,idx] = -j.sum(axis=1) + (
        np.sum(inv*(1-(eps*r[:,None]*inv)**2),axis=1)/n)[:,None]*e
    f = np.exp(4*(np.minimum(score, 2)-1))
    yield measure(f, (4*f*(score<2))[:,None,None]*j, .5)
    f = 1/n+np.clip(100*(score-.96),0,1)
    slope = 100*((score>.96) & (score<.97))
    yield measure(f, slope[:,None,None]*j, .5)


def experiment(n, kind, reps, rng):
    values = {k: [] for k in MODELS}
    for _ in range(reps):
        for label, rec in zip(MODELS, multipliers(samples(n, rng, kind))):
            values[label].append(rec)
    stats = {}
    for name, records in values.items():
        data = {key: np.array([r[key] for r in records]) for key in records[0]}
        stats[name] = {key: [float(np.min(v)), float(np.median(v)), float(np.mean(v))]
                       for key,v in data.items() if key in (
                           "beta_N","kinetic_own","kinetic_all","potential","net","row_max")}
        stats[name].update(nonpositive_net=int(sum(data["net"]<=0)),
                           nonpositive_potential=int(sum(data["potential"]<=0)))
    k,r = divmod(n,6)
    return dict(N=n,Z=n-2,ensemble=kind,samples=reps,stats=stats,
                mean_unweighted_slope_exact=(f"{12*k}*sqrt(2){r-r//2-21*k:+d}"
                                             if kind == 'octahedra' else None))


def large_selector(x, ensemble):
    # Only the local field selector. Sum the spectator norms before batching
    # out the second particle so no N x N x 3 Jacobian is stored.
    n = len(x)
    eps = n**(-1/12)/64
    r = np.linalg.norm(x,axis=1)
    fields, raw, own, cross, weights = [], [], [], [], []
    for start in range(0,n,64):
        ix = np.arange(start,min(start+64,n))
        z = x[ix]
        t = r[ix]
        d = z[:,None,:]-x[None,:,:]
        sq = np.sum(d*d,axis=2)
        sq[np.arange(len(ix)),ix] = np.inf
        inv = 1/np.sqrt(sq+(eps*t[:,None])**2)
        s = t*inv.sum(axis=1)/n
        f = 1/n+np.clip(100*(s-.96),0,1)
        slope = 100*((s>.96)&(s<.97))
        other = (t[:,None]*inv**3)[:,:,None]*d/n
        diag = np.sum(inv*(1-(eps*t[:,None]*inv)**2),axis=1)/n
        jac = -other.sum(axis=1)+(diag/t)[:,None]*z
        grad = (f/(2*t**1.5))[:,None]*z+(np.sqrt(t)*slope)[:,None]*jac
        fields.extend(s)
        raw.extend(t*np.sum(1/np.sqrt(sq),axis=1))
        own.append(float(np.sum(grad**2)/2))
        cross.append(float(np.sum(t*slope**2*np.sum(other**2,axis=(1,2)))/2))
        weights.extend(f**2)
    w = sum(weights)
    value = float(np.dot(weights,raw))
    potential = value-(n-2)*w
    return dict(N=n,Z=n-2,ensemble=ensemble, plateau_count=int(sum(np.array(fields)>=.97)),
                score_min=float(min(fields)),score_max=float(max(fields)),
                beta_N=float(value/(w*n)),potential=float(potential),kinetic_own=sum(own),
                kinetic_all=sum(own)+sum(cross),net=float(potential-sum(own)-sum(cross)))


def asymptotic():
    # Finite Coulomb energy of eta follows from V_eta <= b/t on its support.
    target, plateau, fraction = F(24,25), F(97,100), F(1,100)
    b = F(99,100)
    return dict(
        scope="Asymptotic analytic reduction, no explicit onset N0. Independent of sampled values.",
        source="https://ems.press/content/serial-article-files/12081#page=2",
        antecedent="Lieb-Sigal-Simon-Thirring maximum-field geometry, Nam survey (1). Softened variant below.",
        epsilon="N^(-1/12)/64", field="s_i=(1/N) sum_{j!=i} r_i/sqrt(d_ij^2+epsilon^2*r_i^2)",
        max_lemma="For any epsilon_N -> 0, liminf_N inf_X max_i s_i >= 1 (collision-free nonzero points).",
        reduction=[
            "Assume max_i s_i <= b < 1 along a subsequence. Normalize max r_i=1. Extract weak limit mu on closed unit ball.",
            "For each nonzero support point x choose samples x_i -> x. For fixed eta>0 the kernel with epsilon=eta is bounded continuous there; restoring self costs 1/(N eta). Pass N->infty then eta down to 0. Thus |x| V_mu(x) <= b. Same argument at any limit of outermost points rules out mu=delta_0.",
            "Let c=mu({0}) <= b and nu=mu restricted to |y|>=t>0. V_nu <= (b-c)/|x| on supp nu, so nu has finite energy. Compare with sigma of mass b-c on sphere t/2.",
            "For u=V_nu-V_sigma the positive-part energy integral int |grad u_+|^2=4pi int u_+ d(nu-sigma)<=0 (finite-energy potential representatives). Hence V_nu<=V_sigma a.e. At infinity nu(total)<=b-c. Send t to 0 to get 1<=b, contradiction.",
            "Apply lemma with b=99/100 to any ceil(.99N) points, using the original epsilon_N. Some original score exceeds .99^2>.97 in each subset. Hence at least N/100 indices are on the plateau eventually."
        ],
        plateau_margin=str((1-fraction)*b-plateau),
        norm="W=sum g_i^2/r_i>=N/100 eventually; below cutoff 24/25 total W<=1/N",
        beta_N_eventual_lower="(24/25)(1-100/N^2)", limiting_beta_floor=str(target),
        IMS_bounds=[
            "|grad_i s_i|<=2/(epsilon^2 r_i), |grad_j s_i|<=1/(N epsilon^2 r_i) for j!=i.",
            "f=1/N+clip(100(s_i-.96),0,1), f<=2. (1/2)sum_j |grad_j g_i|^2 <= (1+50000 epsilon^-4)/r_i a.e.",
            "For a strictly bound fermionic eigenstate use Stage 7 sum <1/r_i> <= 4 Z^(4/3), N>=Z. Thus mean cost <=4(1+50000*64^4*N^(1/3))*N^(4/3).",
            "0 >= (N beta_floor(N)-Z) <W> - mean_cost. If coefficient is positive use W>=N/100; the resulting upper bound also holds when nonpositive."
        ],
        mean_cost_exponent=str(F(4,3)+4*F(1,12)),
        Z_over_N_eventual_lower="(24/25)(1-100/N^2)-400*(1+50000*64^4*N^(1/3))*N^(-2/3)",
        limsup_Nc_over_Z_at_most=str(1/target),
        parametric="Any fixed cutoff a<1 works with a higher plateau p<1 and fraction q>0 satisfying (1-q)b>p, b<1. Recovers asymptotic neutrality only.",
        finite_N_universal_constant=None, finite_Nc4_inference=None)


def main():
    rng = np.random.default_rng(SEED)
    runs = [experiment(n,'octahedra', 192 if n<=36 else 32, rng)
            for n in [*range(6,18), 24,36,60,120]]
    runs.extend(experiment(n, kind, 1 if kind=='fibonacci' else 96, rng)
                for n in [6,12,36,120] for kind in
                ['gaussian','log_radii','two_shells','sphere','fibonacci'])
    example = dict(zip(MODELS, multipliers(OCT)))
    out = dict(
        seed=SEED, Z="N-2", ensemble_statistics="[minimum,median,mean], independent configurations per ensemble, same samples across weights",
        definitions=dict(r="|x_i|", d="|x_i-x_j|", V_i="sum_{j!=i} 1/d_ij - Z/r_i",
                         P="sum g_i^2 V_i", kinetic_own="sum_i |grad_i g_i|^2/2",
                         kinetic_all="sum_{ij} |grad_j g_i|^2/2, exact analytic gradients a.e.",
                         net="P-kinetic_all", beta_N="(P/W+Z)/N, W=sum g_i^2/r_i",
                         identity="Re <g_i^2 psi,(H-E)psi>=<g_i psi,(H-E)g_i psi>-sum_j ||psi grad_j g_i||^2/2. Symmetric spectator variables preserve their Pauli space. Drop spectator H-E and nonnegative own kinetic for a binding test.",
                         radial_pairs="r_i*(1/2+mean_{j!=i} r_i^2/(r_i^2+r_j^2))",
                         soft_nearest="r_i*(1+(sum_{j!=i} exp(-12 d_ij^2/r_i^2))^(1/12))",
                         soft_field="sqrt(r_i)*exp(4*(min(s_i,2)-1))",
                         threshold_field="sqrt(r_i)*(1/N+clip(100*(s_i-0.96),0,1))"),
        exact_octahedron=dict(N=6, Z=4, V_i="(2 sqrt(2)-7/2)/R", negative_integer_check="32<49",
                             potential="(2 sqrt(2)-7/2) sum g_i^2 / R <= 0 for every real g",
                             unweighted_slope="12 sqrt(2)-21",
                             slope_float=12*sqrt(2)-21,
                             beta_if_nonzero="(1/2+2 sqrt(2))/6",
                             scaled_operator="Take fixed smooth antisymmetric packets in disjoint balls about octahedral vertices and dilate by R. On a small open neighborhood all V_i<0. For homogeneous g of degree a nonzero there, own kinetic and localization scale R^(2a-2), potential is strictly negative of order R^(2a-1). No positive operator floor after spectator elimination.",
                             scope="Applies to the reduced multiplier. Does not rule out retaining positive spectator spectral terms or a different operator.",
                             unit_radius=example),
        stage8C=dict(formula="E[2W-ZN]=(12 sqrt(2)-21) k+r-floor(r/2), N=6k+r, W=sum_{i<j}1/d_ij",
                      sign="k>=1, r<6 gives <=12 sqrt(2)-18<0. Radial-pair multiplier equals 1 on unit sphere. Varying angular weights require separate evaluation."),
        numerical=runs,
        large_threshold_field=[large_selector(samples(n,rng,kind),kind)
                               for n in (256,512,1024,2048,4096) for kind in ('fibonacci','octahedra')],
        asymptotic_selector=asymptotic(), strict_positive_reduced_Be_bound=False)
    write("gate2_twobody_weight_test.json", out)
    print("ensembles",len(runs),"N=6 net", {k:v["net"] for k,v in example.items()})


if __name__ == '__main__':
    main()
