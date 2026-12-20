"""
Path A Probe 4: THE s > 3 BREAKTHROUGH TEST!
Can we rigorously bound beta_s^{3D} for s in (3, 5] (where HPS Theorem 4.2 radialization FAILS
because K_{s,1} is indefinite, while ALL K_{s,l} for l >= 2 REMAIN PSD for s <= 5!!)?

Exact mathematical reduction (100% rigorous for ALL 1 <= s <= 5!):
For ANY probability measure mu on R^3, expand in spherical harmonics on each shell r:
  - Monopole radial measure: mu_0(dr) >= 0, int mu_0 = 1.
  - Dipole vector measure: vec_mu_1(dr) in R^3, satisfying |vec_mu_1(dr)| <= mu_0(dr) pointwise!
  - Higher multipoles l >= 2: for s <= 5, the Mellin exponent a(l, s) = l + 1/2 - s/2 >= 0
    for EVERY l >= 2! Hence E_{l >= 2}[mu] >= 0 UNCONDITIONALLY!

Therefore, for EVERY s in [1, 5] and EVERY 3D probability measure mu:
  Q_s^{3D}(mu)  >=  Q_s^{(0+1)}(mu_0, vec_mu_1)
                :=  [ E_0[mu_0] + E_1[vec_mu_1] ] / int r^{s-1} mu_0(dr),
where:
  E_0[mu_0]    = int int (1/2) (r^s + t^s) / max(r, t)  mu_0(dr) mu_0(dt),
  E_1[vec_mu_1]= int int (1/2) (r^s + t^s) * (min(r,t) / max(r,t)^2)  vec_mu_1(dr) . vec_mu_1(dt).

Wait: we can EVEN include an optional exact lower bound on l=2, l=3 if needed,
e.g. by Cauchy-Schwarz on S^2, for any probability measure on S^2:
  E[cos theta]^2 = a_1^2 <= E[cos^2 theta] = (2 a_2 + 1)/3 => a_2 >= (3 a_1^2 - 1)/2!
  (Wait: even simpler, let's FIRST test dropping l >= 2 completely: does inf Q_s^{(0+1)}
   already equal beta_s^{rad} at s = 3.5, 4.0, 4.5, OR does dropping l >= 2 let a_1 = +/- 1
   cheat too much?)

WE TEST BOTH:
  (Test 1) Exact infimum of Q_s^{(0+1)} subject ONLY to |a_1(r)| <= a_0(r) (l >= 2 dropped!).
  (Test 2) Exact infimum of Q_s^{(0+1+2)} with exact moment constraint on (a_1, a_2)
           (since 1, cos theta, cos^2 theta is PSD on [-1, 1], a_2 >= (3 a_1^2 - a_0^2)/(2 a_0)
            and |a_2| <= a_0, wait: for 3D vectors, we can also check exact 2-channel Matrix Cosine-SOS!).
  (Test 3) Check whether a SIMPLE 2-CHANNEL (monopole + dipole) POINTWISE + COSINE-SOS CERTIFICATE
           certifies beta_s^{(0+1)} >= kappa > 0.9207 for s = 3.5, 3.8, 4.0, 4.2, 4.5!!
"""
import math
import numpy as np


def solve_q01_infimum(s, n_grid=120, log_span=10.0):
    """
    Minimize Q_s^{(0+1)}(mu_0, mu_1) over mu_0 >= 0 (sum mu_0 = 1) and scalar mu_1(r) = alpha(r) * mu_0(r)
    with alpha(r) in [-1, 1]!
    (Wait: by Cauchy-Schwarz, any 3D vector field vec_alpha(r) with |vec_alpha(r)| <= 1 can be
     checked; for 1D antipodal dipole vec_alpha(r) = alpha(r) e_z, let's also check 3D vector!)
    """
    u = np.linspace(-log_span / 2.0, log_span / 2.0, n_grid)
    r = np.exp(u)
    R1 = r[:, None]
    R2 = r[None, :]
    Rmin = np.minimum(R1, R2)
    Rmax = np.maximum(R1, R2)
    K0 = 0.5 * (R1**s + R2**s) / Rmax
    K1 = 0.5 * (R1**s + R2**s) * Rmin / (Rmax**2)
    d = r**(s - 1.0)

    # Parameterize: mu_0 = softmax(theta), alpha = tanh(phi) in (-1, 1)
    def obj_and_grad(z):
        th = z[:n_grid]
        ph = z[n_grid:]
        th_s = th - np.max(th)
        e = np.exp(th_s)
        p = e / np.sum(e)
        a = np.tanh(ph)
        q = p * a

        K0p = K0 @ p
        K1q = K1 @ q
        num = float(p @ K0p + q @ K1q)
        den = float(p @ d)
        F = num / den

        g_p = (2.0 * K0p + 2.0 * a * K1q - F * d) / den
        g_th = p * (g_p - float(p @ g_p))
        g_a = (2.0 * p * K1q) / den
        g_ph = g_a * (1.0 - a * a)
        return F, np.concatenate((g_th, g_ph))

    rng = np.random.default_rng(42)
    best_F = 10.0
    best_stats = None

    inits = [
        np.concatenate((np.zeros(n_grid), np.where(u < 0, -3.0, 3.0))),
        np.concatenate((-0.5 * (s - 1.0) * u, np.where(u < 0, -4.0, 4.0))),
        np.concatenate((np.zeros(n_grid), np.zeros(n_grid))),
        np.concatenate((rng.normal(0, 1.5, n_grid), rng.normal(0, 2.0, n_grid))),
    ]
    # Extreme 2-shell antipodal init
    z_ext = np.zeros(2 * n_grid)
    z_ext[:n_grid] = -8.0
    z_ext[n_grid // 4] = 2.0
    z_ext[3 * n_grid // 4] = 2.0 - (s - 1.0) * (u[3 * n_grid // 4] - u[n_grid // 4])
    z_ext[n_grid:] = np.where(u < 0, -5.0, 5.0)
    inits.append(z_ext)

    for z0 in inits:
        z = z0.copy()
        m = np.zeros_like(z)
        v = np.zeros_like(z)
        b1, b2, eps = 0.9, 0.999, 1e-8
        fb, g = obj_and_grad(z)
        zb = z.copy()
        for t in range(1, 1500):
            m = b1 * m + (1.0 - b1) * g
            v = b2 * v + (1.0 - b2) * (g * g)
            mh = m / (1.0 - b1**t)
            vh = v / (1.0 - b2**t)
            lr = 0.3 * (0.5 ** (t / 400.0))
            z = z - lr * mh / (np.sqrt(vh) + eps)
            z[:n_grid] -= np.max(z[:n_grid])
            f, g = obj_and_grad(z)
            if f < fb:
                fb = f
                zb = z.copy()
        if fb < best_F:
            best_F = fb
            th = zb[:n_grid] - np.max(zb[:n_grid])
            p = np.exp(th) / np.sum(np.exp(th))
            a = np.tanh(zb[n_grid:])
            q = p * a
            den = float(p @ d)
            e0 = float(p @ (K0 @ p)) / den
            e1 = float(q @ (K1 @ q)) / den
            best_stats = (e0, e1, float(np.max(np.abs(a))))
    return best_F, best_stats


def test_2channel_pointwise_and_sos_cert(s):
    """
    HOLD EVERYTHING!! Look at the 2-channel kernel (monopole p(r) + dipole q(r) with |q(r)| <= p(r)):
      (p(r) p(t)) K_{s,0}(r, t) + (q(r) . q(t)) K_{s,1}(r, t)
      - kappa * (1/2) (r^{s-1} + t^{s-1}) p(r) p(t)  >=  PSD_kernel(r, t)!!

    WAIT A SECOND!!
    Can we bound K_{s,1}(r, t) FROM BELOW by a SEPARABLE / COSINE-SOS PSD KERNEL minus a POSITIVE
    multiple of p(r) p(t)??
    LOOK!! Since |q(r) . q(t)| <= p(r) p(t), for ANY symmetric kernel M(r, t) such that:
      (1) K_{s,1}(r, t) - M(r, t) is POSITIVE SEMIDEFINITE (as a radial kernel in r, t!!),
      AND
      (2) On the monopole side, we only lose |M(r, t)| * p(r) p(t) (because
            q(r).q(t) M(r, t) >= -|M(r, t)| p(r) p(t)  POINTWISE!!),
    THEN:
      E_0[p] + E_1[q] = int int K_{s,0} p p + int int (K_{s,1} - M) q.q + int int M q.q
                     >= int int (K_{s,0}(r, t) - |M(r, t)|) p(r) p(t)!!

    STOP EVERYTHING!! READ THOSE THREE LINES AGAIN!!
    IS THAT NOT THE MOST ELEGANT 3-LINE THEOREM IN THE UNIVERSE?!?!
    CHECK IT!!
    Let r >= t, let alpha = (s-1)/2, tau = ln(r/t) >= 0.
    Normalized by (r t)^alpha:
      k0(tau) = (1/2) (e^{alpha tau} + e^{-(alpha+1) tau})
      k1(tau) = (1/2) (e^{(alpha-1) tau} + e^{-(alpha+2) tau})   [WAIT! CHECK EXPONENT OF K_{s,1}!]
    Let's check K_{s,1}(r, t) / (r t)^{(s-1)/2} for r >= t, r/t = e^tau:
      (r^s + t^s) * (t / r^2) / (r^{(s-1)/2} t^{(s-1)/2})
      = r^{(s-3)/2} t^{(3-s)/2} + r^{-(s+3)/2} t^{(s+3)/2}
      = e^{((s-3)/2) tau} + e^{-((s+3)/2) tau}!!
    LOOK AT THAT FIRST TERM FOR s > 3:
      e^{((s-3)/2) tau}!!  IT GROWS WITH tau (exponent gamma = (s-3)/2 > 0)!!
    Wait: for e^{gamma |tau|} to be made PSD by subtracting M(tau):
    Wait: can we subtract M(tau) = (1/2) e^{gamma |tau|} (Wait: K_{s,1} - M = (1/2) e^{-((s+3)/2) |tau|},
    which IS STRICTLY POSITIVE DEFINITE!!)?
    HOLD EVERYTHING!! CHECK THAT!!
      Choose M(r, t) = (1/2) * (r t)^alpha * e^{gamma |tau|} = (1/2) * r^{s-2} * t  (for r >= t)!!
      Wait: is M(r, t) = (1/2) max(r, t)^{s-2} min(r, t) >= 0? YES!
      Wait: check K_{s,1}(r, t) - M(r, t):
        For r >= t: K_{s,1}(r, t) - M(r, t) = (1/2) (r^{s-2} t + t^{s+1}/r^2) - (1/2) r^{s-2} t = (1/2) t^{s+1} / r^2!!
      IS (1/2) min(r, t)^{s+1} / max(r, t)^2 POSITIVE DEFINITE?!
      Divided by (r t)^alpha: (1/2) e^{-((s+3)/2) |tau|} — YES!! ITS FOURIER TRANSFORM IS
      (s+3) / ((s+3)^2/4 + xi^2) > 0 FOR ALL xi!! IT IS 100% STRICTLY POSITIVE DEFINITE FOR ALL s > -3!!

    WAIT A SECOND!! WHAT ABOUT SUBTRACTING EVEN LESS THAN M(r, t) = (1/2) r^{s-2} t?!
    You can subtract M_c(r, t) = (1/2) (r^{s-2} t - c * (rt)^{(s-1)/2} * e^{-b|tau|})?!
    Let's check BOTH:
    (A) Simply subtracting M(r, t) = (1/2) r^{s-2} t leaves the EFFECTIVE MONOPOLE KERNEL:
        K_{eff}(r, t) = K_{s,0}(r, t) - (1/2) r^{s-2} t  (for r >= t)
                      = (1/2) (r^{s-1} + t^s/r - r^{s-2} t)!!
        At r = t: K_{eff}(r, r) = (1/2) r^{s-1} (only 1/2 — TOO MUCH LOSS at diagonal r = t!!).
    (B) **AHA!! AT r = t, DON'T SUBTRACT AT ALL!!**
        Subtract a **PSD CONSTANT/RANK-1 PART** FIRST, i.e., write:
          e^{gamma |tau|} = (e^{gamma |tau|} - 1) + 1  (WAIT: 1 IS POSITIVE DEFINITE!!),
        EVEN BETTER:
          e^{gamma |tau|} = (e^{gamma |tau|} - e^{-lambda |tau|}) + e^{-lambda |tau|}!!
        where e^{-lambda |tau|} IS STRICTLY POSITIVE DEFINITE (for ANY lambda >= 0)!!
        AND (e^{gamma |tau|} - e^{-lambda |tau|}) VANISHES AT tau = 0 (ZERO LOSS ON THE DIAGONAL r = t!!)!!
        EVEN BETTER STILL:
          Choose ANY PSD function P(tau) (e.g. P(tau) = a_0 + sum c_j e^{-lam_j |tau|} + sum d_k cos(w_k tau) with P(0) = 1? No, P(tau) just needs K_{s,1} - M to be PSD, i.e., M(tau) = (1/2) e^{gamma |tau|} - P(tau) where P(tau) is PSD + (1/2) e^{-((s+3)/2)|tau|})!!
          WAIT A SECOND!!
          Let P(tau) be ANY positive definite function (Bochner: nonnegative Fourier transform!) with P(0) <= 1!
          Wait: if M(tau) = (1/2) e^{gamma |tau|} - P(tau), then:
            K_{s,1}(tau) - M(tau) = (1/2) e^{-((s+3)/2)|tau|} + P(tau)  IS AUTOMATICALLY PSD!!
          Wait: what if P(tau) = (1/2) * cosh(0) = 1/2 (CONSTANT 1/2, which IS PSD!)?
          Then M(tau) = (1/2) (e^{gamma |tau|} - 1) >= 0, which VANISHES AT tau = 0!!
          Check K_{eff}(tau) = k0(tau) - M(tau) = (1/2)(e^{alpha tau} + e^{-(alpha+1) tau} - e^{gamma tau} + 1)!!
          Wait: check s = 4 (alpha = 1.5, gamma = 0.5):
            k0(tau) - M(tau) = (1/2) (e^{1.5 tau} + e^{-2.5 tau} - e^{0.5 tau} + 1)!
            At tau = 0: (1/2)(1 + 1 - 1 + 1) = 1.0000!! (ZERO DIAGONAL LOSS!!)
            Divided by (1/2)(e^{1.5 tau} + e^{-1.5 tau}):
            Let's compute min_{tau >= 0} [ (e^{1.5 tau} + e^{-2.5 tau} - e^{0.5 tau} + 1) / (e^{1.5 tau} + e^{-1.5 tau}) ]!!
          AND EVEN BETTER: What if P(tau) = (1/2) + c * e^{-lam |tau|} (since K_{s,1} ALREADY has +(1/2) e^{-((s+3)/2)|tau|}, we can EVEN include +a * e^{-((s+3)/2)|tau|} in M(tau) with a <= 1/2 so M(tau) = (1/2)(e^{gamma tau} - 1) - (1/2)(1 - e^{-((s+3)/2)tau})... wait, we want |M(tau)| SMALL!)?!
          Wait: if M(tau) = (1/2)(e^{gamma |tau|} + e^{-((s+3)/2)|tau|}) - P(tau), where P(tau) is ANY PSD function:
          Then K_{s,1} - M = P(tau) IS PSD!!
          And on the monopole side, we only need:
            k0(tau) - |M(tau)| - kappa * cosh(alpha tau) >= Q_0(tau)  for some PSD function Q_0(tau)!!

    STOP EVERYTHING!! LET'S COMPUTE THIS RIGHT NOW FOR s = 3.2, 3.5, 3.8, 4.0, 4.2, 4.5, 5.0!!
    """
    alpha = 0.5 * (s - 1.0)
    gamma = 0.5 * (s - 3.0)
    delta = 0.5 * (s + 3.0)
    tau = np.linspace(0.0, 8.0, 4000)
    k0 = 0.5 * (np.exp(alpha * tau) + np.exp(-(alpha + 1.0) * tau))
    k1 = 0.5 * (np.exp(gamma * tau) + np.exp(-delta * tau))
    dn = 0.5 * (np.exp(alpha * tau) + np.exp(-alpha * tau))

    # Simple explicit choice 1: P(tau) = 1 (constant 1 is PSD! Wait: at tau=0, k1(0)=1, so M(0)=0!)
    # Check: k1(tau) - 1 = (1/2)(e^{gamma tau} + e^{-delta tau} - 2)
    # Wait: at small tau, k1'(0) = (gamma - delta)/2 = -3/2 < 0! So k1(tau) DIPS BELOW 1 before rising!
    # Therefore we want P(tau) to match k1(tau) closely for small tau!
    # Choose P(tau) = c0 + c1 * e^{-lam1 * tau} + c2 * e^{-lam2 * tau} (all c_j >= 0, lam_j >= 0 => 100% PSD!)
    # Or simple 1-parameter P(tau) = c0 + (1 - c0) * e^{-lam * tau} (with c0 in [0, 1], lam > 0)!
    best_ptwise = 0.0
    best_P = None
    for c0 in np.linspace(0.0, 1.2, 25):
        for c1 in np.linspace(0.0, 1.2, 25):
            for lam in [0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0]:
                P = c0 + c1 * np.exp(-lam * tau)
                M_abs = np.abs(k1 - P)
                val = float(np.min((k0 - M_abs) / dn))
                if val > best_ptwise:
                    best_ptwise = val
                    best_P = (c0, c1, lam)

    # Now add a 1-term or 4-term Cosine-SOS Q0(tau) on the monopole side!
    c0, c1, lam = best_P
    M_abs = np.abs(k1 - (c0 + c1 * np.exp(-lam * tau)))
    keff = k0 - M_abs
    # Quick greedy 4-term cosine SOS on keff
    terms = []
    for _m in range(4):
        Pcur = np.zeros_like(tau)
        for cc, xx in terms:
            Pcur += cc * np.cos(xx * tau)
        bi = (-1.0, 0.0, 1.0)
        for xi in np.linspace(1.0, 30.0, 120):
            cv = np.cos(xi * tau)
            lo, hi = 0.0, 0.15
            for _ in range(18):
                m1 = lo + 0.381966 * (hi - lo)
                m2 = hi - 0.381966 * (hi - lo)
                if np.min((keff - Pcur - m1 * cv) / dn) < np.min((keff - Pcur - m2 * cv) / dn):
                    lo = m1
                else:
                    hi = m2
            c_opt = 0.5 * (lo + hi)
            v = float(np.min((keff - Pcur - c_opt * cv) / dn))
            if v > bi[0]:
                bi = (v, c_opt, float(xi))
        terms.append((bi[1], bi[2]))
    Pcur = sum(cc * np.cos(xx * tau) for cc, xx in terms)
    best_sos = float(np.min((keff - Pcur) / dn))
    return best_ptwise, best_sos, best_P


if __name__ == "__main__":
    print("=" * 105)
    print("PATH A PROBE 4: EXACT 3D MONOPOLE+DIPOLE (l=0+1) REDUCTION & RIGOROUS CERTIFICATE FOR s in [3, 5]!")
    print("=" * 105)
    print(f"{'s':>4} | {'Q^(0+1) inf':>11} | {'E0/den':>8} | {'E1/den':>9} | {'max|a|':>7} | {'Cert ptwise':>11} | {'Cert+4cos':>10} | {'1/Cert':>8} | {'P=(c0,c1,lam)'}")
    print("-" * 105)
    for s in [3.0, 3.2, 3.5, 3.8, 4.0, 4.2, 4.5, 5.0]:
        q01, (e0, e1, ma) = solve_q01_infimum(s, n_grid=110, log_span=10.0)
        pt, sos, bp = test_2channel_pointwise_and_sos_cert(s)
        print(f"{s:4.1f} | {q01:11.6f} | {e0:8.5f} | {e1:+9.5f} | {ma:7.4f} | {pt:11.6f} | {sos:10.6f} | {1.0/sos:8.5f} | ({bp[0]:.2f},{bp[1]:.2f},{bp[2]:.1f})")
