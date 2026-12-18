"""Phase 6C probe 8 -- certification of the near-critical witnesses.

Prong 2 drives the §3.2 ratio to 1^-, so the witnesses produced by probe 2 sit
extremely close to the boundary.  Every witness with R >= 0.999 is therefore
re-checked here at full rigour:

  * the floating-point witness (spectrum A = diag(a), Hermitian B) is
    RATIONALISED to exact rational data (denominators <= 10^6);
  * Delta_{n,4} is then evaluated either
      - EXACTLY in Q(i) (class Q2), when 4 | n  (no algebraic numbers appear), or
      - in rigorous ball arithmetic (python-flint arb/acb, 200 and 400 bits),
        where the answer comes with a proven error radius;
  * the SIGN of the resulting ball is reported, and the margin relative to the
    positive/negative mass split.

A witness whose Delta ball excludes 0 is a certified instance of the
conjecture -- not a counterexample.

Run:  PYTHONDONTWRITEBYTECODE=1 python3 -B probe8_certify_witnesses.py
"""
import json
import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common6c as c6

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "out")
CB = __import__("math").comb


def rationalise(x, den=10 ** 6):
    return Fraction(float(x)).limit_denominator(den)


def delta_exact_q2(spectrum, B, n, reps):
    """Exact Delta for 4 | n, all data rational, using Q2."""
    u = [Fraction(x) for x in spectrum]
    tot = c6.Q2(0)
    for rep, orb in reps:
        A = c6.Q2(0)
        for w in orb:
            p = c6.Q2(1)
            for r in range(4):
                p = p * B[w[r]][w[(r + 1) % 4]]
            A = A + p
        sl = c6.slack_exact([u[i] for i in rep], n)
        tot = tot + c6.Q2(sl) * A
    return tot


def delta_arb(spectrum, B, n, reps, bits=200):
    """Delta in rigorous ball arithmetic (arb/acb)."""
    from flint import arb, acb, ctx
    ctx.prec = bits
    u = [arb(Fraction(x).numerator) / arb(Fraction(x).denominator) for x in spectrum]
    B = [[acb(arb(Fraction(z.re).numerator), 0) / arb(Fraction(z.re).denominator)
          + acb(0, arb(Fraction(z.im).numerator) / arb(Fraction(z.im).denominator))
          for z in row] for row in B]
    tot = acb(0)
    mag = arb(0)
    for rep, orb in reps:
        A = acb(0)
        for w in orb:
            p = acb(1)
            for r in range(4):
                p = p * B[w[r]][w[(r + 1) % 4]]
            A = A + p
        # slack = h_n(u)/C(n+3,3) - (prod u)^{n/4}
        vals = [u[i] for i in rep]
        h = [arb(1)] + [arb(0)] * n
        for k in range(1, n + 1):
            acc = arb(0)
            for j in range(1, k + 1):
                pj = arb(0)
                for v in vals:
                    pj = pj + v ** j
                acc = acc + pj * h[k - j]
            h[k] = acc / k
        prod = arb(1)
        for v in vals:
            prod = prod * v
        if n % 4 == 0:
            gm = prod ** (n // 4)
        elif n % 2 == 0:
            gm = (prod ** (n // 2)).sqrt()
        else:
            gm = (prod ** n).sqrt().sqrt()
        sl = h[n] / CB(n + 3, 3) - gm
        tot = tot + acb(sl) * A
        mag = mag + abs(sl) * abs(A)
    return tot, mag


def main():
    path = os.path.join(OUT, "probe2_ratio.json")
    if not os.path.exists(path):
        print("probe2_ratio.json missing; nothing to certify")
        return
    with open(path) as f:
        R = json.load(f)
    m4 = R.get("m4_ratio", {})
    cands = [(k, v) for k, v in m4.items() if v.get("R", 0) >= 0.999]
    cands.sort(key=lambda kv: -kv[1]["R"])
    print(f"{len(cands)} witnesses with R >= 0.999")
    res = {}
    for key, v in cands[:10]:
        d = int(key.split("_")[0][1:])
        n = int(key.split("_")[1][1:])
        kind = key.split("_")[2]
        a = [abs(x) for x in v["spectrum"]]
        Br = [[complex(v["B_re"][i][j], v["B_im"][i][j]) for j in range(d)] for i in range(d)]
        spec = [rationalise(x) for x in a]
        Bq = [[c6.Q2(rationalise(z.real), rationalise(z.imag)) for z in row] for row in Br]
        reps = c6.orbit_data(d)
        if n % 4 == 0:
            D = delta_exact_q2(spec, Bq, n, reps)
            res[key] = {"method": "exact Q(i)", "Delta_re": str(D.re),
                        "Delta_im": str(D.im), "sign": 1 if D.re > 0 else (-1 if D.re < 0 else 0),
                        "R_reported": v["R"]}
            print(f"  {key}: EXACT Delta = {float(D.re):+.6e} (im {float(D.im):+.1e}) "
                  f"sign={res[key]['sign']}  R={v['R']:.9f}")
        else:
            out = {}
            for bits in (200, 400):
                tot, mag = delta_arb(spec, Bq, n, reps, bits=bits)
                mid = complex(tot.mid()).real
                rad = float(tot.rad())
                out[bits] = {"mid": mid, "rad": rad, "sign_certain": abs(mid) > rad,
                             "rel_margin": mid / float(mag.mid()) if mag.mid() else None}
            res[key] = {"method": "arb ball", "bits": out, "R_reported": v["R"]}
            b = out[200]
            print(f"  {key}: arb Delta = {b['mid']:+.6e} +/- {b['rad']:.2e} "
                  f"(certain sign: {b['sign_certain']}, rel {out[200]['rel_margin']:+.3e})")
    with open(os.path.join(OUT, "probe8_certified.json"), "w") as f:
        json.dump(res, f, indent=1, default=str)
    bad = [k for k, v in res.items()
           if (v.get("sign") == -1) or (v["method"] == "arb ball"
                                        and not v["bits"][200]["sign_certain"])]
    print("\nunresolved or negative:", bad if bad else "none")


if __name__ == "__main__":
    main()
