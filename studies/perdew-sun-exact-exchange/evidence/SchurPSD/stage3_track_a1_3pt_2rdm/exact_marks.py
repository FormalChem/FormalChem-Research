"""Rational check of a non-additive signed-ring cut on supplied and refit
atomic prices. This exclusion of particular positive-radius measures is
independent of Fourier feasibility. It does not give a bound for the cone.
"""
import csv
from fractions import Fraction as F
import json
from math import ceil, floor
from pathlib import Path

from lift import SHORT, LONG
from schur import ARCH, PI_HI, atan_bounds


def integrate(atom, window, interval):
    """Fourth moment of side length, constrained by all specified marks."""
    low = max(x/hi for x, (lo, hi) in zip(atom, window))
    high = min(x/lo for x, (lo, hi) in zip(atom, window))
    if interval is None:
        return F(low < 1 <= high)
    a, b = (F(x) for x in interval)
    return max(F(0), min(b, high)**5-max(a, low)**5)/(5*(b-a))


def coefficient(t, u, A, B, L):
    h = 1/(8*L)
    total = F(0)
    for i, j in ((u, t*u), (t*u, u)):
        total += integrate((i, j), (A, B), None)
        total += integrate((i, j), (A, B), SHORT)
        total += 2*h*integrate((i,), (B,), LONG)
        total -= (L+2*h)*integrate((i, j), (B, B), LONG)
    return total/(4*u**6*t**3)


def evaluate(site_list, spec):
    a, b, penalty = spec
    A, B, L = tuple(map(F, a)), tuple(map(F, b)), F(penalty)
    assert L >= F(1, 2)
    # The three sides obey strict triangle inequalities on the entire box.
    assert F(LONG[1]) < 1+F(SHORT[0]) and F(LONG[0]) > max(abs(F(k)-1) for k in SHORT)
    numerator = sum(e*coefficient(t, u, A, B, L) for t, u, e in site_list)
    assert numerator > 0
    h = 1/(8*L)
    IA, IB = [(lo**-4-hi**-4)/4 for lo, hi in (A, B)]
    cap = IA+2*h*IB
    # With only 0<=p<=1, replacing the center price 1 by 2-2h
    # covers the all-marked case (two rewards, long edge can vanish).
    # Off ABC the original price already suffices. Compare this one
    # particular looser bound, not the whole geometric relaxation.
    plain_cap = (2-2*h)*IA+2*h*IB
    l5, h5 = atan_bounds(5)
    l239, h239 = atan_bounds(239)
    pi_lo = 16*l5-4*h239
    assert 3 < pi_lo < 16*h5-4*l239 < PI_HI

    def enclose(c):
        den = 10**12
        return [str(F(floor(numerator*den/(c*PI_HI)), den)),
                str(F(ceil(numerator*den/(c*pi_lo)), den))]

    score = enclose(cap)
    return dict(center=list(map(str, A)), endpoints=list(map(str, B)), penalty=str(L),
                score_interval=score, weaker_vertex_price_interval=enclose(plain_cap),
                excluded=F(score[0]) > 1)


def check(summary):
    with (ARCH/"lp_atoms.csv").open() as stream:
        atoms = [(F(row["exact_theta"]), F(row["exact_u"]), F(row["exact_formal_energy"]))
                 for row in csv.DictReader(stream) if F(row["exact_u"]) > 0]
    # A fixed window, independent of refits; use the best of a short rational bank.
    fixed = [[F(1178, 10000), F(1344, 10000)], [F(64, 1000), F(70, 1000)],
             [F(249, 1000), F(282, 1000)], [F(399, 1000), F(451, 1000)]]
    choices = [(A, B, L) for A, B in [(s, s) for s in fixed]+[(fixed[2], fixed[3])]
               for L in [F(3, 5), F(5, 4), F(3)]]
    def value(spec):
        A, B, L = spec
        cap = (A[0]**-4-A[1]**-4+(B[0]**-4-B[1]**-4)/(4*L))/4
        return sum(e*coefficient(t, u, A, B, L) for t, u, e in atoms)/cap

    data = dict(archive=evaluate(atoms, max(choices, key=value)))
    for key in ("baseline", "spectral"):
        state = summary["ablation"][key]
        sites = [tuple(map(F, triple)) for triple in state["theta_u_energy"]]
        data[key] = evaluate(sites, state["max_marked_triangle"])
    return data


if __name__ == "__main__":
    dest = Path(__file__).resolve().parent/"summary.json"
    out = json.loads(dest.read_text())
    out["rational_mark_replay"] = check(out)
    print("exact signed-ring rows", out["rational_mark_replay"], flush=True)
    dest.write_text(json.dumps(out, indent=2, allow_nan=False)+"\n")

