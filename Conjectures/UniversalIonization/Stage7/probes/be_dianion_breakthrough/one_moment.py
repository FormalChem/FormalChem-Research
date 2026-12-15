"""One ordered-radius moment, with a matched dipole term for the pinned atom."""
from fractions import Fraction as F
from math import sqrt
from pathlib import Path
import json

import numpy as np

from geometry import bernstein, bisect_rows, multiply
from low_z import gamma, numeric_spectrum, sqrt_floor, CERTIFICATES
from radial import count, enclose, occupied
from slater import neutral

ROOT = Path(__file__).resolve().parent
def cross_certificate():
    # Ratio x=a/r, u=(1+t)/2. Prove (1+x^2)/sqrt(1+x^2-2xt)
    # >= 1 + x*t/(1+x). Square and remove the common x^2.
    left = multiply(multiply({(0,0): 1, (1,0): 2, (2,0): 1},
                             {(0,0): 1, (2,0): 2, (4,0): 1}), {(0,0): 1})
    screen = {(0,0): 1, (1,1): 2}
    dist = {(0,0): 1, (1,0): 2, (1,1): -4, (2,0): 1}
    for key, value in multiply(multiply(screen, screen), dist).items():
        left[key] = left.get(key, 0) - value
    assert all(i >= 2 or value == 0 for (i,j), value in left.items())
    stack = [(bernstein({(i-2,j): value for (i,j), value in left.items() if value}), 0)]
    leaves = 0
    while stack:
        rows, depth = stack.pop()
        if all(min(row) >= 0 for row in rows):
            leaves += 1
        elif depth == 16:
            raise ArithmeticError("cross certificate")
        elif depth % 2 == 0:
            stack.extend((patch, depth+1) for patch in bisect_rows(rows))
        else:
            stack.extend((list(zip(*patch)), depth+1) for patch in bisect_rows(list(zip(*rows))))
    return leaves


class PinnedAtom:
    def __init__(self, z, n):
        self.z, self.n = z, n
        self.neutral_upper = neutral(z)
        self.coulomb = F(n*n*(n-1), 4)
        outer_gamma = gamma(n-1)
        self.epsilon = z - gamma(n)
        base = CERTIFICATES[str(n-1)]
        self.dipole = F(next((c for k, ell, c in base["coefficients"] if (k, ell) == (1, 1)), 0),
                        base["denominator"])
        if self.dipole == 0:
            # A convex mixture with the W2-2 polynomial recovers the first dipole.
            outer_gamma = F(4,5)*outer_gamma+F(1,5)*(F(791,1000)*(n-1)-F(1427,1000))
            self.dipole = F(17,200)
        self.delta = outer_gamma + 1 - z
        self.cost = z + 1/(16*self.dipole) + self.delta if self.dipole > 0 else None
        self.crossing = self.cost/(self.delta+self.epsilon) if self.cost else None

    def g_numeric(self, a, beta):
        optimum_radius = np.maximum(float(self.crossing)*a, sqrt(float(self.coulomb*beta/self.delta)))
        return float(self.delta)*optimum_radius - float(self.cost)*a + float(beta*self.coulomb)/optimum_radius

    def g_lower_and_slope(self, a, beta):
        radius = self.crossing*a
        if radius**2 <= self.coulomb*beta/self.delta:
            return 2*sqrt_floor(self.delta*self.coulomb*beta)-self.cost*a, -self.cost
        value = -self.epsilon*radius + self.coulomb*beta/radius
        slope = -self.epsilon*self.crossing - self.coulomb*beta/(self.crossing*a**2)
        return value, slope

    def geometry_lower(self, beta, b, gap, multiplier):
        # The minimized geometry is globally convex. Support it by a single tangent.
        lo, hi = b, b+self.cost/(2*gap*multiplier)
        while hi-lo > F(1, 10000):
            mid = (lo+hi)/2
            _, slope = self.g_lower_and_slope(mid, beta)
            if slope + 2*multiplier*gap*(mid-b) > 0:
                hi = mid
            else:
                lo = mid
        at = (lo+hi)/2
        value, slope = self.g_lower_and_slope(at, beta)
        right = value+slope*(b-at)-slope**2/(4*multiplier*gap)-multiplier/2
        return min(self.g_lower_and_slope(b, beta)[0], right)

    def numeric_exterior(self, cutoffs):
        from radial import finite_difference

        rows = []
        tangents = ("1", "1.5", "1.75", "2", "2.25", "2.5", "2.75", "3") if self.z == 5 else (
                    "2", "2.5", "3", "3.5", "4", "4.5", "5")
        for b in cutoffs:
            options = []
            for scale in sorted({b, 2*b, 4*b, F(1)}):
                for t in map(F, tangents):
                    setting = (0, b, F(0), scale, t)
                    candidates = []
                    for ell in range(4 if self.z >= 9 else 3):
                        levels = finite_difference(self.z, None, ell, start=float(b), n=1300,
                                                   levels=4, screening=setting)
                        candidates.extend(e for e in levels for _ in range(2*(2*ell+1)))
                    energy = sum(sorted(candidates+[0.0]*self.n)[:self.n])-float(t*t/(2*scale))
                    options.append((energy-float(self.neutral_upper), t, scale))
            rows.append((b, *max(options)))
        return rows

    def exact(self, best):
        _, b, _, tangent, scale, beta, multiplier = best
        setting = (0, b, F(0), scale, tangent)
        ext = [enclose(self.z, None, ell, fill=4, start=b, subdivisions=128, screening=setting)
               for ell in range(4 if self.z >= 9 else 3)]
        exterior_lower, _ = occupied(ext, self.n)
        gap = exterior_lower - tangent**2/(2*scale) - self.neutral_upper
        if gap <= 0:
            return {"status": "failed", "b": str(b), "gap_lower": str(gap),
                    "reason": "exterior gap lower certificate not positive"}
        spec = [enclose(self.z, beta, ell, fill=4, subdivisions=128)
                for ell in range(5 if self.z >= 9 else 4)]
        occupied_lower, _ = occupied(spec, self.n)
        geometry = self.geometry_lower(beta, b, gap, multiplier)
        margin = occupied_lower + geometry - beta*self.neutral_upper
        return {"status": "passed" if margin>0 else "failed",
                "b": str(b), "beta": str(beta), "lambda": str(multiplier),
                "tangent": str(tangent), "scale": str(scale), "gap_lower": str(gap),
                "gap_lower_float": float(gap), "outer_spectrum": ext,
                "weighted_spectrum": spec, "orbital_sum_lower": str(occupied_lower),
                "geometry_lower": str(geometry), "margin_lower": str(margin),
                "margin_lower_float": float(margin)}

    def refine_fluorine(self, rows):
        # Fine-grid integer Sturm counts at the three occupied spectral thresholds.
        beta = F(7,50)
        thresholds = [(("-5.735", "-1.128"), "-0.385"),
                      (("-0.416",), "-0.381"), ((), "-0.381")]
        spectra = []
        for ell, (levels, remainder) in enumerate(thresholds):
            observed = [count(self.z,beta,ell,F(t),lower=True,subdivisions=512)
                        for t in (*levels,remainder)]
            assert observed == list(range(len(levels)+1))
            spectra.append({"ell":ell,"levels":[{"lower":str(F(t))} for t in levels],
                            "remaining_lower":str(F(remainder)), "sturm_counts":observed})
        # All ell >= 2 are bounded below by the ell=2 ground floor.
        orbital_sum, fill = occupied(spectra,self.n)
        refined = []
        for row in rows:
            if F(row["beta"]) != beta or F(row["gap_lower"]) <= 0:
                continue
            b, gap, multiplier = (F(row[key]) for key in ("b","gap_lower","lambda"))
            geometry = self.geometry_lower(beta,b,gap,multiplier)
            margin = orbital_sum+geometry-beta*self.neutral_upper
            result = dict(row, weighted_spectrum=spectra, spectral_subdivisions=512,
                          orbital_sum_lower=str(orbital_sum), geometry_lower=str(geometry),
                          occupation=[[str(e),ell,i] for e,ell,i in fill],
                          margin_lower=str(margin), margin_lower_float=float(margin),
                          status="passed" if margin>0 else "failed")
            refined.append(result)
            print("refined", self.z, result["status"], str(b), str(beta), str(multiplier),
                  float(margin), flush=True)
        return refined

    def search(self, cutoffs, betas):
        assert self.delta > 0 and self.epsilon > 0 and self.dipole > 0
        assert self.crossing >= self.n
        rows = self.numeric_exterior(cutoffs)
        orbital = {b: numeric_spectrum(self.z, float(b), self.n)
                   - float(b*self.neutral_upper) for b in betas}
        multipliers = list(map(F, ("0.3", "0.45", "0.65", "0.9", "1.25", "1.75", "2.5",
                                   "3.5", "5", "7", "10", "15", "22")))
        approximate = []
        for b, gap, t, scale in rows:
            print("exterior", self.z, float(b), gap, "t", float(t), "scale", float(scale), flush=True)
            if gap <= 0:
                continue
            after = float(b)+np.linspace(0, 12, 2401)
            for beta in betas:
                screened = self.g_numeric(after, beta)
                for multiplier in multipliers:
                    augmented = screened + float(multiplier)*(gap*(after-float(b))**2-.5)
                    margin = orbital[beta]+float(np.min(augmented))
                    approximate.append((margin, b, gap, t, scale, beta, multiplier))
        top = sorted(approximate, reverse=True)[:8]
        exact = [self.exact(row) for row in top[:3]]
        for row in exact:
            print("cert", self.z, row["status"], row.get("b"), row.get("beta"),
                  row.get("lambda"), row.get("margin_lower_float"), flush=True)
        refined = self.refine_fluorine(exact) if self.z == 9 else []
        return {"dipole_coefficient": str(self.dipole), "outer_slope": str(self.delta),
                "all_electron_slope": str(-self.epsilon), "pinned_linear_cost": str(self.cost),
                "pinned_crossing": str(self.crossing),
                "approximate_exterior_gaps": [[str(b), d, str(t), str(s)] for b,d,t,s in rows],
                "approximate_parameter_rows": len(approximate),
                "approximate_positive": sum(r[0]>0 for r in approximate),
                "exact_counts": {name:sum(row["status"]==name for row in exact)
                                 for name in ("passed","failed")},
                "approximate_best": [[v,str(b),d,str(t),str(s),str(beta),str(lam)]
                                     for v,b,d,t,s,beta,lam in top], "exact": exact,
                "refined": refined,
                "refined_counts": {name:sum(row["status"]==name for row in refined)
                                   for name in ("passed","failed")}}


def main():
    import sys

    proof = cross_certificate()
    spherical = json.loads((ROOT/"low_z.json").read_text())["spherical_escape"]
    obstructions = {}
    for z, n in ((6,9), (7,10), (8,11), (10,14)):
        per_outer = 1+F(spherical[str(n-1)]["two_w_over_n_upper_ceiling"])-z
        if per_outer < 0:
            obstructions[z] = {"status": "failed", "outer": n-1, "per_outer_upper": str(per_outer),
                               "total_upper": str((n-1)*per_outer)}
        else:
            obstructions[z] = {"status": "not_run", "outer": n-1,
                               "per_outer_example_upper": str(per_outer),
                               "certified_pinned_slope": str(gamma(n-1)+1-z)}
    choices = {
        5: ("boron",8, ("0.10","0.12","0.14","0.16","0.18","0.20","0.22","0.24","0.26",
                       "0.28","0.34","0.40","0.46","0.52","0.58","0.65","0.75","0.85",
                       "1","1.25","1.5","2","3","4"),
            ("0.02","0.04","0.06","0.08","0.10","0.15","0.22","0.32","0.44","0.60",
             "0.8","1","1.4","2")),
        9: ("fluorine",13, ("0.04","0.06","0.08","0.10","0.12","0.14","0.16","0.18",
                             "0.20","0.22","0.24","0.28","0.34","0.4","0.5","0.7","1"),
            ("0.015","0.022","0.03","0.045","0.06","0.075","0.09","0.11","0.14",
             "0.18","0.22","0.30","0.44","0.60","0.8")),
    }
    results = {"pinned_cross_bernstein_leaves": proof, "exterior_escape_obstructions": obstructions}
    keys = [int(charge) for charge in sys.argv[1:]] or list(choices)
    for charge in keys:
        name, n, cutoffs, betas = choices[charge]
        results[name] = PinnedAtom(charge,n).search(list(map(F,cutoffs)),list(map(F,betas)))
    output = "one_moment.json" if not sys.argv[1:] else f"one_moment_{'_'.join(sys.argv[1:])}.json"
    (ROOT/output).write_text(json.dumps(results,indent=2)+"\n")


if __name__ == "__main__":
    main()
