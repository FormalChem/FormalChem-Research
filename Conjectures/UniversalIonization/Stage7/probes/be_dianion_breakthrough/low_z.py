"""Certified neutral trial margins and spherical escape witnesses."""
import json
from fractions import Fraction as F
from math import floor, isqrt, sqrt
from pathlib import Path

import numpy as np

from radial import enclose, finite_difference, occupied
from slater import neutral

ROOT = Path(__file__).resolve().parent
CERTIFICATES = json.loads((ROOT / "geometry.json").read_text())
GEOMETRY_DENOMINATOR = 10**8


def gamma(n):
    item = CERTIFICATES[str(n)]
    return F(item["gamma_numerator"], item["denominator"])


def sqrt_floor(x, scale=GEOMETRY_DENOMINATOR):
    return F(isqrt((x.numerator * scale**2) // x.denominator), scale)


def rational_sphere(count):
    rng = np.random.default_rng(20261212 + count)
    radius = np.ones((count, 1))
    mask = np.eye(count, dtype=bool)
    best_energy, best_points = np.inf, None
    for _ in range(8):
        points = rng.normal(size=(count, 3))
        points /= np.linalg.norm(points, axis=1, keepdims=True)
        for step in range(720):
            diff = points[:, None, :] - points[None, :, :]
            distances = np.linalg.norm(diff, axis=2)
            distances[mask] = np.inf
            acc = np.sum(diff / distances[:, :, None]**3, axis=1)
            tangent = acc - np.sum(acc * points, axis=1, keepdims=True) * points
            rate = 0.06 if step < 500 else 0.025
            points = points + rate * tangent
            points /= np.linalg.norm(points, axis=1, keepdims=True)
        energy = float(np.triu(1 / distances).sum())
        if energy < best_energy:
            best_energy, best_points = energy, points.copy()
    points = []
    for x, y, z in best_points:
        # Stereographic rounding gives exactly unit vectors.
        sign = 1 if z >= 0 else -1
        a = F(round(x / (1 + abs(z)) * 10**5), 10**5)
        b = F(round(y / (1 + abs(z)) * 10**5), 10**5)
        norm = 1 + a*a + b*b
        points.append((2*a/norm, 2*b/norm, sign * (1-a*a-b*b)/norm))
    return points


def pair_sum_upper(points):
    result = F(0)
    for i, point in enumerate(points):
        assert sum(x*x for x in point) == 1
        for other in points[:i]:
            d_squared = sum((x-y)**2 for x, y in zip(point, other))
            result += F(1, sqrt_floor(d_squared))
    return result


def numeric_spectrum(z, beta, n, *, start=0, max_ell=4):
    orbitals = []
    for ell in range(max_ell + 1):
        values = finite_difference(z, beta, ell, start=start, levels=5)
        orbitals.extend([e for e in values for _ in range(2 * (2*ell+1))])
    floor_energy = -0.375 if beta is not None else 0.0
    return sum(sorted(orbitals + [floor_energy] * n)[:n])


def certify_spectral(z, beta):
    spectral = []
    for ell in range(6):
        row = enclose(z, beta, ell, fill=5 if ell == 0 else 3, subdivisions=128)
        spectral.append(row)
        if not row["levels"] and F(row["remaining_lower"]) >= F(-19, 50):
            break
    else:
        raise ArithmeticError("unverified angular tail")
    return spectral


def certify_row(z, n, beta):
    spectral = certify_spectral(z, beta)
    lower, fills = occupied(spectral, n)
    neutral_upper = neutral(z)
    delta = gamma(n) - z
    g = sqrt_floor(delta * beta * (n-1))
    margin = lower + n * g - beta * neutral_upper
    all_n = {}
    for larger in range(n, 2*z+1):
        # Averaging the same n-particle inequality over all subsets.
        value = gamma(n)*F(larger-1, n-1)
        delta_larger = value-z
        gn = sqrt_floor(delta_larger*beta*(larger-1))
        sum_lower, _ = occupied(spectral, larger)
        margin_larger = sum_lower + larger*gn - beta*neutral_upper
        all_n[larger] = {"margin_lower": str(margin_larger),
                         "margin_lower_float": float(margin_larger)}
    return {
        "status": "passed" if all(F(row["margin_lower"])>0 for row in all_n.values()) else "failed",
        "beta": str(beta), "gamma_n": str(gamma(n)), "delta": str(delta),
        "g_lower": str(g), "orbital_sum_lower": str(lower),
        "enclosures": spectral, "occupation": [[str(e), ell, j] for e, ell, j in fills],
        "neutral_upper": str(neutral_upper), "neutral_upper_float": float(neutral_upper),
        "margin_lower_float": float(margin), "margin_lower": str(margin),
        "through_lieb_cap": all_n,
    }


def main():
    result = {"spherical_escape": {}, "zero_moment": {}}
    for count in range(7, 15):
        points = rational_sphere(count)
        w_upper = pair_sum_upper(points)
        result["spherical_escape"][count] = {
            "points": [[str(x) for x in p] for p in points],
            "two_w_over_n_upper": float(2 * w_upper / count),
            "two_w_over_n_upper_ceiling": str(F(ceil_rational(2 * w_upper / count), 10**6)),
        }
        print("sphere", count, float(2 * w_upper / count), flush=True)
    for z, candidate, beta in [(5, 8, F(1,2)), (6, 9, F(7,20)), (7, 10, F(1,4)),
                                (8, 11, F(3,20)), (9, 13, F(1,5)), (10, 14, F(1,5))]:
        for n in (candidate, candidate+1):
            delta = gamma(n)-z
            key = f"{z},{n}"
            if delta <= 0:
                sphere = F(result["spherical_escape"][n]["two_w_over_n_upper_ceiling"])
                result["zero_moment"][key] = {
                    "status": "failed", "gamma_n": str(gamma(n)), "delta": str(delta),
                    "sphere_proves_impossibility": sphere < z,
                }
                print(key, "geometric gap", float(delta), flush=True)
                continue
            if z >= 9:
                options = [F(x) for x in ("0.08","0.12","0.16","0.20","0.25","0.35","0.5")]
                beta = max(options, key=lambda b: numeric_spectrum(z, float(b), n)
                           + n * sqrt(float(delta * b * (n-1))) - float(b * neutral(z)))
            row = certify_row(z, n, beta)
            result["zero_moment"][key] = row
            print(key, row["status"], float(beta), row["margin_lower_float"], flush=True)
    result["fluorine_n13_required_geometry"] = tight_fluorine(result["spherical_escape"][13])
    counts = {name: sum(row["status"]==name for row in result["zero_moment"].values())
              for name in ("passed","failed")}
    result["zero_moment_counts"] = counts
    (ROOT / "low_z.json").write_text(json.dumps(result, indent=2) + "\n")


def tight_fluorine(sphere):
    z, n = 9, 13
    sphere_gamma_upper = F(sphere["two_w_over_n_upper_ceiling"])
    options = []
    for beta in map(F, ("0.10","0.12","0.14")):
        spectra = certify_spectral(z,beta)
        lower,fills = occupied(spectra,n)
        # The ell=0 essential edge can be occupied with n orthogonal tail packets.
        upper = [F(-3,8)]*n
        for channel in spectra:
            ell = channel["ell"]
            upper.extend(F(level["upper"]) for level in channel["levels"] if level["upper"] is not None
                         for _ in range(2*(2*ell+1)))
        upper = sum(sorted(upper)[:n])
        offset = beta*neutral(z)
        minimum = F(z) + (max(F(0), offset-upper)/n)**2/(beta*(n-1))
        sufficient = F(z) + (max(F(0), offset-lower)/n)**2/(beta*(n-1))
        options.append({"beta":str(beta), "necessary_gamma_lower":str(minimum),
                        "necessary_gamma_lower_float":float(minimum),
                        "sufficient_gamma_threshold":str(sufficient),
                        "sufficient_gamma_threshold_float":float(sufficient),
                        "orbital_sum_lower":str(lower), "orbital_sum_upper":str(upper),
                        "enclosures":spectra})
        print("F13 required gamma", float(beta), float(minimum), float(sufficient), flush=True)
    extension = {}
    for file in ("geometry_half_powers.json","geometry_extended.json"):
        path = ROOT/file
        if path.exists():
            value = json.loads(path.read_text())[str(n)]
            extension[file] = str(F(value["gamma_numerator"],value["denominator"]))
    return {"status": "failed", "scope":"tested constant-screen certificates with the exact Slater trial threshold",
            "geometry_against_sphere_upper":str(sphere_gamma_upper),
            "certified_alternative_gammas":extension, "selected_beta_enclosures":options}


def ceil_rational(value):
    scaled = value * 10**6
    return -((-scaled.numerator) // scaled.denominator)


if __name__ == "__main__":
    main()
