"""Build or replay the finite Schur-PSD dual certificate using rational arithmetic."""
import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
import heapq
import json
from math import ceil, comb, factorial, floor
from pathlib import Path


ALPHA = Q(9, 13)
# Positive rational (frequency, mass) pairs; optimization is not part of verification.
ATOMS = tuple((Q(k), Q(w)) for k, w in [
    ("259/30", "24/7"), ("191/15", "27/4"), ("175/11", "79/14"),
    ("221/12", "147/17"), ("680/31", "175/17"), ("393/16", "39/8"),
    ("425/16", "125/19"), ("863/30", "104/19"), ("859/27", "48/7"),
    ("1098/31", "54/13"), ("1109/29", "21/10"), ("373/9", "29/19"),
    ("501/11", "4/9"),
])
PI_LO = Q("3.14159265358979323846")  # Real.pi_gt_d20 / Real.pi_lt_d20
PI_HI = Q("3.14159265358979323847")
PI_REF = Q("3.14159265359")
PI_ERR = max(PI_REF - PI_LO, PI_HI - PI_REF)
DEGREE = 8
SCALE = 10**10
AREA_SCALE = 10**12
FACT = tuple(factorial(j) for j in range(16))
OUTPUT = Path(__file__).with_name("m2_certificate.json")
TARGET = Q("1.03872")


def nearest(x, scale):
    return Q(floor(x * scale + Q(1, 2)), scale)


def sin_cos(x):
    """Return rational centers for sin x, cos x and one shared absolute error."""
    n = floor(2 * x / PI_REF + Q(1, 2))
    y = x - n * PI_REF / 2
    z = nearest(y, 10**8)
    # Both Taylor polynomials have degree <= 14; the sine coefficient at 14 is zero.
    s = sum((-1)**(j//2) * z**j / FACT[j] for j in range(1, 15, 2))
    c = sum((-1)**(j//2) * z**j / FACT[j] for j in range(0, 15, 2))
    err = abs(n) * PI_ERR / 2 + abs(y - z) + abs(z)**15 / FACT[15] + Q(1, 2*SCALE)
    s, c = nearest(s, SCALE), nearest(c, SCALE)
    s, c = ((s, c), (c, -s), (-s, -c), (-c, s))[n % 4]
    return s, c, Q(ceil(err*SCALE), SCALE)


# Coefficient of the i-th degree-D Bernstein basis polynomial in (t-1/2)^j.
BERN = tuple(tuple(sum(Q(comb(j, l)*comb(i, l), comb(DEGREE, l)) *
                       Q(-1, 2)**(j-l) for l in range(min(i, j)+1))
                   for j in range(DEGREE+1)) for i in range(DEGREE+1))


@lru_cache(maxsize=None)
def atom_factors(width):
    # Taylor-expand each atom about t=1/2, where r=a+width*t.
    factors = []
    truncation = Q(0)
    for k, w in ATOMS:
        c = w/k
        scale = k * width
        coeff = tuple(c * scale**j / FACT[j] for j in range(DEGREE+1))
        factors.append((k, coeff, sum(v/2**j for j, v in enumerate(coeff))))
        truncation += c * (scale/2)**(DEGREE+1) / FACT[DEGREE+1]
    return factors, truncation


@dataclass(frozen=True)
class Cell:
    a: Q
    b: Q
    lo: Q
    hi: Q

    def row(self):
        return [str(x) for x in (self.a, self.b, self.lo, self.hi)]


def enclose(a, b):
    """Enclose integral of r*[q(r)]_+ with q=1/2-alpha*r+sum (w/k)sin(kr)."""
    width = b-a
    mid = (a+b)/2
    factors, error = atom_factors(width)
    coeff = [Q(1, 2) - ALPHA*mid, -ALPHA*width] + [Q(0)]*(DEGREE-1)
    for k, scales, sensitivity in factors:
        s, c, trig_err = sin_cos(k*mid)
        derivatives = (s, c, -s, -c)
        for j, scale in enumerate(scales):
            coeff[j] += scale * derivatives[j % 4]
        error += sensitivity * trig_err
    # Round the power coefficients once, charging the error on |t-1/2| <= 1/2.
    rounded = [nearest(x, SCALE) for x in coeff]
    error += sum(abs(x-y)/2**j for j, (x, y) in enumerate(zip(coeff, rounded)))
    error = Q(ceil(error*SCALE), SCALE)
    hi, signed_lo = Q(0), Q(0)
    for i, row in enumerate(BERN):
        beta = sum(x*y for x, y in zip(row, rounded))
        # Integral r B_{i,D}(t) dr over this cell (including dr/dt).
        mass = width * (a + width*Q(i+1, DEGREE+2)) / (DEGREE+1)
        hi += mass * max(Q(0), beta+error)
        signed_lo += mass * (beta-error)
    return Cell(a, b, Q(floor(max(Q(0), signed_lo)*AREA_SCALE), AREA_SCALE),
                Q(ceil(hi*AREA_SCALE), AREA_SCALE))


def cutoff():
    return (Q(1, 2)+sum(w/k for k, w in ATOMS)) / ALPHA


def partition():
    # Rational endpoint above the analytic cutoff keeps all subsequent midpoints dyadic.
    end = ceil(cutoff())
    first = enclose(Q(0), Q(end))
    heap = [(first.lo-first.hi, first.a, first)]
    total = first.hi
    while ALPHA + 4*PI_HI*total > TARGET:
        _, _, old = heapq.heappop(heap)
        mid = (old.a+old.b)/2
        total -= old.hi
        for a, b in ((old.a, mid), (mid, old.b)):
            cell = enclose(a, b)
            total += cell.hi
            heapq.heappush(heap, (cell.lo-cell.hi, a, cell))
    return sorted((cell for _, _, cell in heap), key=lambda cell: cell.a)


def certificate(cells):
    if not (ALPHA > 0 and all(k > 0 and w > 0 for k, w in ATOMS)):
        raise ValueError("All spectral masses, frequencies and alpha must be positive")
    end = cells[-1].b
    if cells[0].a != 0 or end < cutoff() or any(c.a >= c.b for c in cells):
        raise ValueError("Invalid integration domain")
    if any(left.b != right.a for left, right in zip(cells, cells[1:])):
        raise ValueError("Invalid partition")
    if any(not (0 <= c.lo <= c.hi) for c in cells):
        raise ValueError("Invalid positive-part integral enclosure")
    lo, hi = sum(c.lo for c in cells), sum(c.hi for c in cells)
    bound = ALPHA + 4*PI_HI*hi
    # C_Dirac^3 = 81/(32*pi).  Round the enhancement upper bound up to 5 decimals.
    low, high = 0, 200000
    while high-low > 1:
        n = (low+high)//2
        if bound**3 * 32*PI_HI < 81*Q(n, 100000)**3:
            high = n
        else:
            low = n
    fx = Q(high, 100000)
    margin = Q(1039, 1000)-bound
    cube_slack = 81*fx**3 - 32*PI_HI*bound**3
    if not (bound <= TARGET and margin >= Q(1, 10000) and cube_slack > 0 and fx < Q("1.1166")):
        raise ValueError("Target inequality failed")
    return {
        "alpha": str(ALPHA), "atoms_k_w": [[str(k), str(w)] for k, w in ATOMS],
        "R_cut": str(cutoff()), "partition_end": str(end),
        "pi_lo": str(PI_LO), "pi_hi": str(PI_HI), "taylor_degree_q": DEGREE,
        "cell_columns": ["a", "b", "integral_lower", "integral_upper"],
        "subintervals": [c.row() for c in cells],
        "fraction_verification": {
            "cell_count": len(cells), "integral_lower": str(lo), "integral_upper": str(hi),
            "positive_part_zero_from": str(max((c.b for c in cells if c.hi > 0), default=Q(0))),
            "C_lower_for_this_witness": str(ALPHA + 4*PI_LO*lo), "C_upper": str(bound),
            "1039_over_1000_minus_C_upper": str(margin), "Fx_upper": str(fx),
            "81_Fx_upper_cubed_minus_32_pi_hi_C_upper_cubed": str(cube_slack),
            "tail_slack_alpha_times_end_minus_half_minus_sum_w_over_k": str(ALPHA*(end-cutoff())),
        },
    }


def lean_summary(data):
    """Emit kernel checks of the rational summary, taking the cell bounds as inputs."""
    results = data["fraction_verification"]
    print("import Std\nset_option maxRecDepth 32768\nset_option maxHeartbeats 5000000")
    for name, value in (("alpha", data["alpha"]), ("piHi", data["pi_hi"]),
                        ("cut", data["R_cut"]), ("area", results["integral_upper"]),
                        ("cost", results["C_upper"]), ("fx", results["Fx_upper"])):
        print(f"def {name} : Rat := {value}")
    ratios = ", ".join(f"({w}) / ({k})" for k, w in data["atoms_k_w"])
    bounds = ", ".join(row[3] for row in data["subintervals"])
    print(f"def atomRatios : List Rat := [{ratios}]")
    print(f"def cellUpper : List Rat := [{bounds}]")
    for statement in ("(1/2 + atomRatios.sum) / alpha = cut",
                      f"cut ≤ {data['partition_end']}", "cellUpper.sum = area",
                      "alpha + 4*piHi*area = cost", "cost < 1038715/1000000",
                      "32*piHi*cost^3 < 81*fx^3", "fx < 11166/10000"):
        print(f"example : {statement} := by decide +kernel")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify", action="store_true", help="read and replay the saved certificate")
    mode.add_argument("--lean-summary", action="store_true",
                      help="replay cells and emit final rational checks for lean --stdin")
    args = parser.parse_args()
    if args.verify or args.lean_summary:
        saved = json.loads(OUTPUT.read_text())
        cells = [enclose(Q(a), Q(b)) for a, b, _, _ in saved["subintervals"]]
        data = certificate(cells)
        if data != saved:
            raise ValueError("Saved certificate differs from exact replay")
        if args.lean_summary:
            lean_summary(data)
            return
    else:
        data = certificate(partition())
        OUTPUT.write_text(json.dumps(data, indent=2) + "\n")
    results = data["fraction_verification"]
    print(f"M={len(ATOMS)} K={results['cell_count']} R_end={data['partition_end']}")
    for key in ("integral_upper", "C_upper", "Fx_upper", "1039_over_1000_minus_C_upper"):
        print(f"{key}={results[key]}")


if __name__ == "__main__":
    main()
