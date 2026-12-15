"""Search Legendre–Laplace minorants and verify them in integer arithmetic."""
import json
import math
import re
import subprocess
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import legvander

ROOT = Path(__file__).resolve().parent
DEN = 1_000_000
TERMS = [(0, 0)] + [(k, ell) for k in range(1, 9) for ell in range(6)]
LEGENDRE = [
    tuple((-1)**(ell-j) * math.comb(ell,j) * math.comb(ell+j,j)
          for j in range(ell+1))
    for ell in range(9)
]


def multiply(left, right):
    product = {}
    for (i, j), a in left.items():
        for (k, ell), b in right.items():
            key = i + k, j + ell
            product[key] = product.get(key, 0) + a * b
    return {key: value for key, value in product.items() if value}


def bernstein(poly):
    degree_x = max(i for i, _ in poly)
    degree_y = max(j for _, j in poly)
    scale_x = math.lcm(*(math.comb(degree_x, i) for i in range(degree_x + 1)))
    scale_y = math.lcm(*(math.comb(degree_y, j) for j in range(degree_y + 1)))
    return [
        [
            sum(
                coefficient * math.comb(x, i) * math.comb(y, j)
                * (scale_x // math.comb(degree_x, i))
                * (scale_y // math.comb(degree_y, j))
                for (i, j), coefficient in poly.items() if i <= x and j <= y
            )
            for y in range(degree_y + 1)
        ]
        for x in range(degree_x + 1)
    ]


def bisect_rows(rows):
    degree = len(rows) - 1
    left = [None] * (degree + 1)
    right = [None] * (degree + 1)
    for depth in range(degree + 1):
        left[depth] = [value << (degree - depth) for value in rows[0]]
        right[degree - depth] = [value << (degree - depth) for value in rows[-1]]
        rows = [[a + b for a, b in zip(row, following)]
                for row, following in zip(rows, rows[1:])]
    return left, right


def certify(coefficients, half_powers=False):
    angular_degree = max(ell for _, ell in coefficients)
    minorant = {
        (k, j): sum(coefficients.get((k, ell), 0) * LEGENDRE[ell][j]
                    for ell in range(j, angular_degree+1))
        for k in range(max(k for k, _ in coefficients) + 1) for j in range(angular_degree+1)
    }
    minorant = {key: value for key, value in minorant.items() if value}
    power = 2 if half_powers else 1
    negative_square = multiply({(0, 0): -4, (power, 1): 4}, multiply(minorant, minorant))
    for i, coefficient in enumerate((4, -4, 1)):
        negative_square[i*power, 0] = negative_square.get((i*power, 0), 0) + coefficient * DEN**2
    stack = [(bernstein(negative_square), 0)]
    leaves = 0
    max_depth = 0
    while stack:
        patch, depth = stack.pop()
        if all(min(row) >= 0 for row in patch):
            max_depth = max(max_depth, depth)
            leaves += 1
        elif depth == 28 or max(max(row) for row in patch) < 0:
            return None
        elif depth % 2 == 0:
            stack.extend((child, depth + 1) for child in bisect_rows(patch))
        else:
            stack.extend((list(zip(*child)), depth + 1)
                         for child in bisect_rows(list(zip(*patch))))
    return {"leaves": leaves, "max_depth": max_depth}


def dictionary(v, w, terms=TERMS):
    legendre = legvander(2 * w - 1, max(ell for _, ell in terms))
    return np.column_stack([v**k * legendre[:, ell] for k, ell in terms])


def lp(n, design, rhs, terms=TERMS):
    names = [f"x{i}" for i in range(len(terms))]
    lines = ["max: " + f"{n - 1} x0 " + " ".join("- " + name for name in names[1:]) + ";"]
    for row, value in zip(design, rhs):
        terms = " ".join(f"{a:+.12g} {name}" for a, name in zip(row, names) if abs(a) > 1e-13)
        lines.append(f"{terms} <= {value:.12g};")
    output = subprocess.run(["lp_solve", "-S2", "-timeout", "45"],
                            input="\n".join(lines), capture_output=True, text=True,
                            check=True).stdout
    values = dict(re.findall(r"^\s*(x\d+)\s+([\d.eE+-]+)\s*$", output, re.M))
    if set(values) != set(names):
        raise RuntimeError(output)
    return np.array([float(values[name]) for name in names])


def mesh(num):
    v, w = np.meshgrid(np.linspace(0, 1, num), np.linspace(0, 1, num))
    v, w = v.ravel(), w.ravel()
    rhs = (1 - v / 2) / np.sqrt(np.maximum(1 - v * w, 1e-24))
    return v, w, rhs


def optimize():
    v, w, rhs = mesh(37)
    design = dictionary(v, w)
    dense_v, dense_w, dense_rhs = mesh(191)
    dense_design = dictionary(dense_v, dense_w)
    result = {}
    baseline = {(0, 0): 791000, (1, 1): 425000, (1, 3): 40000,
                (2, 2): 60500, (4, 2): 110500}
    for n in [2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15]:
        trial_design, trial_rhs = design, rhs
        for _ in range(4):
            solution = lp(n, trial_design, trial_rhs)
            violations = dense_design @ solution - dense_rhs
            selected = np.argsort(violations)[-64:]
            if violations[selected[-1]] < 2e-6:
                break
            trial_design = np.vstack([trial_design, dense_design[selected]])
            trial_rhs = np.concatenate([trial_rhs, dense_rhs[selected]])
        integers = {term: int(round(value * DEN)) for term, value in zip(TERMS, solution)}
        for shift in (25, 50, 100, 200, 400, 800, 1600, 3200):
            coefficients = dict(integers)
            coefficients[0, 0] -= shift
            proof = certify(coefficients)
            if proof:
                break
        else:
            raise ArithmeticError(n)
        def score(c):
            return (n - 1) * c[0, 0] - sum(value for term, value in c.items() if term != (0, 0))
        if score(coefficients) < score(baseline):
            coefficients = baseline
            proof = certify(coefficients)
        assert proof and all(value >= 0 for value in coefficients.values())
        result[n] = {
            "gamma_numerator": score(coefficients), "denominator": DEN,
            "sampled_objective": float(n * solution[0] - sum(solution)),
            "coefficients": [[*term, value] for term, value in coefficients.items() if value],
            **proof,
        }
        print(n, score(coefficients) / DEN, proof, flush=True)
    (ROOT / "geometry.json").write_text(json.dumps(result, indent=2) + "\n")


def optimize_half_powers():
    import sys
    high_degrees = sys.argv[1] == "--extended"
    ns = [int(value) for value in sys.argv[2:]] or [13]
    angular_degree = 8 if high_degrees else 5
    terms = [(0,0)]+[(k,l) for k in range(1,17) for l in range(angular_degree+1)]
    v,w,rhs = mesh(42)
    design = dictionary(np.sqrt(v),w,terms)
    dv,dw,drhs = mesh(211)
    dense = dictionary(np.sqrt(dv),dw,terms)
    result = {}
    for n in ns:
        mat, target = design, rhs
        for _ in range(5):
            solution = lp(n,mat,target,terms)
            violations = dense @ solution - drhs
            select = np.argsort(violations)[-100:]
            mat, target = np.vstack([mat,dense[select]]), np.concatenate([target,drhs[select]])
        integers = {term:int(round(value*DEN)) for term,value in zip(terms,solution)}
        for shift in (10,25,50,100,200,400,800,1600,3200):
            coefficients = dict(integers)
            coefficients[0,0] -= shift
            proof = certify(coefficients, half_powers=True)
            if proof:
                break
        else:
            raise ArithmeticError(n)
        assert min(coefficients.values()) >= 0
        numerator = n*coefficients[0,0] - sum(coefficients.values())
        result[n] = {"gamma_numerator": numerator, "denominator": DEN,
                     "sampled_objective": float(n*solution[0]-sum(solution)),
                     "coefficients": [[*t,c] for t,c in coefficients.items() if c], **proof}
        print(n, numerator/DEN, result[n]["sampled_objective"], proof, flush=True)
    out = "geometry_extended.json" if high_degrees else "geometry_half_powers.json"
    (ROOT/out).write_text(json.dumps(result,indent=2)+"\n")


if __name__ == "__main__":
    import sys
    if len(sys.argv) > 1 and sys.argv[1] in {"--half-powers", "--extended"}:
        optimize_half_powers()
    else:
        optimize()
