"""Recompute the integer Jacobian, support probes and both pivot certificates."""

import argparse
import json
from math import lcm, prod
from pathlib import Path

from sympy import Matrix, eye

from stage3_export_lean_certs import P, find_pivot_and_mod_inv
from w46_ccd_breakdown_cert import build_exact_exterior_quadrics


ROOT = Path(__file__).resolve().parents[1]
POSITIVE = (0, 20, 33, 41, 46, 57, 68, 82)
NEGATIVE = (3, 6, 19, 22, 34, 40, 50, 53, 55, 60, 66, 76)
RANK = 70
RADIX = 1 << 40


def pack(row, base):
    value = 0
    for entry in reversed(row):
        assert 0 <= entry < base
        value = base * value + int(entry)
    return value


def flattening_probes(t, dim, other_pairs, indices, *, holes):
    probes = {}
    for fixed in range(dim):
        for pair in other_pairs:
            row = []
            for j in range(dim):
                if j == fixed:
                    row.append(0)
                    continue
                edge = tuple(sorted((j, fixed)))
                key = (edge, pair) if holes else (pair, edge)
                row.append((1 if j < fixed else -1) * t[indices[key]])
            if sum(map(abs, row)) == 1:
                j = next(i for i, value in enumerate(row) if value)
                probes.setdefault(j, [fixed, list(pair), row[j]])
            if not holes:
                assert row[5] == 0
    assert sorted(probes) == list(range(5))
    return [probes[i] for i in range(5)]


def certificates():
    holes, parts, exc, _, terms = build_exact_exterior_quadrics(5, 6)
    indices = {e: i for i, e in enumerate(exc)}
    point = [0] * len(exc)
    for sign, support in [(1, POSITIVE), (-1, NEGATIVE)]:
        for i in support:
            h, v = divmod(i, 10)
            point[indices[holes[h], holes[v]]] = sign
    assert point.count(1) == 8 and point.count(-1) == 12
    assert all(point[i] == 0 for i, (_, p) in enumerate(exc) if 5 in p)

    jac = [[0] * len(exc) for _ in terms]
    quad = []
    for row, monomials in zip(jac, terms):
        quad.append(sum(s * point[a] * point[b] for s, a, b in monomials))
        for s, a, b in monomials:
            row[a] += s * point[b]
            row[b] += s * point[a]
    assert quad == [0] * 75

    rows, cols, inverse = find_pivot_and_mod_inv(jac, RANK)
    # Orient the minor by reversing the last two pivot rows.
    rows[-2:] = rows[-2:][::-1]
    for row in inverse:
        row[-2:] = row[-2:][::-1]
    pivot = Matrix(jac).extract(rows, cols)
    det = int(pivot.det(method="domain-ge"))
    assert det == -18 and (pivot * Matrix(inverse) - eye(RANK)).applyfunc(lambda z: z % P).is_zero_matrix
    lower, upper, swaps = pivot.LUdecomposition()
    assert not swaps
    # Clear denominators on each row of the elimination operator, so E A = U over Z.
    elimination = lower.inv()
    factors = [lcm(*(x.q for x in elimination.row(i)), *(x.q for x in upper.row(i)))
               for i in range(RANK)]
    E = Matrix.diag(*factors) * elimination
    U = Matrix.diag(*factors) * upper
    assert all(x.q == 1 for x in list(E) + list(U))
    assert E * pivot == U and E.is_lower and U.is_upper
    assert prod(U.diagonal()) == det * prod(E.diagonal())

    # Sparse row order agrees with the derivative of each of the eighteen monomials.
    selected = {j: k for k, j in enumerate(cols)}
    sparse = [[(selected[a], s * point[b]) for s, u, v in terms[i]
               for a, b in [(u, v), (v, u)] if a in selected and point[b]] for i in rows]
    inverse_words = [pack(row, RADIX) for row in inverse]
    quotients = []
    for i, sparse_row in enumerate(sparse):
        product = sum((x % P) * inverse_words[j] for j, x in sparse_row)
        quotient, remainder = divmod(product - RADIX**i, P)
        assert remainder == 0 and quotient >= 0
        quotients.append(quotient)
    return {
        "positive_5x5": POSITIVE, "negative_5x5": NEGATIVE,
        "point": point, "quadrics": quad,
        "hole_probes": flattening_probes(point, 5, parts, indices, holes=True),
        "particle_probes": flattening_probes(point, 6, holes, indices, holes=False),
        "rows": rows, "cols": cols, "sparse": sparse, "det": det,
        "prime": P, "rank": RANK, "radix": RADIX,
        "inverse_rows": [hex(x) for x in inverse_words],
        "quotient_rows": [hex(x) for x in quotients],
        "elimination_rows": [[(j, int(x)) for j, x in enumerate(row) if x] for row in E.tolist()],
        "upper_rows": [[(j, int(x)) for j, x in enumerate(row) if x] for row in U.tolist()],
    }


def lean_tables(cert):
    def vector(xs):
        return "#v[" + ", ".join(map(str, xs)) + "]"

    def array(name, xs):
        return f"private def {name} : Array ℕ := #[\n  " + ",\n  ".join(map(str, xs)) + "]"

    def packed_sparse(name, rows):
        # Stored in 16-bit slots as (column + 1, signed byte).
        def slot(j, x):
            assert 0 <= j < 70 and -128 <= x <= 127
            return (j + 1) * 256 + (x % 256)
        return array(name, [hex(pack([slot(j, x) for j, x in row], 65536)) for row in rows])

    pivot_digits = [dict(row).get(j, 0) + 1 for row in cert["sparse"] for j in range(RANK)]
    upper = [[dict(row).get(j, 0) for j in range(RANK)] for row in cert["upper_rows"]]
    return "\n\n".join([
        "def pV5 : Vector ℤ 150 :=\n  " + vector(cert["point"]),
        "private def pointWord : ℕ := " + hex(pack([x + 32 for x in cert["point"]], 64)),
        "def pV5PivotRows : Vector (Fin 75) 70 :=\n  " + vector(cert["rows"]),
        "def pV5PivotCols : Vector (Fin 150) 70 :=\n  " + vector(cert["cols"]),
        "private def colLookup : Array ℕ :=\n  #[" + ", ".join(
            str(cert["cols"].index(c) + 1 if c in cert["cols"] else 0) for c in range(150)) + "]",
        packed_sparse("pivotWords", cert["sparse"]),
        "private def pivotDigits : ℕ := " + hex(pack(pivot_digits, 4)),
        packed_sparse("eliminationWords", cert["elimination_rows"]),
        array("upperWords", [hex(pack([x+128 for x in row], 256)) for row in upper]),
        "private def inverseRows : Vector ℕ 70 :=\n  " + vector(cert["inverse_rows"]).replace(", ", ",\n    "),
        "private def quotientRows : Vector ℕ 70 :=\n  " + vector(cert["quotient_rows"]).replace(", ", ",\n    "),
    ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sync-lean", action="store_true", help="refresh the marked Lean numeral tables")
    parser.add_argument("--check", action="store_true", help="compare both saved certificates without writing")
    args = parser.parse_args()
    cert = certificates()
    data = ROOT / "data/stage5_z511_smooth_pv5.json"
    output = json.dumps(cert, separators=(",", ":")) + "\n"
    lean = ROOT / "CCZ511SmoothAndToys.lean"
    start = "-- Begin generated certificate tables.\n"
    stop = "\n-- End generated certificate tables."
    tables = lean_tables(cert)
    if args.check or args.sync_lean:
        source = lean.read_text()
        prefix, body = source.split(start)
        old, suffix = body.split(stop)
        if args.check:
            assert old == tables and data.read_text() == output
        else:
            lean.write_text(prefix + start + tables + stop + suffix)
    if not args.check:
        data.write_text(output)
    print("20 signed coordinates, 75 zeros, support ranks (5,5), Jacobian pivot 70, "
          "det = -18, modular inverse and integer triangular factors verified.")


if __name__ == "__main__":
    main()
