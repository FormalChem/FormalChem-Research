import argparse
import json
import sys
from fractions import Fraction
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "kernel_general"))
from polynomial_gram import (add, compositions, equations, exposed_faces, gram_columns,
                             monomial, multiply, permute, recover, scale, solve, variables)


def target(degree, size, multiplier):
    p = {exponents: multiplier for exponents in compositions(degree, size)}
    p[(degree//size,)*size] -= multiplier*comb(degree+size-1, size-1)
    return p


def quintic(adjacent, degree):
    x, y, z, v, u = variables(5)
    one = monomial(0, 0, 0, 0, 0)
    dy, dz = add(y, scale(x, -1)), add(z, scale(x, -1))

    def cycle(poly):
        return add(*(permute(poly, tuple((i+j) % 5 for i in range(5))) for j in range(5)))

    edge_factors = [add(a, b) for a, b in ((x, y), (y, z), (z, v), (v, u), (u, x))]
    columns, sizes = [], []
    for a in range(adjacent+1):
        total = degree+4*adjacent+a
        features = [multiply(*([x]*i+[dy]*j+[dz]*k))
                    for i, j, k in compositions(total//2, 3) if j+k]
        weight = multiply(one, *([x]*(total % 2)+[edge_factors[2]]*(adjacent-a)))
        columns.append(gram_columns(features, [permute(f, (0, 4, 3, 2, 1)) for f in features],
                                    weight, cycle))
        sizes.append(len(features))
    denominator = multiply(one, *(edge_factors*adjacent))
    shifted = {p: 5*(comb(9, 5-degree) - 126*(max(p) <= 1))
               for p in compositions(degree, 5)}
    return columns, sizes, multiply(denominator, shifted)


def quartic(degree, cauchy, center, aware=False):
    x, y, z, w = variables(4)
    one = monomial(0, 0, 0, 0)
    p = scale(add(x, z), Fraction(1, 2))
    q = scale(add(x, scale(z, -1)), Fraction(1, 2))
    h = add(y, scale(p, -1))
    opposite = scale(add(y, w), Fraction(1, 2))
    columns, sizes = [], []
    common = max(cauchy, center)
    for order in range(cauchy+1):
        for anchor in range(center+1):
            total = degree+order+anchor
            for parity in (0, 1):
                features = [multiply(*([p]*i+[q]*j+[h]*k))
                            for i, j, k in compositions(total//2, 3) if j % 2 == parity and j+k]
                weight = multiply(one, *([p]*(common-anchor+total % 2)+[opposite]*(common-order)))
                columns.append(gram_columns(features, [permute(f, (0, 3, 2, 1)) for f in features],
                                            weight, lambda poly: add(poly, permute(poly, (3, 0, 1, 2)))))
                sizes.append(len(features))
    denominator = multiply(one, *([p, opposite]*common))
    if aware:
        mean = scale(add(x, y), Fraction(1, 2))
        difference = scale(add(x, scale(y, -1)), Fraction(1, 2))
        for parity in (0, 1):
            features = [multiply(*([mean]*(degree//2-i)+[difference]*i))
                        for i in range(1, degree//2+1) if i % 2 == parity]
            columns.append(gram_columns(features, [permute(f, (3, 2, 1, 0)) for f in features],
                                        denominator,
                                        lambda poly: add(poly, permute(poly, (3, 0, 1, 2)))))
            sizes.append(len(features))
    return columns, sizes, multiply(target(degree, 4, 2), denominator)


def cubic(degree, order):
    c, s, t = variables(3)
    one = monomial(0, 0, 0)
    difference = multiply(add(s, scale(c, -1)), add(t, scale(c, -1)))
    pairs = (add(c, s), add(c, t), add(s, t))

    def cycle(poly):
        return add(poly, permute(poly, (1, 2, 0)), permute(poly, (2, 0, 1)))

    columns, sizes = [], []
    for p in range(order+1):
        total = degree-2+2*order+p
        d = total//2
        # Use Cauchy features vanishing at a zero path node.
        left = [monomial(d-i, i, 0) for i in range(int(bool(p)), d+1)]
        weight = multiply(difference, *([pairs[-1]]*(order-p)+[c]*(total % 2)))
        columns.append(gram_columns(left, [permute(f, (0, 2, 1)) for f in left], weight, cycle))
        sizes.append(len(left))
    denominator = multiply(one, *(list(pairs)*order))
    return columns, sizes, multiply(target(degree, 3, 1), denominator)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("case", choices=("5,5", "12,4", "15,3"))
    parser.add_argument("first", type=int)
    parser.add_argument("second", type=int)
    parser.add_argument("--iterations", default=8000, type=int)
    parser.add_argument("--faces", action="store_true")
    parser.add_argument("--schur", action="store_true")
    parser.add_argument("--interior-point", action="store_true")
    args = parser.parse_args()
    if args.case == "5,5":
        columns, sizes, p = quintic(args.first, args.second)
    elif args.case == "12,4":
        columns, sizes, p = quartic(12, args.first, args.second, args.schur)
    else:
        columns, sizes, p = cubic(15, args.first)
    rows = equations(columns, p)
    print({"case": args.case, "orders": [args.first, args.second],
           "blocks": sizes, "equations": len(rows)}, flush=True)
    if args.faces:
        try:
            rows = exposed_faces(rows, sizes)
        except ArithmeticError:
            print(json.dumps({"affine_system": "inconsistent"}))
            raise SystemExit
    if args.interior_point:
        from endpoint_kernel_search import interior_point

        width = len(rows[0])-1
        point, evidence = interior_point(sizes, [(list(row[:-1]), row[-1], 0) for row in rows],
                                         [1]*width, args.iterations)
        print(json.dumps(evidence), flush=True)
        if point is None:
            raise SystemExit
        residual = evidence["scaled_residual"]
        minimum = evidence["scaled_minimum_eigenvalue"]
    else:
        point, iterations, residual, minimum = solve(rows, sizes, args.iterations)
        print(json.dumps({"iterations": iterations, "coefficient_residual": residual,
                          "minimum_eigenvalue": minimum}), flush=True)
    if residual < 1e-8 and minimum > -1e-8:
        result = recover(rows, point, sizes)
        print(json.dumps(result, default=str))
