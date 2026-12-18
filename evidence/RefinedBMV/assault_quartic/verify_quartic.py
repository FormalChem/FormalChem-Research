"""Verify the kernel identity for twice the unnormalized quartic defect."""

import argparse
import json
import sys
from collections import defaultdict
from fractions import Fraction
from itertools import permutations
from math import comb, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "kernel_general"))
from polynomial_gram import add, compositions, ldl_pivots, monomial, multiply, permute, scale, variables


ONE = monomial(0, 0, 0, 0)
X, Y, Z, W = variables(4)
ROTATE = (3, 0, 1, 2)
SWAP_ANCHORS = (2, 1, 0, 3)
SWAP_NODES = (0, 3, 2, 1)


def power(poly, exponent):
    return multiply(ONE, *([poly]*exponent))


def denominator(exponents):
    p = scale(add(X, Z), Fraction(1, 2))
    r = scale(add(Y, W), Fraction(1, 2))
    factors = [p, r, scale(add(p, r), Fraction(1, 2))]
    factors.extend(scale(add(x, y), Fraction(1, 2)) for x, y in ((X,Y), (Z,W), (Y,Z), (W,X)))
    return multiply(*(power(factor, exponent) for factor, exponent in zip(factors, exponents)))


def feature(block, index, base_degree):
    parity = block["parity"]
    if block["family"] == "schur":
        degree = (base_degree+sum(block["denominator_powers"]))//2-2*(block["weight"] == "xyzw")
        return multiply(power(scale(add(X,Y), Fraction(1, 2)), degree-index),
                        power(scale(add(X,scale(Y,-1)), Fraction(1, 2)), index))
    if block["basis"] == "explicit":
        return {(a, b, c, 0): Fraction(value) for a, b, c, value in index}
    i, j, k = index
    if block["basis"] in ("centered", "sparse"):
        p = scale(add(X,Z), Fraction(1,2))
        q = scale(add(X,scale(Z,-1)), Fraction(1,2))
        if block["basis"] == "centered":
            node = power(add(Y,scale(p,-1)), k)
        elif j:
            node = power(Y,k)
        else:
            node = add(power(Y,k), scale(power(p,k),-1))
        return multiply(power(p,i), power(q,j), node)
    if block["basis"] != "monomial":
        raise ValueError(block["basis"])
    degree = i+j+k
    poly = monomial(i,k,j,0)
    if parity is None:
        return add(poly, scale(monomial(degree,0,0,0), -1))
    if i != j:
        poly = add(poly, scale(monomial(j,k,i,0), (-1)**parity))
    if parity == 0:
        weight = -1 if i != j else Fraction(-1, 2)
        poly = add(poly, scale(add(monomial(degree,0,0,0), monomial(0,0,degree,0)), weight))
    return poly


def parse_ldl(block):
    gram = [list(map(Fraction, row)) for row in block["matrix"]]
    assert len(gram) and all(len(row) == len(gram) for row in gram)
    assert all(gram[i][j] == gram[j][i] for i in range(len(gram)) for j in range(i))
    pivots = ldl_pivots(gram)
    assert pivots is not None and pivots == list(map(Fraction, block["ldl_pivots"]))
    assert all(pivot > 0 for pivot in pivots)
    if "unit_lower_columns" in block:
        size = len(gram)
        columns = block["unit_lower_columns"]
        assert len(columns) == size
        lower = [[Fraction(i == j) for j in range(size)] for i in range(size)]
        for j, column in enumerate(columns):
            denominator, numerators = column["denominator"], column["numerators"]
            assert denominator > 0 and len(numerators) == size-j-1
            for i, numerator in enumerate(numerators, start=j+1):
                lower[i][j] = Fraction(numerator, denominator)
        assert all(gram[i][j] == sum(lower[i][k]*lower[j][k]*pivots[k] for k in range(j+1))
                   for i in range(size) for j in range(i+1))
    return gram, pivots


def with_explicit_ldl(block):
    gram, pivots = parse_ldl(block)
    size = len(gram)
    lower = [[Fraction(i == j) for j in range(size)] for i in range(size)]
    columns = []
    for j in range(size):
        for i in range(j+1, size):
            lower[i][j] = (gram[i][j]-sum(lower[i][k]*lower[j][k]*pivots[k] for k in range(j)))/pivots[j]
        d = lcm(*(lower[i][j].denominator for i in range(j+1, size)))
        columns.append({"denominator":d, "numerators":[int(d*lower[i][j]) for i in range(j+1,size)]})
    explicit = {**block, "unit_lower_columns":columns}
    parse_ldl(explicit)
    return explicit


def cleared_block(block, common, base_degree):
    raw = [feature(block, index, base_degree) for index in block["indices"]]
    transform = block.get("transform")
    left = raw if transform is None else [
        add(*(scale(poly, value) for poly, value in zip(raw, row) if value))
        for row in transform]
    is_opposite = block["family"] == "opposite"
    assert is_opposite or block["family"] == "schur"
    a, b, _, edge_xy, edge_zw, edge_yz, edge_wx = block["denominator_powers"]
    assert all(isinstance(n, int) and n >= 0 for n in block["denominator_powers"])
    if is_opposite:
        assert edge_xy == edge_wx and edge_yz == edge_zw
    else:
        assert a == b == 0 and edge_xy == edge_zw and block["weight"] in ("one", "xyzw")
    right = [permute(poly, SWAP_NODES if is_opposite else (3, 2, 1, 0)) for poly in left]
    gram, pivots = parse_ldl(block)
    assert len(left) == len(gram)
    poly = add(*(scale(multiply(a, b), gram[i][j])
                 for i, a in enumerate(left) for j, b in enumerate(right) if gram[i][j]))
    weight = {"one": ONE, "x": X, "p": scale(add(X, Z), Fraction(1,2)), "xz": multiply(X,Z),
              "opposite_nodes": multiply(Y,W), "xyzw": multiply(X,Y,Z,W)}[block["weight"]]
    poly = multiply(poly, weight)
    remaining = [a-b for a, b in zip(common, block["denominator_powers"])]
    assert all(n >= 0 for n in remaining)
    poly = multiply(poly, denominator(remaining))
    if is_opposite and block["weight"] == "x":
        poly = add(poly, permute(poly, SWAP_ANCHORS))
    if is_opposite:
        full = add(poly, permute(poly, ROTATE))
    else:
        # Edge Schur acts on pair vectors indexed by (x,y) and (w,z).
        orbit = ((0,1,2,3), (3,0,1,2), (2,3,0,1), (1,2,3,0),
                 (3,2,1,0), (2,1,0,3), (1,0,3,2), (0,3,2,1))
        full = scale(add(*(permute(poly, order) for order in orbit)), Fraction(1,4))
    return full, pivots, max(value.denominator for row in gram for value in row)


def target(degree, root, near_balanced):
    poly = {tuple(root*k for k in term): 2 for term in compositions(degree, 4)}
    if near_balanced:
        q, r = divmod(degree, 4)
        orbit = set(permutations((q+1,)*r+(q,)*(4-r)))
        adjustment = {tuple(root*k for k in term): Fraction(-2*comb(degree+3,3),len(orbit)) for term in orbit}
    else:
        assert degree*root % 4 == 0
        adjustment = {(degree*root//4,)*4: -2*comb(degree+3,3)}
    return add(poly, adjustment)


def bridge_blocks():
    # (XYZW)^12 times the one-large-exponent identity on reciprocal nodes.
    features = [
        [(5, 11, 6, 1), (6, 11, 5, -1)],
        [(6, 10, 6, 1), (5, 12, 5, -1)],
        [(4, 12, 6, 1), (6, 12, 4, -1)],
    ]
    return [with_explicit_ldl({"family":"opposite", "weight":"one", "basis":"explicit", "parity":None,
                              "denominator_powers":[0]*7, "indices":[terms], "matrix":[[182]], "ldl_pivots":[182]})
            for terms in features]


def nonzero(poly):
    return {term: value for term, value in poly.items() if value}


def grid_verify(left, right, nodes, degree):
    # All nodes and coefficients are rational. Clear the scalar coefficient
    # denominator once, then evaluate both polynomials over the integers.
    scalar = lcm(*(Fraction(value).denominator for poly in (left, right) for value in poly.values()))
    integer_polys = [{term: int(value*scalar) for term, value in poly.items()} for poly in (left,right)]
    node_powers = {node: [node**i for i in range(degree+1)] for node in nodes}

    def specialize(poly, values):
        out = defaultdict(int)
        for (head, *tail), coefficient in poly.items():
            out[tuple(tail)] += values[head]*coefficient
        return out

    count = 0
    maximum = 0
    for x in nodes:
        left_x, right_x = [specialize(poly,node_powers[x]) for poly in integer_polys]
        for y in nodes:
            left_xy, right_xy = [specialize(poly,node_powers[y]) for poly in (left_x, right_x)]
            for z in nodes:
                left_xyz, right_xyz = [specialize(poly,node_powers[z]) for poly in (left_xy, right_xy)]
                left_terms = [(k, a) for (k,), a in left_xyz.items()]
                right_terms = [(k, a) for (k,), a in right_xyz.items()]
                for values in node_powers.values():
                    residual = sum(a*values[k] for k, a in left_terms)-sum(a*values[k] for k, a in right_terms)
                    maximum = max(maximum, abs(residual))
                    count += 1
    return count, str(Fraction(maximum, scalar))


def verify(path):
    data = json.loads(path.read_text())
    n, root = data["degree"], data["root"]
    common = data["common_denominator_powers"]
    assert len(common) == 7 and common[0] == common[1] and len(set(common[3:])) == 1
    assert all(isinstance(n, int) and n >= 0 for n in common)
    blocks = data["blocks"]
    block_polynomials = []
    for block in blocks:
        block_polynomials.append(cleared_block(block, common, n*root))
    left = nonzero(add(*(poly for poly, _, _ in block_polynomials)))
    right = nonzero(multiply(denominator(common), target(n, root, data["near_balanced"])))
    assert left == right
    degree = n*root+sum(common)
    if data["near_balanced"]:
        assert (n, root, common) == (11, 1, [0]*7)
        bridge = data["root_bridge"]
        assert bridge["root"] == 4 and bridge["cleared_degree"] == 44
        bridge_polynomials = [cleared_block(block, common, n*4) for block in bridge["blocks"]]
        left = nonzero(add({tuple(4*e for e in term): value for term, value in left.items()},
                           *(poly for poly, _, _ in bridge_polynomials)))
        right = nonzero(target(11,4,False))
        assert left == right
        degree = 44
        block_polynomials.extend(bridge_polynomials)
    assert max(sum(term) for term in left.keys() | right.keys()) == degree
    nodes = range(1,degree+2)
    count, residual = grid_verify(left,right,nodes,degree)
    assert count == len(nodes)**4 and residual == "0"
    return {"case":[n,4], "status":"verified", "matrix_assumption":"A_psd_B_hermitian"
            if all(block["family"] == "opposite" for block in blocks) else "A_psd_B_psd",
            "block_sizes":[len(pivots) for _, pivots, _ in block_polynomials],
            "explicit_exact_ldl":all("unit_lower_columns" in block for block in blocks)
            and (not data["near_balanced"]
                 or all("unit_lower_columns" in block for block in data["root_bridge"]["blocks"])),
            "minimum_ldl_pivot_by_block":[str(min(pivots)) for _, pivots, _ in block_polynomials],
            "maximum_gram_entry_denominator_by_block":[d for _, _, d in block_polynomials],
            "cleared_degree_bound":degree, "positive_rational_integer_nodes_per_coordinate":len(nodes),
            "full_tensor_grid_points": count, "maximum_exact_grid_residual":residual,
            "maximum_exact_coefficient_residual":"0", "psd_boundary":"replace A by A + epsilon I and use continuity"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.certificate), indent=2))
