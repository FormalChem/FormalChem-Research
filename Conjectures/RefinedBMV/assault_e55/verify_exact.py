import json
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb

import grid_margin
import grid_search
import ordered_search
import rational_obstruction
import rational_search
import triangle_gram
import triangle_search
from e55_three_spectrum import verify_word_average
from polynomial_gram import add, compositions, multiply, permute, scale, variables

HERE = grid_search.HERE


def artifacts():
    return (file for file in sorted(HERE.glob("*.json")) if file.name != "verification.json")


def verify_shift_identity():
    s, *nodes = variables(6)
    shifted = [add(s, x) for x in nodes]
    h5 = add(*(multiply(*(v for v, p in zip(shifted, powers) for _ in range(p)))
               for powers in compositions(5, 5)))
    direct = add(h5, scale(multiply(*shifted), -126))
    expanded = {
        (5 - j, *powers): coefficient
        for j in range(2, 6) for powers, coefficient in grid_search.defect_polynomial(j).items()
    }
    assert all(direct.get(p, 0) == expanded.get(p, 0) for p in direct.keys() | expanded.keys())
    x, y, z, v, u = variables(5)

    def diff(a, b):
        return add(a, scale(b, -1))

    quadratic = scale(add(multiply(diff(y, x), diff(u, x)), multiply(diff(z, x), diff(v, x))), 210)
    average = add(*(permute(quadratic, tuple((i + shift) % 5 for i in range(5))) for shift in range(5)))
    defect2 = grid_search.defect_polynomial(2)
    assert all(average.get(p, 0) == 5 * defect2.get(p, 0) for p in average.keys() | defect2.keys())
    # Shift of a fixed coefficient F_j after an additional scalar translation.
    for degree in (3, 4, 5):
        lhs = add(*(scale(multiply(*(v for v, p in zip(shifted, powers) for _ in range(p))), coefficient)
                    for powers, coefficient in grid_search.defect_polynomial(degree).items()))
        rhs = {(degree - j, *powers): comb(5 - j, degree - j) * coefficient
               for j in range(2, degree + 1)
               for powers, coefficient in grid_search.defect_polynomial(j).items()}
        assert all(lhs.get(p, 0) == rhs.get(p, 0) for p in lhs.keys() | rhs.keys())
    return {"balanced_word_and_gap_counts": verify_word_average(), "shift_identity": "exact",
            "quadratic_kernel": "exact", "shift_of_each_coefficient": "exact", "arbitrary_dimension_degrees": [2, 4]}


def verify_grid_files():
    result = {}
    for file in artifacts():
        record = json.loads(file.read_text())
        if not isinstance(record, dict) or not {"nodes", "sectors", "degree"} <= record.keys():
            continue
        if record.get("exact"):
            verified = grid_search.verify(record)
        elif record.get("dual"):
            nodes = tuple(map(Fraction, record["nodes"]))
            dual = {tuple(word): Fraction(value) for word, value in record["dual"]}
            verified = grid_margin.dual_check(dual, grid_search.values_for(nodes, record["degree"]),
                                             list(grid_search.path_blocks(len(nodes), record["sectors"])))
            assert verified is not None
        else:
            continue
        possible_margin = ("affine_iterate_min_scaled_eigenvalue", "affine_min_scaled_eigenvalue")
        minima = {key: record[key] for key in possible_margin if key in record}
        result[file.name] = {**verified, "nodes": record["nodes"], "degree": record["degree"],
                             "sectors": record["sectors"], **minima}
    return result


def verify_rational_files():
    result = {}
    for file in artifacts():
        record = json.loads(file.read_text())
        if not isinstance(record, dict):
            continue
        if "gram_matrices" in record:
            result[file.name] = rational_search.verify(record)
        elif "order_chambers_dihedral" in record or "tail_order" in record and "packed" in record:
            result[file.name] = ordered_search.verify(record)
        elif "local_factor_rotation_orbits" in record:
            result[file.name] = rational_obstruction.verify(record)
        elif record.get("status") in ("exact_affine_inconsistent", "exact_infeasible", "exact_cyclic_ncsos_infeasible") and "nodes" not in record:
            result[file.name] = rational_obstruction.verify(record)
    return result


def standard_subtriangle(path):
    triangle = tuple(tuple(map(Fraction, p)) for p in triangle_search.CORNERS)
    for index in path:
        triangle = triangle_search.subdivide(triangle)[index]
    return triangle_search.triangle_strings(triangle)


def verify_triangles():
    result = {}
    for file in sorted(HERE.glob("triangle*.json")):
        record = json.loads(file.read_text())
        if "packed" in record:
            result[file.name] = triangle_gram.verify(record)
    for file in sorted(HERE.glob("triangle*.jsonl")):
        records = [json.loads(line) for line in file.read_text().splitlines()]
        if not records:
            continue
        verified = [record for record in records if record["status"] == "exact_feasible"]
        data = {"cells_tried": len(records), "cells_verified": len(verified), "ldl_blocks": 0,
                "coefficient_equalities": 0, "split_clusters_used": False}
        for record in verified:
            evidence = triangle_search.verify(record)
            data["ldl_blocks"] += evidence.get("ldl_blocks", 0)
            data["coefficient_equalities"] += evidence.get("coefficient_equalities", 0)
            data["split_clusters_used"] |= bool(record.get("clusters"))
        if records[0]["triangle"] == standard_subtriangle(()) and all(
                record["triangle"] == standard_subtriangle(record["subdivision_path"]) for record in records):
            paths = [tuple(record["subdivision_path"]) for record in verified
                     if set(record["packed"]) >= {"3", "5"}]
            for first, second in combinations(paths, 2):
                common = min(len(first), len(second))
                assert first[:common] != second[:common]
            area = sum((Fraction(1, 4 ** len(p)) for p in paths), Fraction(0))
            data.update({"full_normalized_triangle_verified": area == 1, "certified_area_fraction": str(area)})
        else:
            data["individually_verified_triangles"] = [record["triangle"] for record in verified]
        result[file.name] = data
    return result


if __name__ == "__main__":
    print(json.dumps({"degree_reduction": verify_shift_identity(), "finite_grid": verify_grid_files(),
                      "continuous_rational": verify_rational_files(), "four_spectrum": verify_triangles()},
                     indent=2, allow_nan=False))
