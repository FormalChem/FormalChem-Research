import argparse
from collections import defaultdict
from fractions import Fraction
import json
from pathlib import Path

import numpy as np

from endpoint import solve
from family import adaptive
from verify import catalog, cover, read_jsonl, triangle

HERE = Path(__file__).resolve().parent


def collapsed(vertex, edge):
    x, y = vertex
    return (x, y - x, 1 - y)[edge] == 0


def chart(path, edge):
    vertices = triangle(path)
    included = [i for i, vertex in enumerate(vertices) if collapsed(vertex, edge)]
    other = [i for i in range(3) if i not in included]
    if len(included) == 2:
        return (*included, *other), False
    assert len(included) == 1
    return (*other, *included), True


def trial(path, degree, permutation, reverse, edge):
    if edge == 0 and degree == 5:
        return adaptive(path, permutation, [], 4, 3, degree, reverse)
    vertices = tuple(triangle(path)[i] for i in permutation)
    saved = {}
    for tangent in (0, degree, *range(1, degree)):
        lower, upper = saved.get(0), saved.get(degree)
        warm = None
        if lower is not None:
            warm = np.array([float(Fraction(v)) for v in lower["packed"]])
            if upper is not None and len(upper["packed"]) == len(warm):
                warm = (1-tangent/degree) * warm + tangent/degree * np.array(
                    [float(Fraction(v)) for v in upper["packed"]])
        proof, evidence = solve(vertices, degree, 0, tangent, "faces", 80, False, True, reverse, warm)
        if proof is None:
            return None, {"tangent": tangent, **evidence}
        saved[tangent] = proof
    return {"path": path, "degree": degree, "permutation": permutation, "reverse": reverse,
            "tangent_certificates": list(saved.values())}, {"status": "exact_feasible"}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--edge", type=int, choices=(0, 1, 2), required=True)
    parser.add_argument("--path", action="append")
    parser.add_argument("--interior", type=Path, default=HERE / "search_inputs" / "interior_certificates.jsonl")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    fresh = defaultdict(set)
    for record in read_jsonl(args.interior):
        fresh[tuple(record["path"])].add(record["degree"])
    for name in ("02", "12", "20", "21", "10", "01", "001", "110", "002", "220", "112", "221"):
        fresh[tuple(map(int, name))] = {3, 5}
    corners = {(0, 0, 0), (1, 1, 1), (2, 2, 2)}
    paths = [path for path, done in cover(catalog(), fresh)
             if not done and path[:3] not in corners and any(collapsed(vertex, args.edge) for vertex in triangle(path))]
    if args.path:
        paths = [tuple(map(int, path)) for path in args.path]
    for path in paths:
        permutation, reverse = chart(path, args.edge)
        for degree in (3, 5):
            proof, outcome = trial(path, degree, permutation, reverse, args.edge)
            print(json.dumps({"path": path, "degree": degree, **outcome}), flush=True)
            if proof is None:
                break
            with args.output.open("a") as file:
                file.write(json.dumps(proof, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
