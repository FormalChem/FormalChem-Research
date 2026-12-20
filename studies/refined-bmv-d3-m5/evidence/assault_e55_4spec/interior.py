import argparse
import json
from pathlib import Path
from time import monotonic

from search import DEGREES, old_paths, parents, triangle
from triangle_gram import targets_for
from polynomial_gram import compositions
from grid_margin import margin
from grid_search import problem_from_values, recover


def solve_cell(vertices, degree, elevation, iterations):
    targets = targets_for(degree, elevation, vertices)
    data = {"elevation": elevation, "coefficients": []}
    for power in compositions(degree+elevation, 3):
        values = {word: polynomial.get(power, 0) for word, polynomial in targets.items()}
        problem, scales, blocks = problem_from_values(values, 4, "all")
        if scales is None:
            return None
        _, point, evidence = problem.solve(iterations, 1e-11)
        minimum = evidence["affine_iterate_min_scaled_eigenvalue"]
        if minimum <= 0:
            point, _, evidence = margin(problem, 60)
            minimum = evidence["affine_min_scaled_eigenvalue"]
        if minimum <= 0:
            return None
        exact = recover(point, problem, scales, values, blocks)
        if exact is None:
            return None
        data["coefficients"].append({"blocks": [[c, paths] for c, paths in blocks],
                                     "packed": exact["packed"]})
    return data


def interior_cell(path):
    return all(0 < x < y < 1 for x, y in triangle(path))


def campaign(queue, depth, elevations, iterations, output):
    while queue:
        path = queue.pop()
        if interior_cell(path):
            vertices = triangle(path)
            started = monotonic()
            found = []
            for degree in DEGREES[::-1]:
                for elevation in elevations:
                    proof = solve_cell(vertices, degree, elevation, iterations)
                    if proof is not None:
                        found.append({"path": path, "degree": degree, **proof})
                        break
                else:
                    break
            if len(found) == len(DEGREES):
                print(json.dumps({"path": path, "status": "exact_feasible",
                                  "elapsed_s": round(monotonic()-started, 3)}), flush=True)
                with output.open("a") as file:
                    for proof in found:
                        file.write(json.dumps(proof, separators=(",", ":")) + "\n")
                    file.flush()
                continue
            print(json.dumps({"path": path, "status": "unresolved",
                              "elapsed_s": round(monotonic()-started, 3)}), flush=True)
        if len(path) < depth:
            queue.extend((*path, i) for i in range(3, -1, -1))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--depth", type=int, default=5)
    parser.add_argument("--elevations", type=int, nargs="+", default=(0,))
    parser.add_argument("--iterations", type=int, default=180)
    parser.add_argument("--path", action="append")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    paths = list(parents(old_paths())) if args.path is None else [tuple(map(int, p)) for p in args.path]
    campaign(list(reversed(paths)), args.depth, args.elevations, args.iterations, args.output)


if __name__ == "__main__":
    main()
