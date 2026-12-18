import json
from itertools import product
from math import comb, exp, expm1, fsum, log, sqrt
from random import Random


def compositions(n, m):
    if m == 1:
        yield (n,)
    else:
        for first in range(n + 1):
            for rest in compositions(n - first, m - 1):
                yield (first, *rest)


def delta(n, *values):
    if min(values) == max(values):
        return 0.0
    h = [1.0] + [0.0] * n
    for value in values:
        for k in range(1, n + 1):
            h[k] += value * h[k - 1]
    count = comb(n + len(values) - 1, len(values) - 1)
    mean = h[n] / count
    if min(values) == 0:
        return mean
    logs = tuple(map(log, values))
    center = fsum(logs) / len(values)
    geometric = exp(n * center)
    difference = mean - geometric
    if difference > 1e-7 * mean:
        return difference

    def remainder(t):
        if abs(t) < 1e-3:
            return t * t * (0.5 + t * (1/6 + t * (1/24 + t * (1/120 + t/720))))
        return expm1(t) - t

    centered = tuple(value - center for value in logs)
    return geometric * fsum(
        remainder(fsum(k * value for k, value in zip(powers, centered)))
        for powers in compositions(n, len(values))
    ) / count


def points():
    rng = Random(261100129)
    grid = {(i / 120, j / 120) for j in range(121) for i in range(j + 1)}
    grid.update(tuple(sorted((rng.random(), rng.random()))) for _ in range(4000))
    ends = [10.0**(-i / 4) for i in range(1, 29)]
    for gap, y in product(ends, (0.0, 0.01, 0.1, 0.25, 0.5, 0.75, 0.9, 0.99, 1.0)):
        grid.update(((max(0.0, y - gap), y), (y, min(1.0, y + gap)), (min(y, gap), y)))
    for gap, relative in product(ends, (0.0, 0.001, 0.01, 0.1, 0.5, 0.9, 0.99, 0.999, 1.0)):
        grid.update(((1.0 - gap, 1.0 - gap * relative), (gap * relative, gap)))
    return sorted(grid - {(1.0, 1.0)})


def scan(n, samples):
    names = ("G_over_delta", "H_over_delta", "H_two_terms_over_delta", "G_two_terms_over_delta")
    all_minima = {name: (0.0, 0.0, 0.0) for name in names}
    distinct_minima = {}
    visible_negative_counts = dict.fromkeys(names, 0)
    for x, y in samples:
        if x == y or y == 1.0:
            continue  # All four differences vanish exactly on these edges.
        target = delta(n, x, y, 1.0)
        s1 = sqrt(delta(n, y, y, x)) * sqrt(delta(n, 1.0, 1.0, x)) / target
        s2 = sqrt(delta(n, x, x, y)) * sqrt(delta(n, 1.0, 1.0, y)) / target
        s3 = sqrt(delta(n, x, x, 1.0)) * sqrt(delta(n, y, y, 1.0)) / target
        values = (s1 + s2 + s3 - 1,
                  (s1**(2/3) + s2**(2/3) + s3**(2/3))**1.5 - 1,
                  (s1**(2/3) + s3**(2/3))**1.5 - 1,
                  s1 + s3 - 1)
        for name, value in zip(names, values):
            if name not in distinct_minima or value < distinct_minima[name][0]:
                distinct_minima[name] = value, x, y
            if value < all_minima[name][0]:
                all_minima[name] = value, x, y
            visible_negative_counts[name] += value < -1e-8
    return {"minima_including_edges": all_minima, "minima_distinct": distinct_minima,
            "counts_below_minus_1e_minus_8": visible_negative_counts}


if __name__ == "__main__":
    samples = points()
    print(json.dumps({"points_per_n": len(samples)}), flush=True)
    for n in (1, 2, 3, 4, 5, 6, 8, 10, 15, 25, 50, 100):
        print(json.dumps({"n": n, **scan(n, samples)}), flush=True)
