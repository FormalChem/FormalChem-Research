"""Integer tropical search with exact strict exposure and BinaryCutPotential replay."""

import argparse
from collections import Counter
from itertools import permutations, product
import json
from pathlib import Path
from random import Random
from time import monotonic

if __package__:
    from .exact_oracle import edmonds, in_trees, score
else:
    from exact_oracle import edmonds, in_trees, score


def bellman(n, edges, left, d, g):
    """Relax b -> a for psi[a] - psi[b] <= (1_L(a)-1_L(b))*(g[a]+d[e])."""
    psi = [0] * n
    for _ in range(n):
        changed = False
        for i, (a, b) in enumerate(edges):
            bound = (1 if a < left else -1) * (g[a] + d[i])
            if psi[a] > psi[b] + bound:
                psi[a] = psi[b] + bound
                changed = True
        if not changed:
            return psi
    return None


def expose(n, edges, left, d, phi, mode, order):
    # phi is in quarter units. Each integer scale dominates the entire
    # possible difference at all lower levels, including the subset tie-break.
    scale = 1 + 2 * (n-1) * max(map(abs, d))
    base = []
    for i, (a, b) in enumerate(edges):
        if mode == "lex":
            base.append(-d[i] if a < left else scale * (4*d[i] - phi[b]))
        elif mode == "full":
            base.append(4 * (-d[i] if a < left else d[i]) - phi[b])
        else:
            raise ValueError(mode)
    w = [(x << len(edges)) + (1 << order[i]) for i, x in enumerate(base)]
    family = [edmonds(n, edges, r, w) for r in range(n)]
    g = [score(t, d) for t in family]
    return base, w, family, g


def replay(n, edges, left, d, candidate, trees):
    base, w, family, g, psi = candidate
    ties = 0
    for r, (tree, choices) in enumerate(zip(family, trees)):
        best, primary = score(tree, w), score(tree, base)
        if tuple(sorted(tree)) not in choices:
            raise ArithmeticError("invalid in-tree")
        tied = False
        for t in choices:
            if t != tree:
                if score(t, w) >= best or score(t, base) > primary:
                    raise ArithmeticError("not a strict maximizing tree")
                tied |= score(t, base) == primary
        ties += tied
        # score_reroot on every outgoing arc of the root.
        for i, (a, b) in enumerate(edges):
            if a == r:
                old, = (j for j in tree if edges[j][0] == b)
                moved = tuple(sorted((set(tree) - {old}) | {i}))
                if moved not in trees[b] or score(moved, d) + d[old] != g[a] + d[i]:
                    raise ArithmeticError("reroot failed")
    slack = [((a < left) - (b < left)) * (g[a] + d[i]) - psi[a] + psi[b]
             for i, (a, b) in enumerate(edges)]
    if min(slack) < 0:
        raise ArithmeticError("BinaryCutPotential failed")
    return ties, min(slack)


def search(n, edges, left, d, mode, rng, trees, limit):
    if any((a < left) == (b < left) for a, b in edges):
        raise ValueError("not PureBipartite")
    order = list(range(len(edges)))
    active = [a for a in range(1, left)]
    if mode == "full":
        active.extend(range(left + 1, n))
    thresholds = [[] for _ in range(n)]
    for i, (a, b) in enumerate(edges):
        for j, (c, e) in enumerate(edges):
            if a == c and b != e:
                thresholds[b].append((e, 4*(d[i]-d[j])*(1 if a >= left else -1)))
    bound = 4 * max(map(abs, d)) + 1
    phi = [0] * n
    for attempt in range(limit):
        step = attempt if attempt < 500 else attempt - 500
        if attempt == 500:
            # Restart the walk with independent tie permutations.
            rng = Random(77)
            phi = [0] * n
            order = list(range(len(edges)))
        elif step:
            rng.shuffle(order)
            if step % 12 == 0:
                phi = [0] * n
            k = rng.choice(active)
            if step % 3 and thresholds[k]:
                other, delta = rng.choice(thresholds[k])
                phi[k] = phi[other] + delta + rng.choice([-1, 0, 1])
            else:
                phi[k] = rng.randint(-bound, bound)
        base, w, family, g = expose(n, edges, left, d, phi, mode, order)
        psi = bellman(n, edges, left, d, g)
        if psi is not None:
            ties, slack = replay(n, edges, left, d, (base, w, family, g, psi), trees)
            return dict(status="certified", attempts=attempt+1, phi_times_four=phi,
                        order=order, family=family, psi=psi, tied_roots=ties, min_slack=slack)
    return dict(status="unknown", attempts=limit)


def connected(n, edges):
    for rev in (False, True):
        reach = {0}
        for _ in range(n):
            for a, b in edges:
                if rev:
                    a, b = b, a
                if a in reach:
                    reach.add(b)
        if len(reach) < n:
            return False
    return True


def graphs(left, right, rng, samples):
    n = left + right
    pairs = list(product(range(left), range(left, n)))
    complete = pairs + [(b, a) for a, b in pairs]
    yield "complete", complete
    seen = set()
    if left == right == 3:
        # Isomorphism here preserves the two labelled sides.
        for flips in product((0, 1), repeat=len(pairs)):
            edges = [(b, a) if f else (a, b) for f, (a, b) in zip(flips, pairs)]
            if not connected(n, edges) or tuple(sorted(edges)) in seen:
                continue
            yield "orientation", edges
            for p, q in product(permutations(range(left)), permutations(range(left, n))):
                perm = p + q
                seen.add(tuple(sorted((perm[a], perm[b]) for a, b in edges)))
    for j in range(samples):
        for _ in range(10000):
            if j % 2 and (left, right) != (3, 3):
                edges = [(b, a) if rng.randrange(2) else (a, b) for a, b in pairs]
            else:
                edges = [e for e in complete if rng.random() < .7]
            key = tuple(sorted(edges))
            if key not in seen and connected(n, edges) and any((b, a) not in edges for a, b in edges):
                seen.add(key)
                yield "asymmetric", edges
                break
        else:
            raise RuntimeError("asymmetric sample pool exhausted")


def data(edges, left, rng, draws):
    yield "zero", [0] * len(edges)
    yield "tail", [a-2 for a, _ in edges]
    yield "head", [3-b for _, b in edges]
    yield "one_arc", [int(i == 0) for i in range(len(edges))]
    for j in range(draws):
        size = [1, 4, 30, 1000][j % 4]
        row = [rng.randint(-size, size) for _ in edges]
        if j % 5 == 0:
            row = [x if a < left else b % 2 for x, (a, b) in zip(row, edges)]
        yield "draw", row


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--seed", type=int, default=20261222)
    parser.add_argument("--draws", type=int, default=40)
    parser.add_argument("--samples", type=int, default=8)
    parser.add_argument("--limit", type=int, default=20000)
    parser.add_argument("--resolve-only", action="store_true",
                        help="recheck unresolved L=3 lex cases from bipartite.jsonl using z3-solver")
    args = parser.parse_args()
    if args.resolve_only:
        resolve(args.output)
        return
    if min(args.draws, args.samples) < 0 or args.limit < 1:
        parser.error("need nonnegative sample counts and a positive search limit")
    args.output.mkdir(parents=True, exist_ok=True)
    rng, trial = Random(args.seed), Random(args.seed+1)
    start = monotonic()
    summary = {}
    with (args.output / "bipartite.jsonl").open("w") as out:
        for left, right in [(3, 3), (3, 4), (3, 5), (4, 4)]:
            n = left + right
            counts = Counter()
            for kind, edges in graphs(left, right, rng, args.samples):
                counts[kind] += 1
                trees = [{tuple(sorted(t)) for t in in_trees(n, edges, r)} for r in range(n)]
                extra = 48 if kind == "complete" and left == 3 and right <= 4 else 0
                for case, d in data(edges, left, rng, args.draws + extra):
                    counts["cases"] += 1
                    rec = dict(left=left, right=right, kind=kind, edges=edges, case=case, d=d)
                    for mode in ("lex", "full"):
                        res = search(n, edges, left, d, mode, trial, trees, args.limit)
                        rec[mode] = res
                        counts[mode+"_"+res["status"]] += 1
                        counts[mode+"_ties"] += bool(res.get("tied_roots"))
                        counts[mode+"_zero_slack"] += res.get("min_slack") == 0
                        counts[mode+"_retry"] += res["attempts"] > 1
                    print(json.dumps(rec), file=out)
            summary[f"{left}x{right}"] = counts
            print(left, right, counts, flush=True)
    (args.output / "bipartite.json").write_text(json.dumps(dict(
        seed=args.seed, draws=args.draws, samples=args.samples, limit=args.limit,
        seconds=monotonic()-start, summary=summary), indent=2) + "\n")


def lex_partition(edges, d):
    """Exact L=3 upper bound even with arbitrary per-root final tie choices.

    At fixed primary slopes keep only the largest (rightScore, leftCost).
    Every tree with those scores has the same G = rightScore - leftCost.
    On each face maximize G on L and minimize G on R independently. This
    weakens all Bellman inequalities simultaneously. Infeasibility even
    under this relaxation rules out every common exposing perturbation.
    """
    from fractions import Fraction
    from itertools import combinations
    from math import gcd, lcm

    n = max(max(e) for e in edges) + 1
    rows, lines = [], set()
    for r in range(n):
        planes = {}
        for t in in_trees(n, edges, r):
            slope = tuple(sum(edges[i][1] == v for i in t) for v in (1, 2))
            right = sum(d[i] for i in t if edges[i][0] >= 3)
            pair = (right, right - score(t, d))
            if slope not in planes or planes[slope] < pair:
                planes[slope] = pair
        rows.append([(i, j, a, b) for (i, j), (a, b) in planes.items()])
        for p, q in combinations(planes, 2):
            a, b = p[0]-q[0], p[1]-q[1]
            c = planes[p][0]-planes[q][0]
            divisor = gcd(a, b, c) * (1 if (a, b) > (0, 0) else -1)
            lines.add((a//divisor, b//divisor, c//divisor))

    def samples():
        if not lines:
            yield Fraction(0), Fraction(0), 0, 0
        for a, b, c in sorted(lines):
            # Parameterize by x if possible, otherwise by y. Every open
            # 2D cell touches an open segment, ray or whole line.
            cuts = set()
            for u, v, w in lines:
                det = a*v - b*u
                if det:
                    cuts.add(Fraction(c*v - b*w if b else a*w - c*u, det))
            points = sorted(cuts)
            spans = ([points[0]-1, points[-1]+1] +
                     [(x+y)/2 for x, y in zip(points, points[1:])]
                     if points else [Fraction(0)])
            for t in points + spans:
                x, y = (t, (c-a*t)/b) if b else (Fraction(c, a), t)
                yield x, y, 0, 0
                if t not in cuts:
                    yield x, y, a, b
                    yield x, y, -a, -b

    seen = set()
    viable = {}
    checked = 0
    for x, y, dx, dy in samples():
        scale = lcm(x.denominator, y.denominator)
        xx, yy = int(x*scale), int(y*scale)
        g = []
        for r, options in enumerate(rows):
            sign = 1 if r < 3 else -1
            # Infinitesimal cell displacement precedes the secondary score.
            best = max((a*scale-i*xx-j*yy, -i*dx-j*dy, b, sign*(a-b))
                       for i, j, a, b in options)
            g.append(sign*best[-1])
        checked += 1
        seen.add(tuple(g))
        psi = bellman(n, edges, 3, d, g)
        if psi is not None:
            signature = []
            for options in rows:
                values = [(a*scale-i*xx-j*yy, -i*dx-j*dy, b) for i,j,a,b in options]
                top = max(values)
                signature.append(tuple(t for t, z in zip(options, values) if z == top))
            viable[tuple(signature)] = [str(x), str(y), dx, dy]
    return dict(lines=len(lines), samples=checked, score_vectors=len(seen)), viable


def lex_exact(edges, d):
    """Resolve the remaining tied faces with a shared strict perturbation (QF_LRA)."""
    import z3

    stats, viable = lex_partition(edges, d)
    n = max(max(e) for e in edges) + 1
    trees = [list(in_trees(n, edges, r)) for r in range(n)]
    stats.update(viable=len(viable), solver=z3.get_version_string(), faces=[])
    for signature, point in viable.items():
        solver = z3.SolverFor("QF_LRA")
        w = [z3.Real(f"w{i}") for i in range(len(edges))]
        g = [z3.Real(f"g{r}") for r in range(n)]
        psi = [z3.Real(f"p{r}") for r in range(n)]
        for r, row in enumerate(trees):
            top = z3.Real(f"top{r}")
            chosen = []
            for t in row:
                slope = tuple(sum(edges[i][1] == v for i in t) for v in (1, 2))
                a = sum(d[i] for i in t if edges[i][0] >= 3)
                if slope + (a, a-score(t, d)) not in signature[r]:
                    continue
                s = z3.Sum([w[i] for i in t])
                flag = z3.Bool(f"take{r}_{len(chosen)}")
                solver.add(z3.If(flag, z3.And(s == top, g[r] == score(t, d)), s <= top-1))
                chosen.append(flag)
            solver.add(z3.PbEq([(flag, 1) for flag in chosen], 1))
        for i, (a, b) in enumerate(edges):
            solver.add(psi[a] - psi[b] <= (1 if a < 3 else -1) * (g[a] + d[i]))
        outcome = solver.check()
        stats["faces"].append(dict(point=point, result=str(outcome)))
        if outcome == z3.sat:
            model = solver.model()
            weights = [model.eval(x, model_completion=True).as_fraction() for x in w]
            return dict(status="sat", **stats, perturbation=list(map(str, weights)))
        if outcome != z3.unsat:
            return dict(status="unknown", **stats)
    return dict(status="refuted", **stats)


def lex_direct(edges, d):
    """Independent QF_LRA formulation without any partition or tie pruning."""
    import z3

    n = max(max(e) for e in edges) + 1
    solver = z3.SolverFor("QF_LRA")
    phi = [z3.Real(f"phi{r}") for r in range(3)]
    psi = [z3.Real(f"psi{r}") for r in range(n)]
    z = [z3.Real(f"z{i}") for i in range(len(edges))]
    solver.add(phi[0] == 0, psi[0] == 0)
    for r in range(n):
        a0, b0, z0 = z3.Reals(f"a{r} b{r} top{r}")
        winners = []
        for t in in_trees(n, edges, r):
            a = z3.Sum([d[i]-phi[edges[i][1]] for i in t if edges[i][0] >= 3])
            b = -sum(d[i] for i in t if edges[i][0] < 3)
            w = z3.Sum([z[i] for i in t])
            # The common strict exposing normal z is independent of phi.
            # The winning tree must also attain the lexicographic upper bound.
            solver.add(z3.Or(a < a0, z3.And(a == a0, b <= b0)))
            chosen = w == z0
            winners.append(chosen)
            solver.add(w <= z0, z3.Implies(chosen, z3.And(a == a0, b == b0)))
            for i, (u, v) in enumerate(edges):
                if u == r:
                    rhs = ((u < 3)-(v < 3)) * (sum(d[j] for j in t)+d[i])
                    solver.add(z3.Implies(chosen, psi[u]-psi[v] <= rhs))
        # At least one and at most one winner per root, using a linear OR chain.
        some = z3.BoolVal(False)
        for i, chosen in enumerate(winners):
            flag = z3.Bool(f"seen_{r}_{i}")
            solver.add(z3.Not(z3.And(some, chosen)), flag == z3.Or(some, chosen))
            some = flag
        solver.add(some)
    return str(solver.check())


def resolve(output):
    """Resolve L=3 failures without overwriting the original search log."""
    results = []
    with (output / "bipartite.jsonl").open() as source:
        for index, line in enumerate(source, 1):
            rec = json.loads(line)
            if rec["left"] != 3 or rec["lex"]["status"] != "unknown":
                continue
            edges, d = rec["edges"], rec["d"]
            if not connected(3+rec["right"], edges) or any((a < 3) == (b < 3) for a, b in edges):
                raise ValueError("expected a strongly connected pure bipartite graph")
            exact = lex_exact(edges, d)
            direct = lex_direct(edges, d)
            if exact["status"] == "refuted" and direct == "unsat":
                status = "refuted"
            elif exact["status"] == "sat" and direct == "sat":
                status = "sat"
            else:
                status = "unknown"
            results.append(dict(line=index, status=status, partition=exact, direct=direct, case=rec))
            print(index, exact["status"], direct, flush=True)
    (output / "lex_exact.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
