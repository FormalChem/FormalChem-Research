"""Propose quintic lower bounds for the D128 profile leaves.

Inputs come from the kernel-checked grid modules and the integer partition.
The linear programs only propose coefficients. Selection uses integer Bernstein
restriction, the exact subdivision floors and the integer profile comparison.
These diagnostics are separate from the Lean proof. Each output row gives the
root index, four box endpoints and two tuples (left, right, c0, ..., c5) in
plus, minus order. Endpoints have denominator U, controls have denominator V.
"""
import argparse
from bisect import bisect_right
from collections import Counter
from dataclasses import dataclass
from math import comb
import os
from pathlib import Path
import re
import subprocess
import tempfile
import warnings

for variable in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[variable] = "1"
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

import verify

Q, B, U, V = 2**40, 2**44, 10**9, 10**36
CORE = verify.HERE / "Core"
PARTITION = (CORE / "PartitionD128.lean").read_text()
GRID = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),(\d+)\)", PARTITION)]
PIECES = [list(map(int, re.findall(r"\d+", line))) for line in
          (CORE / "ParamsD128.lean").read_text().split("def pieces :")[1].split("]")[0].splitlines()
          if "⟨" in line]
NODES = [p[0] for p in PIECES]


def export_grid(objects, tmp):
    # Only serialize imported integer values here.
    source = tmp / "GridData.lean"
    source.write_text("""import Stage8Universal.Core.GridValues
open Stage8Universal.D128
set_option maxHeartbeats 0
#eval show IO Unit from do
  let out ← IO.FS.Handle.mk "coefficients" .write
  for xs in Basis.gridValues do
    for row in xs do
      for x in row do
        let mut bytes := ByteArray.empty
        for i in [:488] do
          bytes := bytes.push (x >>> (8*i)).toUInt8
        out.write bytes
""")
    env = dict(os.environ, LEAN_PATH=str(objects), LEAN_NUM_THREADS="1",
               PATH=str(Path.home() / ".elan/bin") + os.pathsep + os.environ["PATH"])
    version = subprocess.check_output(["lean", "--version"], cwd=verify.HERE, env=env, text=True)
    if "version " + verify.VERSION + "," not in version:
        raise RuntimeError(version)
    subprocess.run(["lean", *verify.FLAGS, source], env=env, cwd=tmp, check=True)
    words = np.fromfile(tmp / "coefficients", dtype="<u8").reshape(1200, 61, 61)
    return (words ^ np.uint64(2**63)).view("<i8")


def linear(a, left, right, denom, add_left=0, add_right=0):
    n = a.shape[0]
    out = np.zeros((n+1, a.shape[1]), dtype=object)
    for i in range(n):
        out[i] += (n-i) * (a[i]*left + add_left)
        out[i+1] += (i+1) * (a[i]*right + add_right)
    return out // (n*denom)


def base(g, box, inv):
    r, t, u, v = box
    a = linear(-g.astype(object)-B-220, Q-r, Q-t, Q)
    a = linear(a, Q+r, Q+t, Q)
    lo, hi = (u, v) if inv else (Q, Q)
    a = linear(a.T, 3*lo, 3*hi, 3*Q, 2*B*(Q if inv else u), 2*B*(Q if inv else v)).T
    if a.min() < -(2**62) or a.max() >= 2**62:
        raise ArithmeticError("Coefficient outside packed range")
    return a.astype(np.int64)


def split(a):
    # The input range makes each sum fit signed 64-bit arithmetic.
    left, right = np.empty_like(a), np.empty_like(a)
    for i in range(len(a)):
        left[i], right[-1-i] = a[0], a[-1]
        a = (a[1:]+a[:-1]) >> 1
    return left, right


def lift(n, d):
    return np.array([[comb(i, j)*comb(n-i, d-j) for j in range(d+1)]
                     for i in range(n+1)], dtype=object)


LIFT_X = lift(62, 10)
LIFT_Y = [lift(69, 8), lift(61, 9)]


def restriction(l, r, a, b):
    # A degree-five Bernstein row on [l,r], restricted to [a,b].
    return [[sum(comb(i, j)*comb(5-i, k-j)*(b-l)**j*(r-b)**(i-j)*
                 (a-l)**(k-j)*(r-a)**(5-i-k+j)
                 for j in range(max(0, k+i-5), min(i, k)+1))
             for k in range(6)] for i in range(6)]


@dataclass
class Envelope:
    l: int
    r: int
    rows: list
    rhs: list
    original: list | None

    def normalized(self):
        scale = max(self.rhs)
        return (np.array(self.rows, dtype=float) / float((self.r-self.l)**5),
                np.array(self.rhs, dtype=float) / scale, scale)

    def lower(self, coeff):
        # Lower every control by the largest positive integer residual.
        den = (self.r-self.l)**5
        gap = max((sum(x*y for x, y in zip(row, coeff))+den-1)//den-bound
                  for row, bound in zip(self.rows, self.rhs))
        return [x-max(gap, 0) for x in coeff]

    def propose(self):
        if self.original is not None:
            return self.original
        mat, rhs, scale = self.normalized()
        solution = lp([-1.]*6, mat, rhs, 100)
        if solution is None:
            return [min(self.rhs)]*6
        return self.lower([int(x*scale) for x in solution])


def make_envelope(box, inv, plus):
    r, t, u, v = box
    x, y = (Q+r, Q+t) if plus else (Q-t, Q-r)
    if inv:
        lo, hi = x*u*U//Q**2, (y*v*U-1)//Q**2+1
    else:
        lo, hi = x*U//v, (y*U-1)//u+1
    start = min(len(PIECES)-1, bisect_right(NODES, lo))
    stop = min(len(PIECES)-1, bisect_right(NODES, hi-1))
    if start == stop:
        lo, hi = NODES[start-1] if start else 0, NODES[start]
    rows, rhs = [], []
    for i in range(start, stop+1):
        l = NODES[i-1] if i else 0
        r, *values = PIECES[i]
        a, b = max(l, lo), min(r, hi)
        rows.extend(restriction(lo, hi, a, b))
        for row in restriction(l, r, a, b):
            rhs.append(sum(s*v for s, v in zip(row, values))//(r-l)**5)
    return Envelope(lo, hi, rows, rhs, PIECES[start][1:] if start == stop else None)


def lp(obj, mat, rhs, bound):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "Unrecognized options.*threads.*", OptimizeWarning)
        res = linprog(obj, A_ub=mat, b_ub=rhs, bounds=[(-bound, bound)]*len(obj),
                      method="highs-ds", options=dict(threads=1, dual_feasibility_tolerance=1e-9,
                                                      primal_feasibility_tolerance=1e-9))
    return res.x if res.success else None


def factor(a, x, y, axis):
    if axis:
        return factor(a.T, x, y, False).T
    out = np.zeros((a.shape[0]+1, a.shape[1]), dtype=object)
    out[:-1] += a*x
    out[1:] += a*y
    return out


def bilinear(a, weights):
    out = np.zeros((len(a)+1, a.shape[1]+1), dtype=object)
    for i in range(2):
        for j in range(2):
            out[i:i+len(a), j:j+a.shape[1]] += a*weights[i][j]
    return out


def homogeneous(box, inv, plus, env, controls):
    r, t, u, v = box
    radial = (Q+r, Q+t) if plus else (Q-r, Q-t)
    other = (Q-r, Q-t) if plus else (Q+r, Q+t)
    num = [[U*a*(s if inv else 1) for s in (u, v)] for a in radial]
    den = [[Q**2 if inv else u, Q**2 if inv else v]]*2
    low = [[x-env.l*y for x, y in zip(a, b)] for a, b in zip(num, den)]
    high = [[env.r*y-x for x, y in zip(a, b)] for a, b in zip(num, den)]
    level = [np.array([[c]], dtype=object) for c in controls]
    while len(level) > 1:
        level = [bilinear(a, high)+bilinear(b, low) for a, b in zip(level, level[1:])]
    a = factor(level[0], *radial, False)
    for _ in range(4):
        a = factor(a, *other, False)
    for _ in range(4 if inv else 3):
        a = factor(a, u if inv else 1, v if inv else 1, True)
    divisor = 2*V*(Q**19 if inv else Q**2*v**8)*(env.r-env.l)**5
    return a*B, divisor


def joint(box, inv, envs, line):
    # Maximize the smallest coefficient margin across the whole leaf.
    cons, rhs, scales, maps = [], [], [], []
    d = 9 if inv else 8
    for plus, env in zip((True, False), envs):
        mat, val, scale = env.normalized()
        zero = np.zeros_like(mat)
        cons.append(np.hstack((mat, zero) if plus else (zero, mat)))
        rhs.append(val)
        scales.append(scale)
        for k in range(6):
            a, den = homogeneous(box, inv, plus, env, [scale*int(i == k) for i in range(6)])
            h = np.array([[x/(den*comb(10, i)*comb(d, j)) for j, x in enumerate(row)]
                          for i, row in enumerate(a)])
            maps.append(LIFT_X.astype(float) @ h @ LIFT_Y[inv].astype(float).T /
                        (comb(62, 10)*comb(line.shape[1]-1, d)))
    maps = np.array(maps).reshape(12, -1).T
    scale = max(abs(line).max(), abs(maps).max())
    mat = np.vstack((*cons, -maps/scale))
    target = np.zeros((len(mat), 1))
    target[-line.size:] = 1
    sol = lp([0.]*12+[-1.], np.hstack((mat, target)),
             np.concatenate((*rhs, line.ravel()/scale)), 1000)
    if sol is None:
        return None
    return [env.lower([int(t*s) for t in sol[j:j+6]])
            for env, s, j in zip(envs, scales, (0, 6))]

def candidate(box, inv, a):
    line = a.T.astype(object)
    if not inv:
        for _ in range(8):
            line = linear(line, box[2], box[3], box[3])
    line = line.T
    d = 9 if inv else 8
    weights = np.array([[comb(10, i)*comb(d, j) for j in range(d+1)]
                        for i in range(11)], dtype=object)
    weighted = line * comb(len(line.T)-1, d)
    envs = [make_envelope(box, inv, sign) for sign in (True, False)]
    for mode in ("separate", "constant", "joint"):
        if mode == "separate":
            controls = [e.propose() for e in envs]
        elif mode == "constant":
            controls = [[min(e.rhs)]*6 for e in envs]
        else:
            controls = joint(box, inv, envs, line.astype(float))
            if controls is None:
                continue
        (p, dp), (m, dm) = [homogeneous(box, inv, sign, env, cs)
                            for sign, env, cs in zip((True, False), envs, controls)]
        h = (p*dm + m*dp) // (dp*dm*weights)
        reduced = (LIFT_X @ h) // comb(62, 10)
        margin = (weighted + reduced @ LIFT_Y[inv].T).min()
        if margin >= 0:
            return mode, envs, controls
    raise ArithmeticError(f"no witness for {box}, reciprocal={inv}")


def propose(grids, out):
    stats = Counter()
    for idx, row in enumerate(l for l in PARTITION.splitlines() if l.startswith("  (.")):
        if ".profile" not in row:
            continue
        it = iter(re.findall(r"\.(?:leaf \.(\w+)|fork (true|false))", row))
        inv = idx % 50 >= 25
        root = (*GRID[idx//50], *GRID[24+idx%25])

        def visit(b, a):
            method, axis = next(it)
            if method:
                if method == "profile":
                    mode, envs, controls = candidate(b, inv, a)
                    stats[(inv, mode)] += 1
                    if out:
                        print(idx, *b, *(n for env, cs in zip(envs, controls)
                                               for n in (env.l, env.r, *cs)), file=out)
                return
            r, t, u, v = b
            if axis == "true":
                left, right = split(a.T)
                visit((r, t, u, (u+v)//2), left.T)
                visit((r, t, (u+v)//2, v), right.T)
            else:
                left, right = split(a)
                visit((r, (r+t)//2, u, v), left)
                visit(((r+t)//2, t, u, v), right)

        visit(root, base(grids[idx], root, inv))
    print(f"proposed={sum(stats.values())} direct={sum(v for k,v in stats.items() if not k[0])}"
          f" reciprocal={sum(v for k,v in stats.items() if k[0])}")
    for (inv, method), count in sorted(stats.items()):
        print(f"reciprocal={inv} method={method} leaves={count}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--objects", type=Path, help="Reuse a Lean build containing Core.GridValues")
    parser.add_argument("-j", type=int, default=16, choices=range(1, 33))
    parser.add_argument("--output", type=Path, help="Write one integer witness per profile leaf")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=verify.HERE, prefix=".profiles-") as d:
        tmp = Path(d)
        if args.objects:
            objects = args.objects.resolve(strict=True)
        else:
            common = subprocess.check_output(
                ["git", "rev-parse", "--path-format=absolute", "--git-common-dir"],
                cwd=verify.ROOT, text=True).strip()
            env = verify.environment(tmp, Path(common).parent / ".lake/packages")
            files = verify.dependencies(verify.sources(), ["Stage8Universal.Core.GridValues"])
            verify.scan(files)
            verify.build(tmp, env, files, args.j)
            objects = tmp
        grids = export_grid(objects, tmp)
        if args.output:
            with args.output.open("x") as out:
                propose(grids, out)
        else:
            propose(grids, None)


if __name__ == "__main__":
    main()
