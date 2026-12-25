"""Shared radius data for compact octamer cells (v4 module form)."""
from functools import lru_cache
from math import factorial

from projection_data import Range
from v4_common import FULL, UNIT, module_source

DEN = 32 * UNIT
NORM = (362880 * DEN ** 9) ** 32


@lru_cache(maxsize=8192)
def exp_pair(r):
    x = 3 * (UNIT - r)
    p = sum(362880 // factorial(i) * DEN ** (9 - i) * x ** i for i in range(9))
    err = 2 * abs(x) ** 9
    return max(0, p - err) ** 32 * UNIT // NORM, (p + err) ** 32 * UNIT // NORM + 1


def segment(name, i, j):
    b, m = Range(i, j), Range((i + j) // 2)
    u = Range(exp_pair(j)[0], exp_pair(i)[1])
    v = Range(*exp_pair(m.lo))
    one, two = Range(UNIT), Range(2 * UNIT)
    z = v * (v - one) * m.inv()
    g = u * (u - one) * b.inv()
    du = Range(-3 * UNIT) * u
    sq = (v - one) * (v - one)
    samples = [Range(max(0, sq.lo), sq.hi) - one, m * m, z, du * (u + v - two), b + m,
               b * b + m * m, g, (du * (u + v - one) - z) * b.inv(), g + z, b - m]
    rec = ",".join(f"⟨{s.lo},{s.hi}⟩" for s in samples)
    return f"def {name} : QuadSegment := ⟨⟨{i},{j}⟩,⟨{rec}⟩,by decide +kernel,by rfl⟩\n"


def sample_source(samples):
    body = "namespace Morse8\nset_option maxHeartbeats 2000000\nset_option maxRecDepth 16384\n\n" + \
        "".join(segment(name, i, j) for (i, j), name in samples.items()) + "\nend Morse8\n"
    return module_source([FULL + "SharedCurve"], body)
