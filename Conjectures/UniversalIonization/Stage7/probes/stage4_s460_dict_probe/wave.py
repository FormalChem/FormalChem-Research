"""Offline arithmetic replay of FourChannel.checkWaveCert. No Lean files are emitted."""
from fractions import Fraction as F
from functools import cache
import json
import math
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1]
sys.path.insert(0, str(BASE / "scripts"))
from emit_cert_s445 import (GRID, FAST_RATE, INCREMENT, WEIGHT_SCALE, bernstein_positive,
                            enclosure, phase, scaled_weight, SCALE as S)

HALF_PI = F(157079632679489661923, 10**20)
PI_ERROR = F(1, 10**20)
STEP_ERROR = F(1, 10**9)
DIGIT = 1 << 42


def component_error(r, arg, v):
    if max(abs(r), abs(arg)) > 2**18:
        raise ValueError("outside rationalBounds halving range")
    a,b = enclosure(False, -r)
    c,d = enclosure(True, arg)
    return F(abs(v*S-a*c), S*S) + F(b-a+d-c, S)


@cache
def rotations(rate, frequency):
    codes = []
    for h in range(6):
        delta = F(3*2**h, GRID)
        x,y = phase(rate, frequency, delta)
        r, f = rate*delta, frequency*delta
        error = component_error(r, f, x) + component_error(r, HALF_PI-f, y) + PI_ERROR
        if x*x+y*y > S*S or error > STEP_ERROR:
            raise ValueError(("goodRotation", rate, frequency, h, error))
        codes.append((x,y))
    return codes


def entries(s, k, terms):
    if not (3 <= s <= 5 and 0 < k < 1):
        raise ValueError("exponent or kappa")
    half = F(1,2)
    waves = [(0,2*s,0,half), (0,2*(s-1),0,-k/2)]
    for l in (1,2,3):
        waves += [(l,2*l,0,half), (l,2*s+2*l,0,half)]
    for l, rate, freq, coeff in terms:
        r, f, c = F(rate), F(freq), F(coeff)
        if not 0 <= l < 4 or min(r,f,c) < 0:
            raise ValueError("invalid dictionary")
        waves.append((l,r+s-1,f,-c))
    return waves


def path(s, k, terms, baseline=None):
    waves = entries(s, k, terms)
    total = sum(abs(c) for _,_,_,c in waves)
    tail = (1-k)/2-total/400
    if tail < 0 or min(r for _,r,_,_ in waves) < 2:
        raise ValueError("tailCheck")
    weights = [scaled_weight(c) for _,_,_,c in waves]
    codes = [rotations(r,f) for _,r,f,_ in waves]
    curvature = [F(0), F(0)]
    for _,r,f,c in waves:
        curvature[int(r >= FAST_RATE)] += abs(c)*(r+abs(f))**2

    @cache
    def row(i):
        u = F(3*i, GRID)
        values = [phase(r, f, u) for _,r,f,_ in waves]
        sums = [0]*4
        for (x,y), (l,_,_,_), w in zip(values, waves, weights, strict=True):
            if not (0 <= x+S < DIGIT and 0 <= y+S < DIGIT):
                raise ValueError("packed digit overflow")
            sums[l] += w*x
        a,b,c,d = sums
        return values, (3*a-3*b+3*c-3*d, 3*a-b-3*c+9*d, 3*a+b-3*c-9*d, 3*a+3*b+3*c+3*d)

    steps = []
    stack = [(0, GRID)]
    furthest = 0
    worst = 0
    while stack:
        a,b = stack.pop()
        width = b-a
        if width <= 32:
            u = F(3*a, GRID)
            bound = sum(w*F(enclosure(False, -r*u)[1], S)
                        for r,w in zip((2, FAST_RATE), curvature, strict=True))
            penalty = bound*F(3*width, GRID)**2/8
            def endpoint(i, n):
                target = 3*WEIGHT_SCALE*S*(penalty+n*INCREMENT*total-(1-k)/2)
                return bernstein_positive(row(i)[1], math.ceil(target), 16)
            if endpoint(a, len(steps)) and endpoint(b, len(steps)+1):
                h = width.bit_length()-1
                if a != furthest or width != 1 << h:
                    raise ValueError("discontinuous path")
                for (x,y), (z,t), code in zip(row(a)[0], row(b)[0], codes, strict=True):
                    p,q = code[h]
                    worst = max(worst, abs(z*S-(x*p-y*q))+abs(t*S-(x*q+y*p)))
                if worst > 6*S:
                    raise ValueError("stepsOK")
                if baseline is not None:
                    packed = tuple(sum((v[j]+S) << (42*i) for i,v in enumerate(row(b)[0]))
                                   for j in (0,1))
                    if (h, *packed) != baseline[len(steps)]:
                        raise ValueError("baseline packed row mismatch")
                steps.append(h)
                furthest = b
                continue
        if width == 1:
            row.cache_clear()
            return dict(pass_wave=False, first_failed_grid_index=a, steps_before_failure=len(steps))
        m = (a+b)//2
        stack.extend([(m,b), (a,m)])
    row.cache_clear()
    if furthest != GRID or (baseline is not None and len(steps) != len(baseline)):
        raise ValueError("path length")
    return dict(pass_wave=True, kappa=str(k), kappa_decimal=float(k), slope=str(1/k),
                slope_decimal=float(1/k), dictionary_terms=len(terms), wave_terms=len(waves),
                mixed_damped_cosines=sum(F(r)>0 and F(f)>0 for l,r,f,c in terms),
                steps=len(steps), grid_end=3, jump_indices="".join(map(str,steps)),
                tail_slack=str(tail), abs_weight=str(total), curvature=list(map(str,curvature)),
                rotations_checked=6*len(waves), transitions_checked=len(steps)*len(waves),
                maximum_transition_l1=worst, transition_limit=6*S, endpoints_checked=2*len(steps))


def replay_baseline():
    source = json.loads((HERE.parent/"universal_break_1052/channel_4_4.45.json").read_text())
    terms = [(l, v if t=="exp" else 0, v if t=="cos" else 0, w) for l,t,v,w in source["terms"]]
    rows, counts = [], []
    for part in range(1,5):
        src = (BASE/f"lean/W4Ionization/Universal/CertS445Part{part}.lean").read_text()
        parsed = re.findall(r"^    \((\d), ⟨(0x[0-9a-f]+), (0x[0-9a-f]+)⟩\)", src, re.M)
        counts.append(len(parsed))
        rows.extend((int(h),int(x,16),int(y,16)) for h,x,y in parsed)
    data = path(F(source["s"]), F(source["kappa"]), terms, rows)
    data.update(shard_steps=counts, matching_packed_rows=len(rows))
    return data
