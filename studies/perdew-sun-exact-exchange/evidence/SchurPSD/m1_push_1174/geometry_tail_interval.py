"""Check an explicit rational point in the zero branch of the geometry constraint."""

import argparse
from bisect import bisect
from fractions import Fraction
import json
from pathlib import Path

from mpmath import iv


def interval(value):
    value = Fraction(value)
    return iv.mpf(value.numerator)/value.denominator


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("candidate", type=Path)
    p.add_argument("--theta", type=Fraction, default=Fraction(1, 10**7))
    p.add_argument("--u", type=Fraction, default=Fraction(240000))
    a = p.parse_args()
    iv.dps = 45
    data = json.loads(a.candidate.read_text())
    block = next(b for b in data["blocks"] if b["kind"] == "geometry")
    if set(block["orders"]) != {1} or a.u <= max(data["knots"]):
        raise ValueError("This witness expects an order-one block and u beyond support.")
    r = a.u*a.theta
    t = interval(a.theta)
    rr = interval(r)
    total = iv.mpf(0)
    widths = list(map(interval, block["widths"]))
    factors = [list(map(interval, row)) for row in block["factors"]]
    for i, v in enumerate(widths):
        for j, w in enumerate(widths):
            coefficient = sum(row[i]*row[j] for row in factors)
            rate = 2*v*w/(v*v+(w*t)**2)
            x = rate*v*w*rr**2/2
            total += 2*interval(a.u)*coefficient*rate**2*iv.sqrt(rate)*(1-x/3)*iv.exp(-x/2)
    knots = [Fraction(x) for x in data["knots"]]
    heights = list(map(interval, data["h"]))
    if r < knots[-1]:
        j = bisect(knots,r)-1
        total -= heights[j]+(heights[j+1]-heights[j])*interval((r-knots[j])/(knots[j+1]-knots[j]))
    print(f"theta={a.theta}, u={a.u}, theta*u={r}")
    print(f"geometry zero-branch residual divided by theta^6 is in {total}")
    if total.a <= 0:
        raise SystemExit("This point does not establish a positive residual.")


if __name__ == "__main__":
    main()
