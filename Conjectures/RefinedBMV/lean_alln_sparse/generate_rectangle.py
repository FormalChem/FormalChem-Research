"""Expand the canonical assignment into deduplicated axis witnesses and exact budgets."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import perm
import json

from generate_terms import HERE, BASE, interior_square
from taylor_certificate import axis_labels, ceil_div

SCALE = 2**96


@cache
def witness(order, shift, positive, negative):
    m, u, d = positive
    p, v, t = negative
    h = Q(shift) + Q(m, 3)
    lo = h-Q(u+d,22)
    assert lo > 0 and Q(shift)+Q(p,3)-Q(v+t,22) > 0 and max(d,t) <= order
    gap = Q(m-p,3) + Q(min(0,v-u-max(d-t,0)),22)
    candidates = []
    if gap >= 0:
        rho = 1-gap/h
        if t <= d or rho*(order-d+1) <= order-t+1:
            f = h**(d-t)/perm(order-t,d-t) if t <= d else Q(perm(order-d,t-d))/lo**(t-d)
            candidates.append((f*rho**(order-max(t,d)), False))
    g = Q(m-p,3) + Q(min(0,v-u),22)
    if t <= d and g >= 0:
        candidates.append(((Q(1,22)+h/(order-d+1))**(d-t)*(1-g/h)**(order-t), True))
    val, raised = min(candidates)
    return raised, ceil_div(SCALE*val.numerator, val.denominator)


def main():
    rect = json.loads((BASE/"phase4a_design/certificate_tight_strips.json").read_text())["rectangle"]
    raw = interior_square()
    negatives = sorted(k for k,c in raw.items() if c < 0)
    allocations = [int(c, 16) for c in rect["anchor_assignment_hex"]]
    assert len(allocations) == len(negatives) == rect["negative_terms"]
    anchors = [tuple(a["monomial"]) for a in rect["anchor_charges"]]
    bounds = {}
    totals = [0] * len(anchors)
    rows = []
    for key, anchor_id in zip(negatives, allocations, strict=True):
        b, q, e = axis_labels(key)
        anchor = anchors[anchor_id]
        pb, pq, power = axis_labels(anchor)
        assert power == 0 and raw[anchor] > 0
        ids, ratios = [], []
        for entry in [(392,20,pb,b),(53,4,pq,q)]:
            if entry not in bounds:
                bounds[entry] = (len(bounds),*witness(*entry))
            index, _, ratio = bounds[entry]
            ids.append(index)
            ratios.append(ratio)
        cost = -raw[key] * ratios[0] * ratios[1] / (22**e * raw[anchor] * SCALE)
        upper = ceil_div(cost.numerator, cost.denominator)
        totals[anchor_id] += upper
        rows.append((key, anchor_id, *ids, upper))
    assert totals == [a["charge_numerator"] for a in rect["anchor_charges"]]
    assert max(totals) == rect["maximum_charge_numerator"] < SCALE
    print("exact rectangle:",len(rows),"negative monomials,",len(bounds),"distinct axis comparisons,",len(anchors),"anchors")
    print("maximum charge:", max(totals),"/",SCALE, flush=True)
    folder=HERE/".olean_sparse"
    folder.mkdir(exist_ok=True)
    (folder/"rectangle_witnesses.json").write_text(json.dumps(dict(
        axes=[(k,v) for k,v in bounds.items()], allocations=rows, anchors=anchors, charges=totals),
        separators=(",",":"))+"\n")


if __name__ == "__main__":
    main()
