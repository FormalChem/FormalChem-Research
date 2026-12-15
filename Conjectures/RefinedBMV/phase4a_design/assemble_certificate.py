from fractions import Fraction
from functools import cache
from pathlib import Path
import json
import sys

from check_certificate import uncovered
from finite_form import interior_square
from interior_taylor import axis_bound
from search_cutoffs import SCALE, fixed_assignment
from taylor_certificate import axis_labels, ceil_div


def main():
    base, scan, output = map(Path,sys.argv[1:])
    record=next(iter(json.loads(base.read_text()).values()))
    result=json.loads(scan.read_text())
    k0,l0,_=result["chosen"]
    n,a,b=(record[k] for k in ("N0","A","B"))
    poly=interior_square()
    anchors,_,old_charges,assignment=fixed_assignment(poly,n,a,b,record["K0"],record["L0"])
    assert max(old_charges)==record["rectangle"]["maximum_charge_numerator"]
    edge=Fraction(1,n)

    @cache
    def rounded(order,shift,pos,neg):
        value=axis_bound(order,edge,shift,pos,neg)
        assert value is not None
        return ceil_div(SCALE*value.numerator,value.denominator)

    charges=[0]*len(anchors)
    for key,i in assignment.items():
        anchor,weight=anchors[i]
        u,v,e=axis_labels(key)
        s,t,_=axis_labels(anchor)
        ratio=-poly[key]*edge**e/weight
        charges[i]+=ceil_div(ratio.numerator*rounded(k0,a,s,u)*rounded(l0,b,t,v),
                             ratio.denominator*SCALE)
    assert max(charges) < SCALE
    rect={"start_indices":[k0,l0],"anchors":len(anchors),"negative_terms":len(assignment),
          "maximum_charge_numerator":max(charges),"maximum_charge_denominator":SCALE,
          "anchor_charges":[{"monomial":key,"charge_numerator":charge}
                            for (key,_),charge in zip(anchors,charges)],
          "anchor_assignment_hex":"".join(f"{assignment[key]:x}" for key in sorted(assignment)),
          "assignment_order":"lexicographically sorted negative monomial exponent tuples"}

    beta={int(k):v for k,v in record["beta_strip"].items() if int(k)<k0}
    gap={int(k):v for k,v in record["q_strip"].items() if int(k)<l0}
    assert set(beta)==set(range(18,k0)) and set(gap)==set(range(5,l0))
    rows=uncovered(k0,l0,beta,gap)
    assert rows=={int(k):v for k,v in record["box_rows"].items()}
    ladd=record["box_ladder"]
    assert record["all_n_proved"] and not ladd[-1]["unresolved"]
    assert sum(p["passed"] for p in ladd)==sum(map(len,rows.values()))
    low_profiles={}
    for name,tails in (("beta_strip",beta),("q_strip",gap)):
        low_data=record["strip_probe_degree16_bits96"][name]
        capped={k:v for _,part,_ in low_data for k,v in part if k in tails and v[0]<=tails[k][0]}
        low_profiles[name]={"degree":16,"bits":96,"rows":capped,"count":len(capped)}
    record.update(K0=k0,L0=l0,rectangle=rect,beta_strip=beta,q_strip=gap,
                  remaining_finite_degrees=[],stripe_profiles=low_profiles,
                  max_box_indices=[max(rows),max(map(max,rows.values()))],
                  all_n_proved=True)
    record.pop("strip_probe_degree16_bits96")
    record.pop("box_unresolved")
    output.write_text(json.dumps(record,separators=(",",":"))+"\n")
    print("exact configuration",n,a,b,k0,l0,"rectangle",rect["maximum_charge_numerator"],
          "/",rect["maximum_charge_denominator"],"box",sum(map(len,rows.values())),
          "max indices",record["max_box_indices"],"strips",len(beta),len(gap),
          "low degree strips",[(k,v["count"]) for k,v in low_profiles.items()],flush=True)


if __name__=="__main__":
    main()
