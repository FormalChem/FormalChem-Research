from collections import defaultdict
from fractions import Fraction
from math import comb, lcm
from pathlib import Path
import json

from finite_form import interior_square
from taylor_certificate import q_chart


def main():
    p=interior_square()
    q=q_chart(p)
    records={}
    for reverse, poly, anchor, start, end, shifts in [
        (False,q,(0,0,6),18,400,range(7,22)),
        (True,p,(-2,0,8),5,160,range(4,7)),
    ]:
        leader=defaultdict(Fraction)
        for (m,r,u,v,_,y,z,e),c in poly.items():
            axis=(r,v,z) if reverse else (m,u,y)
            sym=(m,u,y) if reverse else (r,v,z)
            if sym==anchor:
                leader[(*axis,e)]+=c
        for shift in shifts:
            result={}
            for n in [22,26,32,44,88,0]:
                rates=defaultdict(Fraction)
                if n:
                    for (m,u,h,e),c in leader.items():
                        for i in range(h+1):
                            rates[n*(3*shift+m)-3*(u+i)]+=c*Fraction(n)**(h-e)*(-1)**i*comb(h,i)
                    den=lcm(*(c.denominator for c in rates.values()))
                    terms={r:int(c*den)*r**start for r,c in rates.items() if c}
                    failed=[]
                    for k in range(start,end):
                        if sum(terms.values())<=0:
                            failed.append(k)
                        terms={r:c*r for r,c in terms.items()}
                else:
                    failed=[k for k in range(start,end) if sum(
                        c*(3*shift+m)**(k-h)*3**h
                        * __import__("math").perm(k,h)
                        for (m,u,h,e),c in leader.items() if e==0 and k>=h) <= 0]
                result[n]=failed
            records[f"{'q' if reverse else 'beta'} {shift}"]=result
            print(reverse,shift,{n:(len(ks),ks[:12]) for n,ks in result.items()},flush=True)
    Path(__file__).with_name("strip_leaders_exact.json").write_text(json.dumps(records,separators=(",",":"))+"\n")


if __name__=="__main__":
    main()
