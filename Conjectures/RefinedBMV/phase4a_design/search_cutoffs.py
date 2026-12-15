from collections import defaultdict
from fractions import Fraction
from functools import cache
from math import lcm
from pathlib import Path
import argparse
import json

from flint import fmpz_mat
from finite_form import interior_square
from interior_taylor import axis_bound
from taylor_certificate import axis_labels, ceil_div
from check_certificate import uncovered

SCALE=2**96


def fixed_assignment(poly, n, a, b, k0, l0):
    edge=Fraction(1,n)
    anchors=[(t,c) for t,c in sorted(poly.items()) if t[:2]==(-2,0) and t[-1]==0 and c>0]

    @cache
    def rounded(order,shift,pos,neg):
        v=axis_bound(order,edge,shift,pos,neg)
        return None if v is None else ceil_div(v.numerator*SCALE,v.denominator)

    assignments=[]
    anchor_terms=[[] for _ in anchors]
    for key,c in poly.items():
        if c>=0:
            continue
        u,v,e=axis_labels(key)
        costs=[]
        for i,(anchor,d) in enumerate(anchors):
            ax,ay,_=axis_labels(anchor)
            x=rounded(k0,a,ax,u)
            y=rounded(l0,b,ay,v)
            if x is None or y is None:
                continue
            w=-c*edge**e/d
            cost=ceil_div(w.numerator*x*y,w.denominator*SCALE)
            costs.append((cost,i,w,u,v))
        assert costs
        costs.sort(key=lambda pair:pair[:2])
        assignments.append((key,costs))
    charges=[0]*len(anchors)
    chosen={}
    for key,costs in sorted(assignments,key=lambda pair:pair[1][0][0],reverse=True):
        cost,i,w,u,v=min(costs,key=lambda p:(charges[p[1]]+p[0],*p[:2]))
        anchor_terms[i].append((u,v,w))
        charges[i]+=cost
        chosen[key]=i
    return anchors,anchor_terms,charges,chosen


def search(record, low_k, low_l):
    n,a,b,k0,l0=(record[k] for k in ("N0","A","B","K0","L0"))
    edge=Fraction(1,n)
    poly=interior_square()
    anchors=[(t,c) for t,c in sorted(poly.items()) if t[:2]==(-2,0) and t[-1]==0 and c>0]

    @cache
    def rounded(order,shift,pos,neg):
        v=axis_bound(order,edge,shift,pos,neg)
        return None if v is None else ceil_div(v.numerator*SCALE,v.denominator)

    anchors,anchor_terms,charges,_=fixed_assignment(poly,n,a,b,k0,l0)
    assert max(charges)==record["rectangle"]["maximum_charge_numerator"]
    print("fixed assignments",list(map(len,anchor_terms)),flush=True)
    ks=list(range(low_k,k0+1))
    ls=list(range(low_l,l0+1))
    upper=[[0]*len(ls) for _ in ks]
    charges2=[]
    valid_ks,valid_ls=set(range(len(ks))),set(range(len(ls)))
    for (anchor,_),terms in zip(anchors,anchor_terms):
        if not terms:
            charges2.append(None)
            continue
        ax,ay,_=axis_labels(anchor)
        beta=sorted({u for u,v,w in terms})
        gap=sorted({v for u,v,w in terms})
        block=defaultdict(Fraction)
        for u,v,w in terms:
            block[u,v]+=w
        den=lcm(*(val.denominator for val in block.values()))
        mat=fmpz_mat([[int(block[u,v]*den) for v in gap] for u in beta])
        ua=[[rounded(k,a,ax,u) for u in beta] for k in ks]
        va=[[rounded(l,b,ay,v) for l in ls] for v in gap]
        valid_ks.intersection_update(i for i,row in enumerate(ua) if all(x is not None for x in row))
        valid_ls.intersection_update(i for i,col in enumerate(zip(*va)) if all(x is not None for x in col))
        mat=fmpz_mat([[x or 0 for x in row] for row in ua])*mat*fmpz_mat([[x or 0 for x in row] for row in va])
        for i in range(len(ks)):
            for j in range(len(ls)):
                cap=ceil_div(int(mat[i,j]),den*SCALE)+len(terms)
                upper[i][j]=max(cap,upper[i][j])
        charges2.append((mat,den*SCALE,len(terms)))
    base_beta={int(k):v for k,v in record["beta_strip"].items()}
    base_gap={int(k):v for k,v in record["q_strip"].items()}
    feasible=[]
    for i,k in enumerate(ks):
        if i not in valid_ks:
            continue
        for j,l in enumerate(ls):
            if j not in valid_ls or upper[i][j]>=SCALE:
                continue
            beta={t:v for t,v in base_beta.items() if t<k}
            gap={t:v for t,v in base_gap.items() if t<l}
            # Dropping common suffixes leaves the finite box identical or adds
            # positions. Check exact set equality before reusing sign records.
            feasible.append((k+l,k,l,upper[i][j]))
    print("feasible cutoffs",len(feasible),flush=True)
    chosen=[]
    base_box={int(k):v for k,v in record["box_rows"].items()}
    for _,k,l,cap in sorted(feasible):
        beta={t:v for t,v in base_beta.items() if t<k}
        gap={t:v for t,v in base_gap.items() if t<l}
        box=uncovered(k,l,beta,gap)
        if box!=base_box:
            continue
        i,j=k-low_k,l-low_l
        packed=[]
        for (anchor,_),value in zip(anchors,charges2):
            cap=0 if value is None else ceil_div(int(value[0][i,j]),value[1])+value[2]
            packed.append([anchor,cap])
        chosen=[k,l,packed]
        break
    return chosen,feasible


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("base")
    parser.add_argument("out")
    parser.add_argument("--low-k",type=int,default=370)
    parser.add_argument("--low-l",type=int,default=75)
    args=parser.parse_args()
    record=next(iter(json.loads(Path(args.base).read_text()).values()))
    chosen,feasible=search(record,args.low_k,args.low_l)
    result={"scan_range":[[args.low_k,record["K0"]],[args.low_l,record["L0"]]],
            "chosen":chosen,"feasible":feasible,"assignment":"fixed from exact baseline rectangle"}
    Path(args.out).write_text(json.dumps(result,separators=(",",":"))+"\n")
    print("chosen",chosen,flush=True)


if __name__=="__main__":
    main()
