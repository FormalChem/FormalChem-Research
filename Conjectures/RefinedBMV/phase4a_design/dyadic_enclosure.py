from functools import cache
from math import comb, factorial
from pathlib import Path
import argparse
import json

from flint import fmpz_mat
from finite_form import interior_parts, multiply, substitute_la
from generate_dyadic_box import project, seed, OUT, HERE
from generate_series import as_int, sparse_series, points_from_polys
from taylor_certificate import bernstein_bounds, ceil_div, power_bounds


def factor_mass(part,a,b,r,K,L,S):
    shifts=(a,b)
    @cache
    def axis(label,dim,k):
        m,u,d=label
        start=22*(3*shifts[dim]+m)
        rho_num,rho_den=(K,63) if dim==0 else (L,12)
        assert start>=0
        if k<d:
            return 0
        diff=sum((-1)**(d-i)*comb(d,i)*(start+3*r*(u+i))**k for i in range(d+1))
        return ceil_div(S*22**d*diff*rho_num**k,rho_den**k*factorial(k)*22**k*r**d)

    labels_b=sorted({(m,u,y) for m,_,u,_,_,y,_,_ in part})
    labels_q=sorted({(r,v,z) for _,r,_,v,_,_,z,_ in part})
    ixs=[{b:i for i,b in enumerate(labels)} for labels in (labels_b,labels_q)]
    values=[[0 for _ in labels_q] for _ in labels_b]
    for (m,q,u,v,_,y,z,e),c in part.items():
        values[ixs[0][m,u,y]][ixs[1][q,v,z]]+=ceil_div(
            S*abs(c.numerator)*r**e,c.denominator*22**e)
    axes=[fmpz_mat([[axis(label,dim,k) for label in labels]
                   for k in range(cap+1)])
          for dim,cap,labels in [(0,K,labels_b),(1,L,labels_q)]]
    mat=axes[0]*fmpz_mat(values)*axes[1].transpose()
    return {(k,l):ceil_div(int(mat[k,l]),S**2)
            for k in range(K+1) for l in range(L+1) if mat[k,l]}


def envelope(L,prec,K=27,degree=None,merged=False):
    inputs=json.loads((OUT/"series_exact_inputs.json").read_text())
    assert K==inputs["K"]
    d=inputs["jet"] if degree is None else degree
    if d!=inputs["jet"] or merged:
        _,ua,ub,z,poly=map(substitute_la,interior_parts())
        inputs={"K":K,"jet":d,"factors":{}}
        q4={(0,0,0,0,0,0,4,0):1}
        factors=(("z",z,10),("a",ua,1),("b",ub,0),("p",poly,10),("q",q4,1))
        if merged:
            factors=(("z",multiply(z,ub),10),("a",multiply(ua,ub),1),("p",poly,10),("q",q4,1))
        for name,part,shift in factors:
            source,_=sparse_series(part,shift,K,d)
            inputs["factors"][name]=[(label,{str(i):c for i,c in points_from_polys(row,d).items()})
                                     for label,row in sorted(source.items())]
    S=1<<prec
    e_dim=2*d+1
    q_dim=2*L+1
    pack2=lambda k,l:k*q_dim+l
    pack3=lambda k,l,j:pack2(k,l)*e_dim+j
    full2=[pack2(k,l) for k in range(K+1) for l in range(L+1)]
    full3=[pack3(k,l,j) for k in range(K+1) for l in range(L+1) for j in range(d+1)]
    shifts={"z":2,"a":0,"p":2,"q":0} if merged else None
    profile=seed(inputs,L,prec,shifts=shifts)
    _,a,b,z,p=map(substitute_la,interior_parts())
    q={(0,0,0,0,0,0,4,0):1}
    parts={"z":(z,8,1),"a":(a,2,2),"b":(b,1,0),"p":(p,10,2),"q":(q,1,0)}
    if merged:
        parts={"z":(multiply(z,b),9,1),"a":(multiply(a,b),3,2),"p":(p,10,2),"q":(q,1,0)}

    def power_series_product(data,inds,width=0):
        norms={n:sum(abs(c) for c in profile.values()) for n,profile in data.items()}
        bound=(norms["z"]**2*norms["a"] + norms["p"]**2*norms["q"] if merged
               else norms["z"]**2*norms["a"]*norms["b"]**3 + norms["p"]**2*norms["q"]*S**3)
        width=max(width,(bound.bit_length()+8)//8*8)
        z,a,p,q=[as_int(data[n],width) for n in ("z","a","p","q")]
        def mul(u,v):
            return as_int(project(u*v,width,inds),width)
        positive=mul(mul(z,z),a)
        negative=mul(mul(p,p),q)
        if not merged:
            b=as_int(data["b"],width)
            positive=mul(positive,mul(mul(b,b),b))
            negative*=S**3
        return project(positive,width,inds),project(negative,width,inds)

    data3={n:{k*q_dim*e_dim+i:c for k,row in enumerate(rows) for i,c in row.items()}
           for n,rows in profile.items()}
    positive,negative=power_series_product(data3,full3)
    exact_norm={}
    approx_norm={}
    for name,rows in profile.items():
        exact={}
        delta={}
        sparse_q=name=="b"
        for k in range(K+1):
            for l in range(1 if sparse_q else L+1):
                if name=="q" and l<4:
                    continue
                i=pack2(k,l)
                norm=sum(abs(rows[k].get(l*e_dim+j,0)) for j in range(d+1))
                if norm:
                    exact[i]=norm
                delta[i]=norm+d+1
        approx_norm[name]=exact
        exact_norm[name]=delta
    ap,an=power_series_product(approx_norm,full2)
    ep,en=power_series_product(exact_norm,full2)
    round_err={i:ep.get(i,0)+en.get(i,0)-ap.get(i,0)-an.get(i,0) for i in full2}
    assert min(round_err.values())>=0

    majorant_trace={"K":K,"jet":d,"factors":{}}
    shifts={}
    for name,(part,a,b) in parts.items():
        corrected={key:abs(c)*(-1)**key[-1] for key,c in part.items()}
        rows,den=sparse_series(corrected,a,K,d)
        # Retain the same rational denominator as the factor source.
        majorant_trace["factors"][name]=[
            (label,{str(i):c for i,c in points_from_polys(row,d).items()})
            for label,row in sorted(rows.items())]
        # seed currently treats each scaled integer factor as-is. Bring the
        # mass calculation to that same denominator.
        parts[name] = ({key:c*den for key,c in part.items()},a,b)
        shifts[name]=b
        # Carry the corresponding denominator of the signed input.
        if name in ("z","a","b","p","q"):
            expected=({"z":36,"a":4,"p":72,"q":1} if merged else {"z":18,"a":2,"b":2,"p":72,"q":1})[name]
            assert den == expected
    majorant=seed(majorant_trace,L,prec,shifts=shifts,majorant=True)
    data_m={n:{k*q_dim*e_dim+i:c for k,row in enumerate(rows) for i,c in row.items()}
            for n,rows in majorant.items()}
    pp,pn=power_series_product(data_m,full3)
    masses={name:{pack2(k,l):c for (k,l),c in factor_mass(part,a,b,1,K,L,S).items()}
            for name,(part,a,b) in parts.items()}
    mp,mn=power_series_product(masses,full2)
    tail={pack2(k,l):mp.get(pack2(k,l),0)+mn.get(pack2(k,l),0)
          -sum(pp.get(pack3(k,l,j),0)+pn.get(pack3(k,l,j),0) for j in range(d+1))
          for k in range(K+1) for l in range(L+1)}
    assert min(tail.values())>=0
    cert=json.loads((HERE/"certificate_exact.json").read_text())
    failures=[]
    result=[]
    for k in range(18,K+1):
        for l in cert["box_rows"][str(k)]:
            if l>L:
                continue
            cs=[positive.get(pack3(k,l,j),0)-negative.get(pack3(k,l,j),0) for j in range(d+1)]
            lo=power_bounds(cs)[0]
            err=round_err[pack2(k,l)]+tail[pack2(k,l)]
            method="power"
            if lo<=err:
                lo=bernstein_bounds(cs)[0]
                method="bernstein"
            if (k,l) in [(18,13),(18,20),(22,20),(27,80)]:
                print("sample",k,l,"bits",lo.bit_length(),round_err[pack2(k,l)].bit_length(),
                      tail[pack2(k,l)].bit_length(),"positive",lo>0,flush=True)
            if lo<=err:
                failures.append([k,l])
            else:
                result.append([k,l,method])
    tag="_merged" if merged else ""
    (HERE/f"dyadic_sample_enclosure_d{d}{tag}.json").write_text(json.dumps(
        dict(method="majorant_mass_minus_truncated_mass",input_bits=prec,degree=d,passed=len(result),
             failures=failures,orders=[18,K],max_L=L,merged=merged,positivity_verified=len(failures)==0),
        separators=(",",":"))+"\n")
    print("dyadic rigorous sample",len(result),"passed",len(failures),"inconclusive",flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--l",type=int,default=80)
    p.add_argument("--bits",type=int,default=96)
    p.add_argument("--degree",type=int,default=None)
    p.add_argument("--merged",action="store_true")
    args=p.parse_args()
    envelope(args.l,args.bits,degree=args.degree,merged=args.merged)
