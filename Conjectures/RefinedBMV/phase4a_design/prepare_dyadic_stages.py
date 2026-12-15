from pathlib import Path
import argparse
import json

from generate_dyadic_box import declared, project, seed, OUT
from generate_series import as_int

STAGES=(("zz","z","z"),("zza","zz","a"),("bb","b","b"),("bbb","bb","b"),
        ("pos","zza","bbb"),("pp","p","p"),("neg","pp","q"))


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--l",type=int,default=80)
    p.add_argument("--bits",type=int,default=96)
    args=p.parse_args()
    L,prec=args.l,args.bits
    trace=json.loads((OUT/"series_exact_inputs.json").read_text())
    K,d=trace["K"],trace["jet"]
    ds=seed(trace,L,prec)
    stride=2*d+1
    plane=stride*(2*L+1)
    S=1<<prec
    norm={name:sum(abs(c) for row in rows for c in row.values()) for name,rows in ds.items()}
    bound=norm["z"]**2*norm["a"]*norm["b"]**3 + norm["p"]**2*norm["q"]*S**3
    bits=(bound.bit_length()+8)//8*8
    points={n:{k*plane+i:c for k,row in enumerate(rows) for i,c in row.items()}
            for n,rows in ds.items()}
    vals={name:as_int(ps,bits) for name,ps in points.items()}
    indices=[k*plane+l*stride+j for k in range(K+1) for l in range(L+1) for j in range(d+1)]
    files={"z":"DyadicBoxData","a":"DyadicBoxData","b":"DyadicBoxData",
           "p":"DyadicBoxData","q":"DyadicBoxData"}
    data=[]
    f1=[]
    f3=[]
    for n,a,b in STAGES:
        result=project(vals[a]*vals[b],bits,indices)
        vals[n]=as_int(result,bits)
        rows=[{} for _ in range(K+1)]
        for i,c in result.items():
            k,s=divmod(i,plane)
            rows[k][s]=c
        f=f"DyadicStage{n}Data"
        files[n]=f
        out=["import DyadicBoxData","namespace Phase4A.Dyadic","set_option maxRecDepth 20000",
             "set_option maxHeartbeats 0"]
        arr=[declared(f"{n}At{k}",row,bits,out) for k,row in enumerate(rows)]
        out.append(f"noncomputable def rows{n} : Array Int := #[{', '.join(arr)}]")
        out.append(f"noncomputable def box{n} : Int := "
                   f"(List.range {K+1}).foldl (fun s k => s+shift (get rows{n} k) ({bits*plane}*k)) 0")
        (OUT/f"{f}.lean").write_text("\n".join(out)+"\nend Phase4A.Dyadic\n")
        imports=[f"import {name}" for name in sorted({files[k] for k in (n,a,b)})]
        header=imports+["namespace Phase4A.Dyadic","set_option maxRecDepth 20000",
                        "set_option maxHeartbeats 0"]
        m=f"DyadicStage{n}Hybrid"
        stmt=f"theorem check{n}Hybrid : (boxClip layout (box{a}*box{b}) == box{n}) = true := by decide +kernel"
        (OUT/f"{m}.lean").write_text("\n".join(header+[stmt,"end Phase4A.Dyadic",""]))
        f3.append(m)
        m=f"DyadicStage{n}Rows"
        checks=[]
        for start in range(0,K+1,4):
            length=min(4,K+1-start)
            checks.append(f"theorem check{n}Rows{start} : "
                          f"(((List.range {length}).map fun i => boxRowsClip layout "
                          f"(convolution (i+{start}) rows{a} rows{b})) == "
                          f"((rows{n}.extract {start} {start+length}).toList)) = true := by decide +kernel")
        (OUT/f"{m}.lean").write_text("\n".join(header+checks+["end Phase4A.Dyadic",""]))
        f1.append(m)
        data.append(f)
    (OUT/"DyadicStages_data.txt").write_text("\n".join(data)+"\n")
    (OUT/"DyadicStages_f1.txt").write_text("\n".join(f1)+"\n")
    (OUT/"DyadicStages_f3.txt").write_text("\n".join(f3)+"\n")


if __name__=="__main__":
    main()
