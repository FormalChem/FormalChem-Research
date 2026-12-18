"""Materialize the five factor input planes once per calibrated F1 tile."""
import argparse
import json
import pickle
from pathlib import Path
from tempfile import TemporaryDirectory
from merged_enclosure import factors, rounded, factor_mass

SRC = Path(__file__).resolve().parent


def materialize(prefix):
    if not prefix.isascii() or not prefix.isidentifier():
        raise ValueError("invalid tile name")
    manifest=json.loads((SRC/".olean_box"/(prefix+"_points.json")).read_text())
    K,L,d,bits=(manifest[k] for k in ("kmax","lmax","degree","bits"))
    dest=SRC/".olean_box"/(prefix+"_planes")
    dest.mkdir(exist_ok=True)
    info={"betaCap":K,"qCap":L,"degree":d,"precision":bits,"totals":{}}
    def store(folder,name,kind,rows):
        path=folder/(kind+name+".bin")
        with path.open("wb") as f:
            pickle.dump(rows,f,protocol=5)
        info["totals"].setdefault(kind,{})[name]=sum(sum(abs(v) for v in row.values()) for row in rows)
    with TemporaryDirectory(dir=dest) as scratch:
        temp=Path(scratch)
        for name,parts in factors().items():
            rr=rounded(*parts,K,L,d,bits,False)
            store(temp,name,"Signed",rr)
            norms=[{} for _ in rr]
            for k,row in enumerate(rr):
                for i,v in row.items():
                    l=i//(2*d+1)
                    norms[k][l]=norms[k].get(l,0)+abs(v)
            store(temp,name,"LowerNorm",norms)
            upper=[{l:r.get(l,0)+(d+1 if name!="Q" or (k==0 and l>=4) else 0)
                    for l in range(L+1)} for k,r in enumerate(norms)]
            store(temp,name,"UpperNorm",upper)
            del rr,norms,upper
            rr=rounded(*parts,K,L,d,bits,True)
            store(temp,name,"MajorJet",rr)
            del rr
            part,sb,sq,den=parts
            m=factor_mass({key:c*den for key,c in part.items()},sb,sq,1,K,L,1<<bits)
            mass=[{} for _ in range(K+1)]
            for (k,l),v in m.items(): mass[k][l]=v
            store(temp,name,"Mass",mass)
            del mass,m
            print(name,"ready",flush=True)
        for kind,m in info["totals"].items():
            bound=m["G"]**2*m["H"]+m["P"]**2*m["Q"]
            info.setdefault("widths",{})[kind]=max(8,(bound.bit_length()+8)//8*8)
        (temp/"layout.json").write_text(json.dumps(info,separators=(",",":")))
        for f in sorted(temp.glob("*.bin")): f.replace(dest/f.name)
        (temp/"layout.json").replace(dest/"layout.json")
    return dest


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("prefix")
    args=p.parse_args()
    print(materialize(args.prefix),flush=True)
