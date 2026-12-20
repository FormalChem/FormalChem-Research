"""Canonical tables for two integer products forming the shifted P factor."""
from fractions import Fraction
from pathlib import Path
from merged_enclosure import factors
from finite_form import A,B,EPS,LA,LB,add,scale,multiply,derivative,interior_parts,substitute_la


def atoms(part,beta,q,scalar):
    out=[]
    for (m,r,u,v,_,h,j,e),w in substitute_la(part).items():
        weight=w*scalar
        assert weight.denominator==1
        a=(m+3*beta,r+3*q,u,v,h,j,e,weight.numerator)
        out.append(a)
    return sorted(out,key=order)


def order(a):
    m,r,u,v,h,j,e,w=a
    return (m,-u,r,-v,e,h,j)


def emit_table(name,aa):
    lines=["import BoxPSplit","import BoxNormalize","","namespace RefinedBMV.AllNCubic.Interior","",
           "set_option maxHeartbeats 0","set_option maxRecDepth 40000","",
           f"def boxInputP{name} : List BoxAtom := ["]
    lines += ["  ⟨"+", ".join(map(str,a))+"⟩"+("," if i+1<len(aa) else "") for i,a in enumerate(aa)]
    lines += ["]","",f"theorem box_input_p{name.lower()} : boxExprTerms boxP{name} = boxInputP{name}.map BoxAtom.toTerm := by",
              "  decide +kernel","","end RefinedBMV.AllNCubic.Interior",""]
    (Path(__file__).resolve().parent/f"BoxInputP{name}.lean").write_text("\n".join(lines))


def main():
    _,ua,ub,_,_=interior_parts()
    va=add(multiply(LA,derivative(ua,q=True)),scale(-2,multiply(A,ua)))
    vb=add(multiply(LB,derivative(ub)),scale(-2,multiply(B,ub)))
    wb=add(multiply(LB,LB,derivative(derivative(ub))),scale(-4,multiply(LB,B,derivative(ub))),
           multiply(add(scale(6,multiply(B,B)),scale(2,multiply(EPS,B,LB))),ub))
    mb=add(vb,multiply(LB,ub))
    x=add(multiply(LB,ub,va),multiply(LA,ua,mb))
    y=add(multiply(ub,wb),scale(-1,multiply(vb,vb)))
    tables={n:atoms(poly,b,q,scalar) for n,poly,b,q,scalar in (
        ("X",x,10,2,12),("M",mb,0,0,6),("A",scale(2,multiply(LA,ua)),10,2,4),("Y",y,0,0,18))}
    for n,aa in tables.items():
        emit_table(n,aa)
    total={}
    for left,right in (("X","M"),("A","Y")):
        for a in tables[left]:
            for b in tables[right]:
                key=tuple(x+y for x,y in zip(a[:-1],b[:-1]))
                total[key]=total.get(key,0)+a[-1]*b[-1]
    actual={k:v for k,v in total.items() if v}
    pp,sb,sq,den=factors()["P"]
    expected={(m+3*sb,r+3*sq,u,v,h,j,e):int(w*den) for (m,r,u,v,_,h,j,e),w in pp.items()}
    assert actual==expected
    print({n:len(a) for n,a in tables.items()},len(total),len(actual))


if __name__=="__main__":
    main()
