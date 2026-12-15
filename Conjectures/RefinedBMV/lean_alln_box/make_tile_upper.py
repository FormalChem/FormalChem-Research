"""Certify dyadically rounded analytic masses with shared integral one-axis bounds."""
from collections import defaultdict
from functools import lru_cache
from math import comb, factorial
import pickle
import re
from emit_tile_stages import SRC,write_module
from tile_source_layout import tile_geometry

def ceildiv(x,y):
    return -((-x)//y)

def mass_axis(lbl,cap,den,p,k):
    r,u,d=lbl
    v=sum((-1)**(d-i)*comb(d,i)*(22*r+3*(u+i))**k for i in range(d+1))
    return ceildiv((1<<p)*22**d*cap**k*v,den**k*factorial(k)*22**k)

@lru_cache(maxsize=None)
def columns(tile,n):
    K,L,d,w,stride,info=tile_geometry(tile,n);p=info["precision"]
    src=SRC/("BoxInputPData.lean" if n=="P" else "BoxInput"+n+".lean")
    atoms=[tuple(map(int,s.split(", "))) for s in re.findall(r"⟨(-?\d+(?:, -?\d+){7})⟩",src.read_text())]
    bs,qs=[sorted({(t[i],t[i+2],t[i+4]) for t in atoms}) for i in range(2)]
    mat=defaultdict(int)
    bi={b:i for i,b in enumerate(bs)};qi={q:i for i,q in enumerate(qs)}
    for r,c,u,v,d,h,e,z in atoms:mat[bi[r,u,d],qi[c,v,h]]+=ceildiv((1<<p)*abs(z),22**e)
    qvals=[[mass_axis(lbl,L,12,p,l) for l in range(L+1)] for lbl in qs]
    return K,L,p,bs,qvals,mat

def emit(tile,n,ks):
    K,L,p,bs,qs,mat=columns(tile,n)
    t=tile.replace("BoxMargins","BoxTile");S="BoxLeading18"+n+"Source";prefix=t+"Upper"+n
    N=len(bs);M=len(qs)
    expected=SRC/'.olean_box'/(tile+'_planes')/("Mass"+n+".bin")
    with expected.open('rb') as f:target=pickle.load(f)
    qtab=prefix+"Q"
    def arr(v):return '#['+','.join(map(hex,v))+']'
    body=["open Finset","set_option maxRecDepth 40000","set_option maxHeartbeats 0",
          f"def {qtab} : Array (Array Int) := #[\n  "+",\n  ".join(arr(row) for row in qs)+"]",
          f"theorem {qtab}_support : ({S}.terms.map BoxAxisIndex.q).toFinset=range {M} := by decide +kernel",
          f"theorem {qtab}_indices : ∀ a ∈ {S}.terms, a.beta<{N} := by decide +kernel"]
    def qexpr(i,l):
        return f"boxAxisMassUpper ({S}.q {i}).thirds {L} 12 {p} {l} ({S}.q {i}).degree ({S}.q {i}).step = ({qtab}[{i}]?.getD #[])[{l}]?.getD 0"
    for i in range(M):
        body += [f"private theorem q{i} : ∀ l : Fin {L+1}, "+qexpr(i,'l.val')+" := by decide +kernel"]
    body += [f"theorem {qtab}_at (i : Fin {M}) (l : Fin {L+1}) : "+qexpr('i.val','l.val')+" := by",
             "  obtain ⟨i,h⟩ := i","  interval_cases i",*(f"  · exact q{i} l" for i in range(M))]
    write_module(qtab,[S,"Mathlib.Tactic.IntervalCases"],body)
    m=None
    if n in ("G","P"):
        from make_upper_matrix import make
        m,_,_=make(n,p)
    for k in ks:
        bvals=[mass_axis(lbl,K,63,p,k) for lbl in bs]
        gw=[sum(bvals[i]*mat[i,j] for i in range(N)) for j in range(M)]
        for l in range(L+1):
            got=ceildiv(sum(gw[j]*qs[j][l] for j in range(M)),1<<(2*p))
            if got!=target[k].get(l,0):raise ValueError((tile,n,k,l,got,target[k].get(l,0)))
        z=prefix+"Row"+str(k);bt=z+"Beta";gt=z+"Groups"
        body=["set_option maxRecDepth 40000","set_option maxHeartbeats 0",f"def {bt} : Array Int := "+arr(bvals),f"def {gt} : Array Int := "+arr(gw)]
        def bexpr(i):
            return f"boxAxisMassUpper ({S}.beta ({i})).thirds {K} 63 {p} {k} ({S}.beta ({i})).degree ({S}.beta ({i})).step={bt}[{i}]?.getD 0"
        for i in range(0,N,8):
            body += [f"private theorem b{i} : ∀ j : Fin {min(8,N-i)}, "+bexpr(f'{i}+j.val')+" := by decide +kernel"]
        body += [f"theorem {bt}_at (i : Fin {N}) : "+bexpr('i.val')+" := by","  have hi:=i.isLt"]
        for i in range(0,N,8):
            end=min(N,i+8);pad="  "
            if end<N:body.append(f"  by_cases h{i} : i.val<{end}");pad="  · "
            body += [pad+f"have E : {i}+(i.val-{i})=i.val := by omega",pad.replace("· ","  ")+f"simpa only [E] using b{i} (⟨i.val-{i},by omega⟩ : Fin {end-i})"]
        if m:
            contract=f"boxUpperContract {m} {bt} {N}"
            data_deps=[S,m+"Data"]
            semantics=[m]
            proof=(f"(fun i => (box_upper_weight_matrix {S} {bt} {p} {N} {M} {m} {qtab}_indices {m}_at i).trans ({gt}_at i))")
        else:
            contract=f"boxAtUpperWeight {S} {bt} {p}"
            data_deps=[S,"BoxUpperData"]
            semantics=[]
            proof=gt+"_at"
        body += [f"theorem {gt}_at : ∀ i : Fin {M}, {contract} i.val={gt}[i.val]?.getD 0 := by decide +kernel"]
        write_module(z+"Data",data_deps,body)
        body=[f"theorem {z}_horner (w : Int) : boxHorner w {L+1} (boxMassUpper boxInput{n} {K} {L} {p} {k}) =",
              f"    boxHorner w {L+1} (boxAtUpperValue {gt} {qtab} {M} {p}) :=",
              f"  box_upper_lookup {S} {K} {L} {p} {k} {M} {bt} {gt} {qtab} {qtab}_support",
              f"    (fun a ha => {bt}_at ⟨a.beta,{qtab}_indices a ha⟩) {proof} {qtab}_at w"]
        write_module(z,[z+"Data",qtab,"BoxUpperLookup",*semantics],body)


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('tile');p.add_argument('factor');p.add_argument('rows',nargs='+',type=int)
    a=p.parse_args();emit(a.tile,a.factor,a.rows)
