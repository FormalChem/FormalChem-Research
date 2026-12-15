"""Generate a Std-only Lean kernel workload for the nine finite Bernstein rows.
The object proved here is a Boolean identity. Soundness of the general
polynomial-to-trace checker is a separate task.
"""
from finite import r5
from lean_probe import HERE, run
import json
import sys

def generate(order):
    src = """import Std
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
namespace BMVKernel
def addRoot (x : Int) (h : List Int) : List Int :=
  (h.foldl (fun acc v => (v + x * acc.headD 0) :: acc) []).reverse
def weight (n : Nat) (a b c d : Int) : Int :=
  let h := [a,b,c,d].foldl (fun h r => addRoot (r^4) h) (1 :: List.replicate n 0)
  h.getD n 0 - (((n+1)*(n+2)*(n+3)/6 : Nat) : Int)*(a*b*c*d)^n
def ok (mask : Nat) (z : Int) : Bool := z >= 0 && (z.toNat &&& mask == 0)
def certificate (n : Nat) : Bool :=
  let bits := 64*n+80
  let stride := 18*n+9
  let mask := (((1 <<< (bits*stride*stride) : Nat)-1) / ((1 <<< bits : Nat)-1)) <<< (bits-1)
  let x : Int := 1 + ((1 <<< bits : Nat) : Int)
  let y : Int := 1 + ((1 <<< (bits*stride) : Nat) : Int)
"""
    need = set(p for _,chart in r5.certificate_rows() for p,_ in chart)
    slotset = sorted({s for (p,slots) in r5.border().keys() if p in need for s in slots})
    def ident(s):
        return ''.join(map(str,s))
    for s in slotset:
        src+=f'  let w{ident(s)} := weight n '+ ' '.join(('1','x','(x*y)')[i] for i in s)+'\n'
    for p in sorted(need):
        terms = [f'({c})*' + '*'.join('w'+ident(s) for s in slots)
                 for (q,slots),c in r5.border().items() if p==q]
        src+=f'  let p{ident(p)} : Int := '+' +\n    '.join(terms)+'\n'
    checks=[]
    for _,row in r5.certificate_rows():
        hi=tuple(max(col) for col in zip(*(p for p,_ in row)))
        terms=[]
        for p,c in row:
            a,b,d=(z-t for z,t in zip(hi,p))
            terms.append(((2*order-4)*(a+b+d)+4*d,(2*order-4)*(b+d),c,p,a,b,d))
        i0,j0=(min(col) for col in list(zip(*terms))[:2])
        pieces=[]
        for i,j,c,p,a,b,d in terms:
            f=[str(c),'p'+ident(p)]
            f.extend(f'{base}^{e}' for base,e in zip(['x','y','(x^4-1)','((x*y)^4-1)','(y^4-1)'],
                                                        [i-i0,j-j0,a,b,d]) if e)
            pieces.append('*'.join(f))
        checks.append("ok mask ("+" + ".join(pieces)+")")
    src+='  '+' &&\n  '.join(checks)+'\n'
    src+=f"""theorem packed{order} : certificate {order} = true := by decide +kernel
#print axioms packed{order}
end BMVKernel
"""
    return src

if __name__=="__main__":
    for n in map(int, sys.argv[1:] or ['1','2','3']):
        src=generate(n)
        r=run([(f"Packed{n}",src)],frozen=False)
        if r["modules"][0]["exit"]:
            raise SystemExit(1)
        r.update(source_utf8_bytes=len(src.encode()),n=n,rows=9,stride=18*n+9,bits=64*n+80,
                 mask_slots=9*(18*n+9)**2)
        (HERE/f'packed_{n}.json').write_text(json.dumps(r,ensure_ascii=False,indent=2)+'\n')
