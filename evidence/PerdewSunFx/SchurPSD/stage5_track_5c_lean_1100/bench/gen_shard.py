"""Emit a heaviest-shard-surrogate .lean: real integer tensor-Bernstein panels
(deg d, nbits coeffs) checked by the exact checker intended for M1IntCore.
Each panel emits `checks` theorems (upper envelope / lower envelope / sign split)
to mirror a full reduced-inequality panel. decide +kernel, zero axioms."""
import sys, random
from math import comb

def Tmat(d):
    return [[comb(d,k)*comb(d-k,m-k)*((-1)**(m-k)) if k<=m else 0
             for k in range(d+1)] for m in range(d+1)]

def recon2d(b,Tx,Ty):
    dx=len(b)-1; dy=len(b[0])-1
    cY=[[sum(Ty[n][l]*b[k][l] for l in range(dy+1)) for n in range(dy+1)] for k in range(dx+1)]
    return [[sum(Tx[m][k]*cY[k][n] for k in range(dx+1)) for n in range(dy+1)] for m in range(dx+1)]

def lst(xs): return "["+", ".join(str(int(x)) for x in xs)+"]"
def mat(M): return "["+", ".join(lst(r) for r in M)+"]"

CORE=r'''
namespace PerdewSunSchurPSD.M1IntCore
def idot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a*b + idot as bs
def smul (c : Int) (v : List Int) : List Int := v.map (fun x => c*x)
def vadd : List Int → List Int → List Int := List.zipWith (fun x y => x+y)
def mv (T : List (List Int)) (v : List Int) : List Int := T.map (fun row => idot row v)
def combine (coeffs : List Int) (rows : List (List Int)) (w : Nat) : List Int :=
  (List.zipWith smul coeffs rows).foldl vadd (List.replicate w 0)
def mvMat (T : List (List Int)) (M : List (List Int)) (w : Nat) : List (List Int) :=
  T.map (fun crow => combine crow M w)
def recon (b Tx Ty : List (List Int)) (w : Nat) : List (List Int) :=
  mvMat Tx (b.map (fun row => mv Ty row)) w
def allNonnegT (b : List (List Int)) : Bool := b.all (fun r => r.all (fun x => decide (0 ≤ x)))
def panelOK (b Tx Ty a : List (List Int)) (w : Nat) : Bool :=
  allNonnegT b && decide (recon b Tx Ty w = a)
end PerdewSunSchurPSD.M1IntCore
open PerdewSunSchurPSD.M1IntCore
'''

def gen(d,nbits,npanels,checks,seed):
    random.seed(seed)
    Tx=Tmat(d); Ty=Tmat(d); w=d+1
    out=[CORE, f"def TX : List (List Int) := {mat(Tx)}", f"def TY : List (List Int) := {mat(Ty)}"]
    idx=0
    for p in range(npanels):
        for _ in range(checks):
            b=[[random.getrandbits(nbits) for _ in range(w)] for _ in range(w)]
            a=recon2d(b,Tx,Ty)
            out.append(f"def b{idx} : List (List Int) := {mat(b)}")
            out.append(f"def a{idx} : List (List Int) := {mat(a)}")
            out.append(f"theorem chk{idx} : panelOK b{idx} TX TY a{idx} {w} = true := by decide +kernel")
            idx+=1
    out.append("#print axioms chk0")
    return "\n".join(out)

if __name__=="__main__":
    d=int(sys.argv[1]); nbits=int(sys.argv[2]); npanels=int(sys.argv[3])
    checks=int(sys.argv[4]); seed=int(sys.argv[5]) if len(sys.argv)>5 else 7
    print(gen(d,nbits,npanels,checks,seed))
