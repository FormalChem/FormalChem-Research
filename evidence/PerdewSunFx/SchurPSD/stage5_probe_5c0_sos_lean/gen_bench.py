import sys, random, math
from math import comb

# Integer Bernstein->power transform matrix (1D), degree d:
#   power coeff a[m] = sum_{k<=m} b[k] * C(d,k)*C(d-k,m-k)*(-1)^(m-k)
def Tmat(d):
    T=[[0]*(d+1) for _ in range(d+1)]
    for m in range(d+1):
        for k in range(m+1):
            T[m][k]=comb(d,k)*comb(d-k,m-k)*((-1)**(m-k))
    return T

def reconstruct2d(b,Tx,Ty):
    dx=len(b)-1; dy=len(b[0])-1
    # Y: cY[k][n]=sum_l Ty[n][l]*b[k][l]
    cY=[[sum(Ty[n][l]*b[k][l] for l in range(dy+1)) for n in range(dy+1)] for k in range(dx+1)]
    # X: a[m][n]=sum_k Tx[m][k]*cY[k][n]
    a=[[sum(Tx[m][k]*cY[k][n] for k in range(dx+1)) for n in range(dy+1)] for m in range(dx+1)]
    return a

def lean_list(xs): return "["+", ".join(str(int(x)) for x in xs)+"]"
def lean_mat(M): return "["+", ".join(lean_list(r) for r in M)+"]"

HELPERS=r'''
def idot : List Int -> List Int -> Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a*b + idot as bs
def smul (c : Int) (v : List Int) : List Int := v.map (fun x => c*x)
def vadd : List Int -> List Int -> List Int := List.zipWith (fun x y => x+y)
def mv (T : List (List Int)) (v : List Int) : List Int := T.map (fun row => idot row v)
def combine (coeffs : List Int) (rows : List (List Int)) (w : Nat) : List Int :=
  (List.zipWith smul coeffs rows).foldl vadd (List.replicate w 0)
def mvMat (T : List (List Int)) (M : List (List Int)) (w : Nat) : List (List Int) :=
  T.map (fun crow => combine crow M w)
def recon (b Tx Ty : List (List Int)) (w : Nat) : List (List Int) :=
  mvMat Tx (b.map (fun row => mv Ty row)) w
def allNonnegT (b : List (List Int)) : Bool := b.all (fun r => r.all (fun x => 0 <= x))
'''

def gen(d, nbits, npanels, seed, use_kernel=True):
    random.seed(seed)
    Tx=Tmat(d); Ty=Tmat(d); w=d+1
    lines=[HELPERS]
    for p in range(npanels):
        b=[[random.getrandbits(nbits) for _ in range(d+1)] for _ in range(d+1)]
        a=reconstruct2d(b,Tx,Ty)
        lines.append(f"def b{p} : List (List Int) := {lean_mat(b)}")
        lines.append(f"def a{p} : List (List Int) := {lean_mat(a)}")
    # shared T matrices (same for all panels of this degree)
    lines.append(f"def TX : List (List Int) := {lean_mat(Tx)}")
    lines.append(f"def TY : List (List Int) := {lean_mat(Ty)}")
    dk = " +kernel" if use_kernel else ""
    for p in range(npanels):
        lines.append(f"theorem panel{p} : (allNonnegT b{p} && decide (recon b{p} TX TY {w} = a{p})) = true := by decide{dk}")
    lines.append("#print axioms panel0")
    return "\n".join(lines)

if __name__=="__main__":
    d=int(sys.argv[1]); nbits=int(sys.argv[2]); npanels=int(sys.argv[3])
    seed=int(sys.argv[4]) if len(sys.argv)>4 else 1
    uk = sys.argv[5] if len(sys.argv)>5 else "kernel"
    print(gen(d,nbits,npanels,seed, use_kernel=(uk=="kernel")))
