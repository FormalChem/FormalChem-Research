"""Exact convolution in Init plus a separate linkage check against the frozen shell library."""
from math import lcm
from fractions import Fraction as F
import sys
from spec_kernel import Path, TemporaryDirectory, bench, save

def data():
    import radial
    S = radial.S
    pairs = radial.physical()
    totals = [lcm(*(x.denominator for x in d)) for _,d in pairs]
    D = lcm(*totals)
    inputs = f'def S : Int := {S}\ndef D : Int := {D}\n'
    for key,(n,d) in zip('RP', pairs,strict=True):
        inputs += f'def mass{key} : List Int := {[int(x*D) for x in reversed(d)]}\n'
        inputs += f'def num{key} : List Int := {[int(x*S) for x in reversed(n)]}\n'
    k = F(9513,10000)
    z = F(5613,6250)
    R,P = [[int((k*y-x)*S*D*10000) for x,y in reversed(list(zip(n,d,strict=True)))] for n,d in pairs]
    a,b = [],[]
    for x in R[:0:-1]:
        a.insert(0,x+z*(a[0] if a else 0))
    for x in P[:-1]:
        b.append((x+(b[-1] if b else 0))/z)
    L = lcm(*(x.denominator for x in a+b))
    r,p = R[0]+z*a[0],P[-1]+b[-1]
    extra = f'def L : Int := {L}\ndef A : List Int := {[int(x*L) for x in a]}\n'
    extra += f'def B : List Int := {[int(x*L) for x in b]}\n'
    extra += f'def r0 : Int := {int(r*6250*L)}\ndef p0 : Int := {int(p*6250*L)}\n'
    return inputs,extra

INIT = """
import Init
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace ExactConvolution
"""
CHECK = """
def deficit (m n : List Int) : List Int :=
  m.zipWith (fun w u => 9513*S*w - 10000*D*u) n
def R := deficit massR numR
def P := deficit massP numP
def positive (xs : List Int) := xs.all (fun v => decide (0 < v))
def conv (xs ys : List Int) (i : Nat) : Int :=
  ((List.range (i+1)).map fun j => xs.getD j 0 * ys.getD (i-j) 0).sum
def weights : Bool :=
  decide (S = 2^80 ∧ D > 0 ∧ L > 0 ∧ r0 > 0 ∧ p0 > 0 ∧
    massR.length = 27 ∧ massP.length = 70 ∧ numR.length = 27 ∧ numP.length = 70 ∧
    massR.sum = D ∧ massP.sum = D ∧ A.length = 26 ∧ B.length = 69) &&
    [massR, massP, numR, numP, A, B].all positive
def quotients : Bool :=
  ((List.range 27).all fun i =>
    decide (6250*L*R.getD i 0 = 6250*(0::A).getD i 0 - 5613*A.getD i 0 +
      (if i = 0 then r0 else 0))) &&
  ((List.range 70).all fun i =>
    decide (6250*L*P.getD i 0 = 5613*B.getD i 0 - 6250*(0::B).getD i 0 +
      (if i = 69 then p0 else 0)))
def coefficients : Bool :=
  (List.range 95).all fun i =>
    let c := conv B R i + conv A P i
    decide (0 < c ∧ 6250*L*c = (if i < 69 then r0*B.getD i 0 else p0*A.getD (i-69) 0))
theorem verified : weights = true ∧ quotients = true ∧ coefficients = true := by
  decide +kernel
#print axioms verified
end ExactConvolution
"""
LINK = """
import W4Ionization.Universal.CeilingSharpBridge
open W4Ionization.Universal
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace PhysicalRows
"""
ENVELOPE = """
def matchesRows (N : Nat) (rows : List (List Int)) (m n : List Int) : Bool :=
  let M := (rows.map fun r => r[0]!).sum
  decide (0 < M ∧ rows.length = m.length ∧ rows.length = n.length) &&
    (rows.zipIdx.all fun (row,i) =>
      decide (M*m.reverse.getD i 0 = D*row[0]! ∧
        (S:ℚ)*sharpNum N rows row i ≤ (n.reverse.getD i 0:ℚ)*(M:ℚ)^2))
theorem massAndUpper :
    matchesRows 0 sharpRadial massR numR = true ∧
    matchesRows 64 (sharpPolar.map sharpMoments) massP numP = true := by
  decide +kernel
theorem polarNonnegative :
    sharpPolar.all (fun a => decide (a.length ≤ 65) && sharpPositive a) = true := by
  decide +kernel
#print axioms massAndUpper
#print axioms polarNonnegative
end PhysicalRows
"""
if __name__=='__main__':
    inputs,extra=data()
    for mode in sys.argv[1:] or ['convolution','envelope']:
        with TemporaryDirectory(dir='/tmp') as d:
            if mode=='convolution':
                row=bench(Path(d),'ExactConvolution',INIT+inputs+extra+CHECK,pure=True)
            elif mode=='envelope':
                row=bench(Path(d),'PhysicalRows',LINK+inputs+ENVELOPE)
            else:
                raise ValueError(mode)
        save(mode,row)
