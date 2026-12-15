"""Convert one offline dyadic Gram certificate to the real interval expression language."""
from proto_prep import work,here
import json
from fractions import Fraction as F

dest = here.parent/'lean'/'PerdewSunSchurPSD'
S = 1<<160


def dyad(x):
    v = F(x)*S
    if v.denominator != 1: raise ValueError(x)
    return int(v)


def packed(b):
    rows = [[F(v) for v in r] for r in b['factors']]
    n = len(rows[0])
    def digit(i,j):
        k = dyad(sum(v[i]*v[j] for v in rows))+(1<<208)
        if not 0 <= k < (1<<212): raise ValueError('lane')
        return k
    return '0x'+format(sum(digit(i,j)<<(212*(n*i+j)) for i in range(n) for j in range(n)), 'x')


def make():
    z = json.loads((here/'low_5_5.json').read_text())
    if [b['mod'] for b in z['blocks']] != ['base','gau0.3','cos3.5','base']:
        raise ValueError('modes')
    text = '''import PerdewSunSchurPSD.M1MellinInterval

set_option autoImplicit false
set_option maxRecDepth 100000

namespace PerdewSunSchurPSD.MellinInterval.Low

open Expr

'''
    for key,name in [('p','widths'),('y','rates')]:
        text += f'def {name} : List ℕ := {list(map(dyad,z[key]))}\n'
    text += f'def alpha : ℕ := {dyad(z["alpha"])}\n'
    for b,name in zip(z['blocks'],['baseE','gaussE','cosE','baseY']):
        text += f'def {name} : ℕ := {packed(b)}\n'
    text += '''
def c (n : ℕ) := lit (n*Q)
def fraction (n d : ℕ) := div (c n) (c d)
def gram (m k : ℕ) : Expr :=
  let v := (m >>> (212*k)) &&& (2^212-1)
  if 2^208 ≤ v then lit (v-2^208) else sub (lit 0) (lit (2^208-v))

def gaussianMode := decay (mul (fraction 3 10) (power logInv 2)) 0
def cosineMode := cosine (mul (fraction 7 2) logInv)
def e (i j : ℕ) :=
  let k := 16*i+j
  add (gram baseE k) (add (mul (gram gaussE k) gaussianMode) (mul (gram cosE k) cosineMode))
def y (i j : ℕ) := gram baseY (6*i+j)

def total (l : List Expr) := l.foldl add (lit 0)
def prefactor (p : Expr) := let v := div p pi; mul v (root v)

def lag (z : Expr) : ℕ → Expr
  | 0 => decay z 0
  | 1 => sub (mul (fraction 3 2) (decay z 0)) (decay z 1)
  | 2 => add (sub (mul (fraction 15 4) (decay z 0)) (mul (c 5) (decay z 1))) (decay z 2)
  | 3 => sub (add (sub (mul (fraction 105 8) (decay z 0)) (mul (fraction 105 4) (decay z 1)))
        (mul (fraction 21 2) (decay z 2))) (decay z 3)
  | _ => total [mul (fraction 945 16) (decay z 0),sub (lit 0) (mul (fraction 315 2) (decay z 1)),
          mul (fraction 189 2) (decay z 2),sub (lit 0) (mul (c 18) (decay z 3)),decay z 4]

def single (i : ℕ) (p : Expr) :=
  let z := mul p (power radius 2)
  mul (prefactor p) (total ([0,1,2].map fun k => mul (e 0 (1+3*i+k)) (lag z k)))

def pair (i j : ℕ) (p q : Expr) :=
  let d := add p q
  let s := div (mul p q) d
  let z := mul s (power radius 2)
  mul (prefactor s) (total ([0,1,2].map fun k =>
    total ([0,1,2].map fun l =>
      mul (mul (e (1+3*i+k) (1+3*j+l)) (mul (power (div q d) k) (power (div p d) l))) (lag z (k+l)))))

def hermite := total (widths.zipIdx.map fun ⟨p,i⟩ =>
  let q := mul (lit p) (power theta 2)
  total [single i (lit p),single i q,total (widths.zipIdx.map fun ⟨w,j⟩ =>
    pair i j (lit p) (mul (lit w) (power theta 2)))])

def yukSingle (a : Expr) := mul (div (power a 2) (mul (c 4) pi)) (decay (mul a radius) 0)
def yukPair (a b : Expr) :=
  let w := div (mul (power a 2) (power b 2)) (mul (mul (c 4) pi) (add a b))
  mul (mul w radius) (mul (decay (mul (minN a b) radius) 0) (yukPhi (mul (gap b a) radius)))

def yukawa := total (rates.zipIdx.map fun ⟨a,i⟩ =>
  let v := mul (y 0 (1+i)) (add (yukSingle (lit a)) (yukSingle (mul (lit a) theta)))
  add v (total (rates.zipIdx.map fun ⟨b,j⟩ =>
    mul (y (1+i) (1+j)) (yukPair (lit a) (mul (lit b) theta)))))

def radial :=
  mul (power theta 2)
    (add (mul theta (sub (c 1) (mul (lit alpha) (mul (add (c 1) theta) radius))))
      (mul (c 2) (add (mul radius hermite) yukawa)))
'''
    # h is a sum of clamped affine increments. This representation extends the
    # profile by zero past the last knot and is continuous at each knot.
    kh = list(zip(map(dyad,z['knots']),map(dyad,z['h'])))
    text += '\ndef knots : List (ℕ × ℕ) := [\n'+',\n'.join(f'  ({k},{h})' for k,h in kh)+']\n'
    text += '''
def profile (x : Expr) :=
  add (lit (knots.headD (0,0)).2) (total ((knots.zip knots.tail).map fun ⟨⟨a,b⟩,⟨d,h⟩⟩ =>
    let w := sub (lit d) (lit a)
    mul (sub (lit h) (lit b)) (div (minN (sub x (lit a)) w) w)))

def residual :=
  sub radial (add (profile radius) (mul (power theta 6) (profile (mul theta radius))))

end PerdewSunSchurPSD.MellinInterval.Low
'''
    (dest/'M1MellinCertDataLow.lean').write_text(text)


if __name__=='__main__':
    make()
