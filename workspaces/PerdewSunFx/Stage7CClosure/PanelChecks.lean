import Stage7CClosure.PolynomialData
import Stage7CClosure.FloorData
import Stage7CClosure.Bounds

namespace Stage7C

def scaleK (k : Nat) := limb 0x600280190019008340e100e10 16 k
def pref (i : Nat) :=
  limb 0x298777500537b45000a7d050001515700002a6200000554000000ac00000016 32 i

def eContact : Nat := total (fun b =>
  total (fun l => (row (block blocksE b) l).mag 0)
    (block blocksE b).rows.length) blocksE.length

set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

theorem contact_limit : eContact ≤ 3 * 2^52 := by decide +kernel
theorem order_limits : blocksE.all (fun b => b.rows.all fun r =>
    decide (r.mag 0 ≤ 2^52) && each (fun i => each (fun k =>
      decide (100 * r.mag (7*i+k+1) ≤ scaleK k * 2^52)) 7) 8) = true := by decide +kernel

theorem pref_limits : each (fun i => decide
    ((pN i)^3 * 10000^2 ≤ (pref i)^2 * (3 * 2^35)^3) && decide (pref i ≤ 5000 * 10000))
      8 = true := by decide +kernel

/-- Use a shared denominator for the powers of 10/27, with a cutoff at
180. Each monomial is already decreasing past its degree. -/
def lagDen : Nat := 4096 * 27^180
def monomial (j x : Nat) :=
  let r := min 180 (max j x)
  r^j * 10^r * 27^(180-r)
def lagN (k x : Nat) := total (fun j => coeffN k j * monomial j x) (k+1)
def arg (i lo : Nat) := pN i * lo^2 / (2^35 * unitR^2)

theorem lag_pair_limit : each (fun k => each (fun l =>
    decide (scaleK k * scaleK l * lagN (k+l) 0 ≤ 2000000000 * 100^2 * lagDen))
    7) 7 = true := by decide +kernel

theorem lag_single_limit : each (fun l =>
    decide (scaleK l * lagN l 0 ≤ 2000000000 * 100 * lagDen)) 7 = true := by decide +kernel

def hermN (lo : Nat) :=
  total (fun i => total (fun k => scaleK k * pref i * lagN k (arg i lo)) 7) 8

def hermDen := unitR * 100 * 10000 * lagDen

def yukN (lo : Nat) := if lo < unitR then 50000000 else if lo < 32*unitR then 784 else 1

def allowance (lo hi : Nat) := 4 * 3 * hi * hermN lo + (yukN lo + 4) * hermDen

def panelCheck (lo : Nat) (w : Window) :=
  decide (0 < w.den) && decide (w.hi ≤ 768 * unitR) &&
  decide (w.den * (4*hermDen + 2*2^25*allowance lo w.hi) ≤ w.num * (4*hermDen) * (2^25)^3)

def allPanels (lo : Nat) : List Window → Bool
  | [] => true
  | w :: ws => panelCheck lo w && allPanels w.hi ws

theorem panels_ok : allPanels 0 windows = true := by decide +kernel

end Stage7C
