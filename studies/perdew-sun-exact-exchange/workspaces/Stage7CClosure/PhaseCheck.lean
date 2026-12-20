import Stage7CClosure.PhaseRows

namespace Stage7C.Phase
set_option exponentiation.threshold 1024

/-- The net stores the negatives of the Bernstein ordinates, with 112
fractional bits. Every row is 17 unsigned 160-bit coordinates. -/
structure Panel where
  c : Nat
  d : Nat
  top : Nat
  prices : Prices
  net : Array Nat

def control (p : Panel) (k l : Nat) := limb (p.net[k]?.getD 0) 160 l

def binom (k : Nat) := factorial 16 / (factorial k * factorial (16-k))

def basis (i k : Nat) :=
  let x := node i
  let b := (mul (powers x k) (powers (one.sub x) (16-k))).scale (binom k)
  (b.lo.toNat / 2^96,(b.hi.toNat+2^96-1) / 2^96)

def basisTable := tab 17 fun i => tab 17 (basis i)

def collocate (p : Panel) (i : Nat) :=
  let b := basisTable i
  let row := tab 17 fun l =>
    (total (fun k => control p k l * (b k).1) 17,
     total (fun k => control p k l * (b k).2) 17)
  tab 17 fun j =>
    let s := basisTable j
    let lo := total (fun l => (row l).1 * (s l).1) 17
    let hi := total (fun l => (row l).2 * (s l).2) 17
    Signed.Range.mk (lo/2^176 : Nat) ((hi+2^176-1)/2^176 : Nat)

def argT (a b i : Nat) := physical (rat a (2^31)) (rat b (2^31)) i
def argU (p : Panel) (j : Nat) := physical (rat p.c (2^17)) (rat p.d (2^17)) j

def admissible (a : Box) := decide (0 < a.lo) && decide (a.hi ≤ unit)
def onNet (p : Panel) := each (fun k => each
    (fun l => decide (p.top * 2^12 ≤ control p k l)) 17) 17

def rowCheck (r : Frame) (p : Panel) (i : Nat) :=
  let grid := collocate p i
  admissible r.t && each (fun j =>
    let diff := (residual r (argU p j) p.prices).add (grid j)
    decide (diff.radius ≤ 2^160)) 17

def check (a b : Nat) (ps : List Panel) :=
  let frames := tab 17 fun i => frame (argT a b i)
  ps.all fun p => onNet p && each (fun i => rowCheck (frames i) p i) 17

end Stage7C.Phase
