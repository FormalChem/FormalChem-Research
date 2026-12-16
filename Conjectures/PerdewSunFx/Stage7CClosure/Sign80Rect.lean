import Stage7CClosure.Sign80MeshTable
import Stage7CClosure.Sign80Charts

namespace Stage7C.Sign80.Lobatto
open Phase
set_option exponentiation.threshold 4096

/-- Axis parameters m and n are degrees. The grid has (m+1)(n+1) nodes. -/
structure Tile where
  data : Data
  n : Nat
  top : Nat
  tolerance : Nat
  left : Nat
  right : Nat

def binom (m k : Nat) := factorial m / (factorial k * factorial (m-k))
def basis (m i k : Nat) :=
  let x := unitNode m i
  let b := (mul (powers x k) (powers (one.sub x) (m-k))).scale (binom m k)
  (b.lo.toNat / 2^96,(b.hi.toNat+2^96-1) / 2^96)

def collocate (m : Nat) (p : Tile) (i j : Nat) :=
  let b := basis m i
  let row := fun l =>
    (total (fun k => Phase.control p.data.panel k l * (b k).1) (m+1),
     total (fun k => Phase.control p.data.panel k l * (b k).2) (m+1))
  let s := basis p.n j
  let lo := total (fun l => (row l).1 * (s l).1) (p.n+1)
  let hi := total (fun l => (row l).2 * (s l).2) (p.n+1)
  Signed.Range.mk (lo/2^176 : Nat) ((hi+2^176-1)/2^176 : Nat)

def axisT (a b m i : Nat) := regular (rat a (2^31)) (rat b (2^31)) m i
def axisU (p : Tile) (j : Nat) :=
  regular (rat p.data.lo (2^17)) (rat p.data.cell.hi (2^17)) p.n j

def onNet (m : Nat) (p : Tile) :=
  each (fun k => each (fun l => Nat.ble (p.top*2^60) (Phase.control p.data.panel k l))
    (p.n+1)) (m+1)

def checkNode (w : Packed.Row) (m i : Nat) (p : Tile) (j : Nat) :=
  let u := axisU p j
  let z := (Packed.smooth w (narrow u)).sub (narrow (Packed.fee w.t p.data.panel.prices u))
  let diff := z.add (narrow (collocate m p i j))
  Packed.smallArg (narrow u) && Nat.ble diff.radius p.tolerance

def batch (w : Packed.Row) (m i : Nat) (ps : List Tile) :=
  ps.all fun p => each (checkNode w m i p) (p.n+1)

def k (m : Nat) := if m == 16 then 4 else 5

def charge (a b m : Nat) (p : Tile) :=
  let c := p.data.lo
  let d := p.data.cell.hi
  let r := max (7/4000:Rat) ((c:Rat)/2^17/2)
  let t := ((b:Rat)/2^31 - (a:Rat)/2^31)/(4*((a:Rat)/2^31/2))
  let u := ((d:Rat)/2^17 - (c:Rat)/2^17)/(4*r)
  let M := Mass.upper (Mass.budget b) c d
  let x := (k m:Rat)*M*t^(m+1)
  let y := (k p.n:Rat)*M*u^(p.n+1)
  decide (min (x + 4*y) (y + 4*x) + 16*((p.tolerance:Rat)/2^80) ≤ (p.top:Rat)/2^52)

def checks (a b m : Nat) (ps : List Tile) :=
  ps.all fun p => p.n ∈ orders && decide (1 ≤ p.n) &&
    Packed.prices a b p.data p.left p.right && onNet m p && charge a b m p

def ValidRow (a b m : Nat) (ps : List Tile) (i : Nat) : Prop :=
  ∃ (v : Vector.Matrices) (w : Packed.Row), Vector.agrees (axisT a b m i) v = true ∧
    admissible (axisT a b m i) = true ∧
    Packed.verified (rounded (Vector.restore (axisT a b m i) v)) w = true ∧ batch w m i ps = true

theorem batch_append {w : Packed.Row} {m i : Nat} {xs ys : List Tile}
    (h : batch w m i xs = true) (g : batch w m i ys = true) : batch w m i (xs ++ ys) = true := by
  rw [batch,List.all_append]; exact Bool.and_eq_true_iff.mpr ⟨h,g⟩

theorem checks_append {a b m : Nat} {xs ys : List Tile}
    (h : checks a b m xs = true) (g : checks a b m ys = true) : checks a b m (xs ++ ys) = true := by
  rw [checks,List.all_append]; exact Bool.and_eq_true_iff.mpr ⟨h,g⟩

end Stage7C.Sign80.Lobatto
