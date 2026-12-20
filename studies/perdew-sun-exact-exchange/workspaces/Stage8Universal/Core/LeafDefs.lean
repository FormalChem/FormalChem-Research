import Stage8Universal.Core.Gram

namespace Stage8Universal.Core

structure Box where
  r : Nat
  t : Nat
  u : Nat
  v : Nat
  inv : Bool

abbrev Table := Nat → Nat → Int

def atPrev (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k+1 => f k

/-- Degree elevation after multiplication by a linear Bernstein polynomial. -/
def linearNum (n : Nat) (l r : Int) (a : Nat → Int) (k : Nat) :=
  (n+1-k : Nat) * l * a k + (k:Int) * r * atPrev a k

def linear (n : Nat) (l r d : Int) (a : Nat → Int) (k : Nat) :=
  linearNum n l r a k / (((n+1:Nat):Int)*d)

def base (n err : Nat) (box : Box) (g : Table) : Table :=
  let h (j i : Nat) := linear n (Q-(box.r:Int)) (Q-(box.t:Int)) Q
    (fun k => -(g k j + B + err)) i
  let f (i j : Nat) := linear (n+1) (Q+(box.r:Int)) (Q+(box.t:Int)) Q (h j) i
  fun i j =>
    let z := linearNum n (if box.inv then box.u else Q) (if box.inv then box.v else Q) (f i) j
    let q := (n+1)*Q
    let m := if box.inv then q else (n+1-j)*box.u+j*box.v
    (3*z + 2*(B:Int)*m) / (3*(q:Int))

def halve (f : Nat → Int) (k : Nat) := (f k + f (k+1)) / 2

def midpoint (f : Nat → Int) : Nat → Nat → Int
  | 0 => f
  | n+1 => halve (midpoint f n)

def subdivide (n : Nat) (f : Nat → Int) (right : Bool) (i : Nat) :=
  if right then midpoint f (n-i) i else midpoint f i 0

def split (n : Nat) (a : Table) (vertical right : Bool) : Table :=
  if vertical then fun i => subdivide (n+1) (a i) right
  else fun i j => subdivide (n+2) (fun k => a k j) right i

def elevateSum (n d : Nat) (a : Nat → Int) (i : Nat) : Nat → Int
  | 0 => 0
  | k+1 =>
    let term := if k ≤ i && d-k ≤ n-i then
      ((binom i k * binom (n-i) (d-k):Nat):Int)*a k else 0
    term + elevateSum n d a i k

def clearDirect (n : Nat) (box : Box) (a : Nat → Int) : Nat → Nat → Int
  | 0 => a
  | k+1 => linear (n+k) box.u box.v box.v (clearDirect n box a k)

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => every f k && f k

def nonnegative (m n : Nat) (a : Table) :=
  every (fun i => every (fun j => decide (0 ≤ a i j)) (n+1)) (m+1)

def compareProfile (n : Nat) (b : Box) (a h : Table) : Bool :=
  let r := n+2
  let k := if b.inv then 0 else 8
  let s := n+1+k
  let d := if b.inv then 9 else 8
  let tmp (i j : Nat) := elevateSum r 10 (fun l => h l j) i 11 / (binom r 10 : Int)
  let line (i : Nat) := clearDirect (n+1) b (a i) k
  decide (10 ≤ r ∧ d ≤ s ∧ 0 < b.v) &&
    nonnegative r s (fun i j => line i j * (binom s d : Int) + elevateSum s d (tmp i) j (d+1))

theorem every_of_lt {f : Nat → Bool} {i n : Nat} (h : every f n = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [every, Bool.and_eq_true] at h
    by_cases he : i = n
    · exact he.symm ▸ h.2
    · exact ih h.1 (by omega)

end Stage8Universal.Core
