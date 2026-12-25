module

public import Mathlib.Data.List.Basic

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.Certificates

/-- A row is a parent vector, with a fixed point only at its root.
The second field is the row incidence encoded in radix 16. -/
abbrev Row := List Nat × Nat
abbrev Network := List (List Nat)

def parents : Network → List (List Nat)
  | [] => [[]]
  | choices :: rest => choices.flatMap fun x => (parents rest).map (x :: ·)

def follow (p : List Nat) (i : Nat) : Nat → Nat
  | 0 => i
  | n + 1 => follow p (p[i]?.getD i) n

def rows (G : Network) (r : Nat) : List Row :=
  let n := G.length
  let ps := parents (G.set r [r])
  (ps.filter fun p => (List.range n).all fun i => follow p i n == r).map fun p =>
    (p, (p.zipIdx.map fun (j,i) => 16^(n*i+j)).sum)

/-- A distinct decomposition of the same two-row sum excludes uniqueness.
The fixed-point digits are common to both sides. -/
def allowed (a b : List Row) (x y : Row) : Bool :=
  a.all fun u => u.2 == x.2 || b.all fun v => u.2 + v.2 != x.2 + y.2

def extend (prev : List (List Row)) (next : List Row) (fs : List (List Row)) :=
  let masks := prev.map fun a => a.map fun x =>
    (next.filter fun y => allowed a next x y).map Prod.snd
  fs.flatMap fun f => (next.filter fun y =>
    ((prev.zip f).zip masks).all fun ((a,x),m) =>
      (m[a.idxOf x]?.getD []).contains y.2).map fun y => f ++ [y]

def candidates (rs : List (List Row)) : List (List Row) :=
  (rs.foldl (fun (s : List (List Row) × List (List Row)) r =>
    (s.1 ++ [r], extend s.1 r s.2)) ([], [[]])).2

/-- Each nibble gives one integer score plus a common offset of three.
All competitors in a row have the same number of terms. -/
def score (n : Nat) (L : List Nat) (p : List Nat) : Nat :=
  (p.zipIdx.map fun (j,i) => L[n*i+j]?.getD 0).sum

def dominates (rs : List (List Row)) (f : List Row) (L : List Nat) : Bool :=
  f.length == rs.length && L.length == rs.length ^ 2 &&
    (rs.zip f).all fun (row,x) =>
      row.contains x && row.all fun y => y == x ||
        score rs.length L y.1 < score rs.length L x.1

def check (G : Network) (counts : List Nat) (k : Nat) (packed : List Nat) : Bool :=
  let rs := (List.range G.length).map (rows G)
  let fs := candidates rs
  rs.map List.length == counts && fs.length == k &&
    fs.zipIdx.all fun (f,i) => dominates rs f (packed.map fun a => (a >>> (4*i)) % 16)

end FormalChemResearch.FancherHorowitz.Certificates
