module

public import FormalChemResearch.RefinedBMV.Tail.Boundary
public import FormalChemResearch.RefinedBMV.Certificates.UnitCharts

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Radix

structure Block where
  coeff : ℤ
  d : ℕ
  l : ℕ
  a : ℕ
  b : ℕ
  g : ℕ
  h : ℕ
  k : ℕ
  x : ℕ
  y : ℕ

def sub (p q : Packed) : Packed :=
  ⟨p.raw-q.raw,p.mass+q.mass,max p.dx q.dx,max p.dy q.dy⟩

def node (x j : ℕ) := (x,51*x+5*j)

def fall (f : Format) (u : ℕ × ℕ) : Axis → Packed
  | [] => atom f 1 0 0
  | r::rs =>
    times (plus (atom f ((u.1:ℤ)-r.1) 1 0) (atom f ((u.2:ℤ)-r.2) 0 0)) (fall f u rs)

def diff (p : ℕ → Packed) : ℕ → ℕ → Packed
  | 0, j => p j
  | d+1, j => sub (diff p d (j+1)) (diff p d j)

def side (f : Format) (xs : Axis) (x d j : ℕ) :=
  diff (fun n => fall f (node x n) xs) d j

def pre (f : Format) (l : ℕ) : ℕ → Packed
  | 0 => atom f 1 0 0
  | d+1 => times (pre f l d) (plus (atom f (51+l+d+1:ℕ) 0 0) (atom f 1 1 0))

def block (f : Format) (xs ys : Axis) (z : Block) :=
  let c := times (atom f (z.coeff*(24/z.d.factorial:ℕ)) 0 0) (pre f z.l z.d)
  let X := side f xs z.x z.a
  let Y := side f ys z.y z.b
  times c (diff (fun j => times (X (z.b+z.h+j)) (Y (z.k+j))) z.g 0)

def project (f : Format) (xs ys : Axis) : List Block → Packed
  | [] => atom f 0 0 0
  | z::zs => plus (block f xs ys z) (project f xs ys zs)

def line (f : Format) (xs ys : Axis) (data : ℕ → List Block) (g : Grid) (i j : ℕ) :=
  checkGrid f (fun u => project f (xs.take i) (ys.take j) (data u)) g


noncomputable section
open Finset

theorem sub_rep {f : Format} {M a b : ℝ} {p q : Packed}
    (hp : Represents f p M 0 a) (hq : Represents f q M 0 b) :
    Represents f (sub p q) M 0 (a-b) := by
  simpa [plus,times,Radix.atom,sub,sub_eq_add_neg] using
    hp.add ((atom_rep f M 0 (-1) 0 0).mul hq)

theorem fall_rep (f : Format) (M : ℝ) (u : ℕ × ℕ) (xs : Axis) :
    Represents f (fall f u xs) M 0 ((xs.map fun r => value M u - value M r).prod) := by
  induction xs with
  | nil => simpa [fall] using atom_rep f M 0 1 0 0
  | cons r rs ih =>
    rw [fall,List.map_cons,List.prod_cons]
    refine Represents.mul ?_ ih
    convert (atom_rep f M 0 ((u.1:ℤ)-r.1) 1 0).add (atom_rep f M 0 ((u.2:ℤ)-r.2) 0 0) using 1
    simp [value]
    ring

def delta (p : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0,j => p j
  | d+1,j => delta p d (j+1) - delta p d j

theorem diff_rep {f : Format} {M : ℝ} {p : ℕ → Packed} {v : ℕ → ℝ}
    (h : ∀ j, Represents f (p j) M 0 (v j)) (d j : ℕ) :
    Represents f (diff p d j) M 0 (delta v d j) := by
  induction d generalizing j with
  | zero => exact h j
  | succ d ih => exact sub_rep (ih _) (ih _)

def wing (M : ℝ) (xs : Axis) (i x d j : ℕ) :=
  delta (fun n => pivot (value M (node x n)) (xs.map (value M)) i) d j

theorem side_rep (f : Format) (M : ℝ) (xs : Axis) (i x d j : ℕ) :
    Represents f (side f (xs.take i) x d j) M 0 (wing M xs i x d j) := by
  refine diff_rep (fun n => ?_) d j
  simpa only [pivot,← List.map_take,List.map_map,Function.comp_def] using
    fall_rep f M (node x n) (xs.take i)

theorem pre_rep (f : Format) (M : ℝ) (l d : ℕ) :
    Represents f (pre f l d) M 0 (Clearing.rising (51+M+l) d) := by
  induction d with
  | zero => simpa [pre,Clearing.rising] using atom_rep f M 0 1 0 0
  | succ d ih =>
    rw [pre,Clearing.rising]
    refine ih.mul ?_
    convert (atom_rep f M 0 (51+l+d+1:ℕ) 0 0).add (atom_rep f M 0 1 1 0) using 1
    simp
    ring

def factor (N : ℝ) (z : Block) :=
  (z.coeff:ℝ)*(24/z.d.factorial:ℕ)*Clearing.rising (N+z.l) z.d

def slice (M : ℝ) (xs ys : Axis) (i j : ℕ) (z : Block) :=
  factor (51+M) z * delta (fun r =>
    wing M xs i z.x z.a (z.b+z.h+r) * wing M ys j z.y z.b (z.k+r)) z.g 0

theorem block_rep (f : Format) (M : ℝ) (xs ys : Axis) (i j : ℕ) (z : Block) :
    Represents f (block f (xs.take i) (ys.take j) z) M 0 (slice M xs ys i j z) := by
  refine Represents.mul (Represents.mul ?_ (pre_rep f M z.l z.d)) ?_
  · simpa only [Int.cast_mul,Int.cast_natCast,pow_zero,mul_one] using atom_rep f M 0 (z.coeff*(24/z.d.factorial:ℕ)) 0 0
  · exact diff_rep (fun r => (side_rep f M xs i z.x z.a (z.b+z.h+r)).mul
      (side_rep f M ys j z.y z.b (z.k+r))) z.g 0

def weight (M : ℝ) (xs ys : Axis) (i j : ℕ) (bs : List Block) :=
  (bs.map (slice M xs ys i j)).sum

theorem project_rep (f : Format) (M : ℝ) (xs ys : Axis) (i j : ℕ) (bs : List Block) :
    Represents f (project f (xs.take i) (ys.take j) bs) M 0 (weight M xs ys i j bs) := by
  induction bs with
  | nil => simpa [project,weight] using atom_rep f M 0 0 0 0
  | cons z zs ih => exact (block_rep f M xs ys i j z).add ih

end
end FormalChemResearch.RefinedBMV.Sweep
