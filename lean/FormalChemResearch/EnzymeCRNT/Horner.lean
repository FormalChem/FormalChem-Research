module

@[expose] public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

-- Sparse Horner expansion. A branch denotes a + Xᵢ b. Evaluation is valid
-- for every tree, including an unsorted tree or one with redundant zero nodes.
inductive Tree where
  | num : Int → Tree
  | node : Nat → Tree → Tree → Tree

namespace Tree

def scale (c : Int) : Tree → Tree
  | num z => num (c*z)
  | node i a b => node i (scale c a) (scale c b)

def shift (i : Nat) : Tree → Tree
  | num z => node i (num 0) (num z)
  | node j a b =>
    if j < i then node j (shift i a) (shift i b) else node i (num 0) (node j a b)

def addConst (c : Int) : Tree → Tree
  | num z => num (c+z)
  | node i a b => node i (addConst c a) b

def merge (i : Nat) (a b : Tree) (lo hi : Tree → Tree) : Tree → Tree
  | num z => node i (addConst z a) b
  | node j c d =>
    if j < i then node j (merge i a b lo hi c) d
    else if i < j then node i (lo (node j c d)) b
    else node i (lo c) (hi d)

def add : Tree → Tree → Tree
  | num z => if z = 0 then id else addConst z
  | node i a b => merge i a b (add a) (add b)

def mul : Tree → Tree → Tree
  | num z => if z = 0 then fun _ => num 0 else if z = 1 then id else scale z
  | node i a b => fun x => add (mul a x) (shift i (mul b x))

def nonneg : Tree → Bool
  | num z => decide (0 ≤ z)
  | node _ a b => nonneg a && nonneg b

def strict : Tree → Bool
  | num z => decide (0 < z)
  | node _ a b => strict a || strict b

def X (i : Nat) := node i (num 0) (num 1)
instance : Add Tree := ⟨add⟩
instance : Mul Tree := ⟨mul⟩
instance : Sub Tree := ⟨fun a b => add a (scale (-1) b)⟩

def low : Tree → Tree
  | num z => num z
  | node _ a _ => a

def high : Tree → Tree
  | num _ => num 0
  | node _ _ b => b

theorem join (p : Tree) (hl : nonneg p.low = true) (hh : nonneg p.high = true) :
    nonneg p = true := by
  cases p with
  | num => exact hl
  | node => exact Bool.and_eq_true_iff.mpr ⟨hl,hh⟩
