import Mathlib

namespace W4_CoupledCluster.Stage11CCSD

/-! Lexicographic exterior coordinates, with the deleted hole placed last. -/

private def subsets : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (subsets k xs).map (x :: ·) ++ subsets (k + 1) xs

private def basis (n k : ℕ) := subsets k (List.range n)
private def inversions : List ℕ → ℕ
  | [] => 0
  | x :: ys => ys.countP (· < x) + inversions ys
private def permSign (xs : List ℕ) : ℤ := (-1) ^ inversions xs
private def remaining (n : ℕ) (xs : List ℕ) := (List.range n).filter (fun i => !xs.contains i)

private def coord (x : Fin 90 → ℤ) (h w : List ℕ) : ℤ :=
  x (Fin.ofNat 90 ((basis 4 2).idxOf h * 15 + (basis 6 2).idxOf w))

def z511FiberMatrix (x : Fin 90 → ℤ) : Matrix (Fin 60) (Fin 60) ℤ :=
  Matrix.of fun i j =>
    let a := i.val / 15
    let b := j.val / 15
    let u := (basis 6 2)[i.val % 15]!
    let v := (basis 6 2)[j.val % 15]!
    if a = b ∨ u.any (v.contains ·) then 0 else
      let h := remaining 4 [a,b]
      let w := remaining 6 (u ++ v)
      permSign (h ++ [a,b]) * permSign (w ++ u ++ v) * coord x h w

/-- The 18 signed products in each coordinate of the divided square.
Choose the hole pair containing 0 to count each unordered partition once. -/
def q410 (x : Fin 90 → ℤ) (i : Fin 15) : ℤ :=
  let V := (basis 6 4)[i.val]!
  (((basis 4 2).filter (·.contains 0)).map fun h =>
    let g := remaining 4 h
    ((subsets 2 V).map fun u =>
      let w := V.filter (fun a => !u.contains a)
      permSign (h ++ g) * permSign (u ++ w) * coord x h u * coord x g w).sum).sum

def Z410 : Set (Fin 90 → ℤ) := {x | ∀ i, q410 x i = 0}

end W4_CoupledCluster.Stage11CCSD
