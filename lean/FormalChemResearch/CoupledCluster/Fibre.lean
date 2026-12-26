module

public import FormalChemResearch.CoupledCluster.Certificate

@[expose] public section
namespace FormalChemResearch.CoupledCluster.Fibre
open Certificate

/-- Lexicographic virtual orbital pairs. -/
def pairs : Fin 15 → ℕ × ℕ :=
  #v[(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),
    (2,3),(2,4),(2,5),(3,4),(3,5),(4,5)].get

def holes : Fin 6 → ℕ × ℕ := #v[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)].get

def sign (l : List ℕ) : ℤ :=
  if l.Pairwise (· ≠ ·) then
    (-1)^((l.tails.map fun t => match t with
      | [] => 0
      | a::as => (as.filter (· < a)).length).sum)
  else 0

/-- The complement is ordered increasingly before computing the parity. -/
def complement (n : ℕ) (l : List ℕ) := (List.range n).filter fun i => !(l.contains i)

def locate {n : ℕ} (p : Fin n → ℕ × ℕ) (l : List ℕ) : ℕ :=
  match l with
  | [a,b] => ((List.finRange n).map p).idxOf (a,b)
  | _ => n

def virtual (i j : Fin 15) : ℤ × ℕ :=
  let u := pairs i
  let v := pairs j
  let l := [u.1,u.2,v.1,v.2]
  let w := complement 6 l
  (sign (l ++ w), locate pairs w)

def hole (a b : ℕ) : ℤ × ℕ :=
  let w := complement 4 [a,b]
  (sign ([a,b] ++ w), locate holes w)

abbrev Base := Fin 90 → ℤ

def atPair (x : Base) (i j : ℕ) := if h : 15*i+j < 90 then x ⟨15*i+j,h⟩ else 0

def z511FiberMatrix (x : Base) : Matrix (Fin 60) (Fin 60) ℤ := Matrix.of fun i j =>
  let h := hole (i.val/15) (j.val/15)
  let v := virtual ⟨i.val%15, by omega⟩ ⟨j.val%15, by omega⟩
  h.1 * v.1 * atPair x h.2 v.2

/-- Choose the hole pair containing zero to count each partition only once. -/
def relation (x : Base) (w : Fin 15) : ℤ :=
  ((List.finRange 3).map fun a =>
    let h := hole 0 (a.val+1)
    ((List.finRange 15).map fun u =>
      let v := virtual w u
      h.1 * v.1 * atPair x a.val u.val * atPair x h.2 v.2).sum).sum

def OnBase (x : Base) := ∀ w, relation x w = 0

theorem check {n : ℕ} (P : Fin n → Fin n → Prop) [DecidableRel P]
    (h : (List.finRange n).all (fun i => (List.finRange n).all
      (fun j => decide (P i j))) = true) : ∀ i j, P i j := by
  intro i j
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))

end FormalChemResearch.CoupledCluster.Fibre
