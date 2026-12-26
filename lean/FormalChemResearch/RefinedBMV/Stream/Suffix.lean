module

public import FormalChemResearch.RefinedBMV.Stream.Tables

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Stream
open Newton Radix Sweep

def straight (xs ys : Axis) (i k : ℕ) (z : ℕ × Slice) :=
  (List.range ys.length).all fun j =>
    Nat.blt j k || accept (layout xs ys) (entry xs ys i j z).p

def strong (xs ys : Axis) (i k : ℕ) (l : Batch) := l.all (straight xs ys i k)

def initial (xs ys : Axis) (i k : ℕ) (g : Region) (plan : ℕ → Cut) (l : Batch) :=
  (List.range k).all fun j =>
    Nat.ble j 3 || g i j || inspect (layout xs ys) (plan j) (l.map (entry xs ys i j))

variable {p : Panel} {u : Tables} {xs ys : Axis} {g : Region} {l : Batch} {i k : ℕ}

theorem strong.cons {z : ℕ × Slice} (h : straight xs ys i k z = true)
    (t : strong xs ys i k l = true) : strong xs ys i k (z::l) = true := by
  unfold strong at *
  simp [h,t]

theorem Prepared.split (h : Prepared xs ys p u) {plan : ℕ → Cut}
    (e : (materialize xs ys i u == l) = true)
    (lo : initial xs ys i k g plan l = true) (hi : strong xs ys i k l = true) :
    Done xs ys p g i := by
  apply h.finish (plan := plan) e
  apply List.all_eq_true.mpr
  intro j hj
  rcases lt_or_ge j k with b|b
  · exact List.all_eq_true.mp lo j (List.mem_range.mpr b)
  simp only [inspect,Bool.or_eq_true]
  right
  left
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  have good := List.all_eq_true.mp (List.all_eq_true.mp hi z hz) j hj
  rw [Bool.or_eq_true] at good
  exact good.resolve_left (by simp [Nat.blt_eq,b])

end FormalChemResearch.RefinedBMV.Stream
