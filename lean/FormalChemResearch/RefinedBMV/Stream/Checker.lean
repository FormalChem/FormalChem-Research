module

public import FormalChemResearch.RefinedBMV.Stream.Group
public import FormalChemResearch.RefinedBMV.Tail.Charges

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Stream
open Radix Newton Sweep

abbrev Batch := List (ℕ × Slice)

def entry (xs ys : Axis) (i j : ℕ) (z : ℕ × Slice) : Piece :=
  ⟨z.1/6,z.1%6,5-(z.1/6+z.1%6),loadAt i j (nth (stream (width xs ys) ys z.2) j)⟩

def verify (xs ys : Axis) (i : ℕ) (g : Region) (plan : ℕ → Cut) (l : Batch) :=
  (List.range ys.length).all fun j =>
    Nat.ble j 3 || g i j || inspect (layout xs ys) (plan j) (l.map (entry xs ys i j))

def Done (xs ys : Axis) (p : Panel) (g : Region) (i : ℕ) :=
  ∀ j < ys.length, 4 ≤ j → g i j = false →
    ∀ M s v w : ℝ, 0 ≤ M → 0 ≤ s → 0 ≤ v → 0 ≤ w → 0 ≤ sample p (adjusted M xs ys i j) s v w

def Valid (xs ys : Axis) (p : Panel) (i : ℕ) (l : Batch) :=
  ∀ z ∈ l, Projects p xs ys i z.1 z.2

variable {xs ys : Axis} {i j : ℕ} {p : Panel} {l : Batch} {g : Region}

theorem emit (M : ℝ) (hj : j < ys.length) (hl : Valid xs ys p i l) :
    Encodes (layout xs ys) M (l.map (entry xs ys i j))
      (fun s v w => ((l.map Prod.fst).map fun m =>
        powerAt m (2*coefficient M xs ys i j p m) s v w).sum) := by
  induction l with
  | nil => exact Encodes.nil
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Encodes.cons (hl a (by simp) j hj M) (ih fun z hz => hl z (by simp [hz]))

theorem done_of_verify (hp : complete p = true) (he : l.map Prod.fst = keys)
    (hl : Valid xs ys p i l) {plan : ℕ → Cut} (ok : verify xs ys i g plan l = true) :
    Done xs ys p g i := by
  intro j hj hj₀ h M s v w hM hs hv hw
  have e := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true,Nat.ble_eq,h,inspect] at e
  have r := emit M hj hl
  rw [he] at r
  have t : 0 ≤ (keys.map fun n => powerAt n (2*coefficient M xs ys i j p n) s v w).sum := by
    rcases e with ((h'|h')|h'|h')
    · omega
    · cases h'
    · exact direct r hM h' hs hv hw
    · exact box_sound r hM h' hs hv hw
  rw [regroup M xs ys i j p hp s v w] at t
  linarith

theorem Valid.cons {m : ℕ} {z : Slice}
    (h : Projects p xs ys i m z) (t : Valid xs ys p i l) : Valid xs ys p i ((m,z)::l) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact h
  · exact t a ha

theorem Valid.nil : Valid xs ys p i [] := by simp [Valid]

end FormalChemResearch.RefinedBMV.Stream
