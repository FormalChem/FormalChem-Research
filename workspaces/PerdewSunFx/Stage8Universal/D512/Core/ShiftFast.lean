import Stage8Universal.Core.CachedColumns

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0

/-- Accumulate positive and negative terms separately so that the running
    accumulator keeps a fixed sign. -/
def splitShift (k n : Nat) : List Int → Int × Int
  | [] => (0, 0)
  | x :: xs =>
    let r := splitShift k (n+1) xs
    if k ≤ n+4 then
      let t := x * (binom (n+4) k : Int)
      if 0 ≤ x then (t + r.1, r.2) else (r.1, t + r.2)
    else r

def cachedShiftS (k n : Nat) (xs : List Int) : Int :=
  let r := splitShift k n xs
  r.1 + r.2

theorem splitShift_sum (k : Nat) : ∀ (n : Nat) (xs : List Int),
    (splitShift k n xs).1 + (splitShift k n xs).2 = cachedShift k n xs := by
  intro n xs
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    unfold splitShift cachedShift
    split
    · split
      · dsimp only
        rw [Int.add_assoc, ih (n+1)]
      · dsimp only
        rw [Int.add_left_comm, ih (n+1)]
    · exact ih (n+1)

theorem cachedShiftS_eq (k n : Nat) (xs : List Int) :
    cachedShiftS k n xs = cachedShift k n xs :=
  splitShift_sum k n xs

def cachedColumnsS (d width wd : Nat) (ms : List Int) : Nat → List Int → Bool
  | _, [] => true
  | k, v :: vs =>
    cachedColumn d width wd (cachedShiftS k 0 ms) v (d+2) &&
      cachedColumnsS d width wd ms (k+1) vs

theorem cachedColumnsS_eq (d width wd : Nat) (ms : List Int) (k : Nat) (vs : List Int) :
    cachedColumnsS d width wd ms k vs = cachedColumns d width wd ms k vs := by
  induction vs generalizing k with
  | nil => rfl
  | cons v vs ih =>
    rw [cachedColumnsS, cachedColumns, cachedShiftS_eq, ih]

end Stage8Universal.D512
