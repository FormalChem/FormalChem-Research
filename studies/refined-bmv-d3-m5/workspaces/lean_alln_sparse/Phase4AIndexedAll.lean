namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip
variable {α : Type}

def indexedAll (f : Nat → α → Bool) : Nat → List α → Bool
  | _,[] => true
  | s,x::xs => f s x && indexedAll f (s+1) xs

private theorem indexed_append (f : Nat → α → Bool) (s : Nat) (xs ys : List α) :
    indexedAll f s (xs++ys) = (indexedAll f s xs && indexedAll f (s+xs.length) ys) := by
  induction xs generalizing s with
  | nil => simp [indexedAll]
  | cons a xs ih =>
    simp only [List.cons_append,indexedAll,ih,List.length_cons,Bool.and_assoc]
    rw [show s+1+xs.length=s+(xs.length+1) by omega]

structure CheckedRange (f : Nat → α → Bool) (s n : Nat) (xs : List α) : Prop where
  length : xs.length=n
  checked : indexedAll f s xs=true

theorem CheckedRange.join {f : Nat → α → Bool} {s n m : Nat} {xs ys : List α}
    (a : CheckedRange f s n xs) (b : CheckedRange f (s+n) m ys) : CheckedRange f s (n+m) (xs++ys) := by
  constructor
  · rw [List.length_append,a.length,b.length]
  · rw [indexed_append,a.length,a.checked,b.checked]; rfl

theorem indexed_at {f : Nat → α → Bool} {s : Nat} {xs : List α}
    (ok : indexedAll f s xs=true) (i : Nat) (hi : i<xs.length) : f (s+i) xs[i]=true := by
  induction xs generalizing s i with
  | nil => simp at hi
  | cons a xs ih =>
    obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp ok
    cases i with
    | zero => simpa using hh
    | succ j =>
      simpa [Nat.add_assoc,Nat.add_comm 1 j] using ih ht j (by simpa using hi)

end RefinedBMV.AllNCubic.Interior.Phase4AStrip
