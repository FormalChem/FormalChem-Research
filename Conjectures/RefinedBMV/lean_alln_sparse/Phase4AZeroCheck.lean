import Phase4AReceiptBase
import Phase4AChartBase
namespace RefinedBMV.AllNCubic.Interior

def phase4aSignedCoefficient (w : Nat) : Int :=
  if (w >>> 35) % 2 = 0 then (w >>> 36 : Nat) else -((w >>> 36 : Nat):Int)

def phase4aMatchesGroup (w : Nat) (x : Phase4AGroup × Phase4AAtom) : Bool :=
  decide (phase4aWordDigit w 0 = x.1.m ∧ phase4aWordDigit w 1 = 0 ∧
    phase4aWordDigit w 2 = x.1.u ∧ phase4aWordDigit w 3 = x.2.v ∧
    phase4aWordDigit w 4 = x.1.y ∧ phase4aWordDigit w 5 = x.1.z+x.2.h ∧
    phase4aWordDigit w 6 = x.1.eps+x.2.h ∧ phase4aSignedCoefficient w = x.2.c)

def phase4aCheckGroup : Nat → List (Phase4AGroup × Phase4AAtom) → Bool
  | _, [] => true
  | start, x :: xs => phase4aMatchesGroup (phase4aZeroWord start) x &&
      phase4aCheckGroup (start+1) xs

theorem phase4aCheckGroup_append (start : Nat) (xs ys : List (Phase4AGroup × Phase4AAtom)) :
    phase4aCheckGroup start (xs++ys) =
      (phase4aCheckGroup start xs && phase4aCheckGroup (start+xs.length) ys) := by
  induction xs generalizing start with
  | nil => simp [phase4aCheckGroup]
  | cons x xs ih =>
    simp only [List.cons_append,phase4aCheckGroup,ih,List.length_cons,Bool.and_assoc]
    rw [show start+1+xs.length = start+(xs.length+1) by omega]

theorem phase4aCheckGroup_at {start : Nat} {xs : List (Phase4AGroup × Phase4AAtom)}
    (ok : phase4aCheckGroup start xs = true) (i : Nat) (hi : i < xs.length) :
    phase4aMatchesGroup (phase4aZeroWord (start+i)) xs[i] = true := by
  induction xs generalizing start i with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases i with
    | zero => simpa using head
    | succ i =>
      simpa [Nat.add_assoc,Nat.add_comm 1 i] using
        ih (start := start+1) tail i (by simpa using hi)

def phase4aGroupRaw (gs : List Phase4AGroup) :=
  gs.flatMap fun g => g.raw.map fun a => (g,a)

structure Phase4AGroupWindow (start len : Nat) (gs : List Phase4AGroup) : Prop where
  size : (phase4aGroupRaw gs).length = len
  valid : phase4aCheckGroup start (phase4aGroupRaw gs) = true

theorem Phase4AGroupWindow.join {s n m : Nat} {xs ys : List Phase4AGroup}
    (a : Phase4AGroupWindow s n xs) (b : Phase4AGroupWindow (s+n) m ys) :
    Phase4AGroupWindow s (n+m) (xs++ys) := by
  have eq : phase4aGroupRaw (xs++ys) = phase4aGroupRaw xs ++ phase4aGroupRaw ys :=
    List.flatMap_append
  constructor
  · rw [eq,List.length_append,a.size,b.size]
  · rw [eq,phase4aCheckGroup_append,a.size,a.valid,b.valid]; rfl

end RefinedBMV.AllNCubic.Interior
