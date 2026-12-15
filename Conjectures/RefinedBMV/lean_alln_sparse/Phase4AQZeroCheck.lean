import Phase4AQZeroWords
import Phase4AZeroCheck
namespace RefinedBMV.AllNCubic.Interior

def phase4aQWord (i : Nat) := if i<139273 then Phase4ACommonTermsWord i else phase4aChartZeroWord (i-139273)

def qCheckGroup : Nat → List (Phase4AGroup × Phase4AAtom) → Bool
  | _, [] => true
  | start, x :: xs => phase4aMatchesGroup (phase4aChartZeroWord start) x &&
      qCheckGroup (start+1) xs

theorem qCheckGroup_append (start : Nat) (xs ys : List (Phase4AGroup × Phase4AAtom)) :
    qCheckGroup start (xs++ys) =
      (qCheckGroup start xs && qCheckGroup (start+xs.length) ys) := by
  induction xs generalizing start with
  | nil => simp [qCheckGroup]
  | cons x xs ih =>
    simp only [List.cons_append,qCheckGroup,ih,List.length_cons,Bool.and_assoc]
    rw [show start+1+xs.length = start+(xs.length+1) by omega]

theorem qCheckGroup_at {start : Nat} {xs : List (Phase4AGroup × Phase4AAtom)}
    (ok : qCheckGroup start xs = true) (i : Nat) (hi : i < xs.length) :
    phase4aMatchesGroup (phase4aChartZeroWord (start+i)) xs[i] = true := by
  induction xs generalizing start i with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases i with
    | zero => simpa using head
    | succ i =>
      simpa [Nat.add_assoc,Nat.add_comm 1 i] using
        ih (start := start+1) tail i (by simpa using hi)

def qGroupChart (gs : List Phase4AGroup) :=
  gs.flatMap fun g => g.chart.map fun a => (g,a)

structure QChartWindow (start len : Nat) (gs : List Phase4AGroup) : Prop where
  size : (qGroupChart gs).length = len
  valid : qCheckGroup start (qGroupChart gs) = true

theorem QChartWindow.join {s n m : Nat} {xs ys : List Phase4AGroup}
    (a : QChartWindow s n xs) (b : QChartWindow (s+n) m ys) :
    QChartWindow s (n+m) (xs++ys) := by
  have eq : qGroupChart (xs++ys) = qGroupChart xs ++ qGroupChart ys :=
    List.flatMap_append
  constructor
  · rw [eq,List.length_append,a.size,b.size]
  · rw [eq,qCheckGroup_append,a.size,a.valid,b.valid]; rfl

end RefinedBMV.AllNCubic.Interior
