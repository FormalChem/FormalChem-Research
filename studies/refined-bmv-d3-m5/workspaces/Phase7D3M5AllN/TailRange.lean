import TailSource

namespace RefinedBMV.Phase7H.Newton.Sweep

def Range (p : Nat → Prop) (a b : Nat) := ∀ i, a ≤ i → i < b → p i

theorem Range.join {p : Nat → Prop} {a b c : Nat}
    (h : Range p a b) (g : Range p b c) : Range p a c := by
  intro i ha hc
  by_cases hl : i < b
  · exact h i ha hl
  · exact g i (by omega) hc

theorem Range.of_all {p : Nat → Bool} {a b : Nat}
    (h : (List.range' a (b-a)).all p = true) : Range (fun i => p i = true) a b := by
  intro i ha hb
  exact List.all_eq_true.mp h i (by simp; omega)

def verifyColumn (f : Format) (ys : List Nat) (exclude : Nat → Nat)
    (a : List (Nat × List Int)) (i : Nat) :=
  check ys (mask f.base f.count) (exclude i) (column a i)

def Segment (B : Nat) (xs : List Nat) (s : Slice) (a : List (Nat × List Int)) :=
  coverX B xs s = true ∧ bands B xs s = a

theorem Segment.join {B : Nat} {xs : List Nat} {s : Slice} {a : List (Nat × List Int)}
    (k : Nat) (h : Segment B xs (s.take k) (a.take k))
    (g : Segment B xs (s.drop k) (a.drop k)) :
    Segment B xs s a := by
  rw [← List.take_append_drop k s, ← List.take_append_drop k a]
  simp only [Segment, coverX, bands, List.all_append, Bool.and_eq_true, List.map_append] at *
  exact ⟨⟨h.1,g.1⟩,by rw [h.2,g.2]⟩

theorem Segment.of_check {B : Nat} {xs : List Nat} {s : Slice} {a : List (Nat × List Int)}
    (h : (coverX B xs s && bands B xs s == a) = true) : Segment B xs s a := by
  simpa [Segment] using h

theorem fragments_join {s : Table} {a : Stream} (k : Nat)
    (h : fragments (s.take k) = a.take k)
    (g : fragments (s.drop k) = a.drop k) : fragments s = a := by
  rw [← List.take_append_drop k s, ← List.take_append_drop k a]
  unfold fragments at *
  rw [List.map_append, h, g]

end RefinedBMV.Phase7H.Newton.Sweep
