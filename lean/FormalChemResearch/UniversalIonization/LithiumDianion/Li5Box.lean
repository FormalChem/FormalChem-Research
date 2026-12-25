module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.LithiumDianion

structure Li5Box where
  lo : Fin 5 → ℚ
  hi : Fin 5 → ℚ

def Li5Box.Mem (box : Li5Box) (r : Fin 5 → ℝ) : Prop :=
  ∀ i, (box.lo i : ℝ) ≤ r i ∧ r i ≤ (box.hi i : ℝ)

def Li5Box.root : Li5Box := ⟨fun _ => 0, fun _ => 700⟩

def Li5Box.mid (box : Li5Box) (i : Fin 5) : ℚ := (box.lo i + box.hi i) / 2

def Li5Box.normalize (box : Li5Box) : Li5Box :=
  let lo := box.lo
  let hi := box.hi
  ⟨![lo 0, max (lo 0) (lo 1), max (lo 0) (max (lo 1) (lo 2)), max (lo 0) (max (lo 1) (max (lo 2) (lo 3))), max (lo 0) (max (lo 1) (max (lo 2) (max (lo 3) (lo 4))))],
   ![min (hi 0) (min (hi 1) (min (hi 2) (min (hi 3) (hi 4)))), min (hi 1) (min (hi 2) (min (hi 3) (hi 4))), min (hi 2) (min (hi 3) (hi 4)), min (hi 3) (hi 4), hi 4]⟩

def Li5Box.child (box : Li5Box) (i : Fin 5) (m : ℚ) (upper : Bool) : Li5Box :=
  (if upper then ⟨Function.update box.lo i m, box.hi⟩
   else ⟨box.lo, Function.update box.hi i m⟩ : Li5Box).normalize

private theorem normalize_mem (box : Li5Box) (r : Fin 5 → ℝ)
    (hsort : Monotone r) (h : box.Mem r) : box.normalize.Mem r := by
  have lower (i j : Fin 5) (hij : i ≤ j) : (box.lo i : ℝ) ≤ r j :=
    (h i).1.trans (hsort hij)
  have upper (i j : Fin 5) (hij : i ≤ j) : r i ≤ (box.hi j : ℝ) :=
    (hsort hij).trans (h j).2
  intro i
  fin_cases i <;> simp [Li5Box.normalize, Rat.cast_max, Rat.cast_min, max_le_iff, le_min_iff]
  · exact ⟨lower 0 0 (by decide), ⟨upper 0 0 (by decide), ⟨upper 0 1 (by decide), ⟨upper 0 2 (by decide), ⟨upper 0 3 (by decide), upper 0 4 (by decide)⟩⟩⟩⟩⟩
  · exact ⟨⟨lower 0 1 (by decide), lower 1 1 (by decide)⟩, ⟨upper 1 1 (by decide), ⟨upper 1 2 (by decide), ⟨upper 1 3 (by decide), upper 1 4 (by decide)⟩⟩⟩⟩
  · exact ⟨⟨lower 0 2 (by decide), ⟨lower 1 2 (by decide), lower 2 2 (by decide)⟩⟩, ⟨upper 2 2 (by decide), ⟨upper 2 3 (by decide), upper 2 4 (by decide)⟩⟩⟩
  · exact ⟨⟨lower 0 3 (by decide), ⟨lower 1 3 (by decide), ⟨lower 2 3 (by decide), lower 3 3 (by decide)⟩⟩⟩, ⟨upper 3 3 (by decide), upper 3 4 (by decide)⟩⟩
  · exact ⟨⟨lower 0 4 (by decide), ⟨lower 1 4 (by decide), ⟨lower 2 4 (by decide), ⟨lower 3 4 (by decide), lower 4 4 (by decide)⟩⟩⟩⟩, upper 4 4 (by decide)⟩

theorem li5Box_child_cover (box : Li5Box) (i : Fin 5) (m : ℚ) (r : Fin 5 → ℝ)
    (hsort : Monotone r) (h : box.Mem r) :
    (box.child i m false).Mem r ∨ (box.child i m true).Mem r := by
  rcases le_total (r i) (m : ℝ) with hm | hm
  · left
    apply normalize_mem _ _ hsort
    intro j
    refine ⟨(h j).1, ?_⟩
    change r j ≤ ((Function.update box.hi i m j : ℚ) : ℝ)
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using hm
    · simpa only [Function.update_of_ne hj] using (h j).2
  · right
    apply normalize_mem _ _ hsort
    intro j
    refine ⟨?_, (h j).2⟩
    change ((Function.update box.lo i m j : ℚ) : ℝ) ≤ r j
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using hm
    · simpa only [Function.update_of_ne hj] using (h j).1

end AtomicIonization.LithiumDianion
