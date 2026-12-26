module

public import FormalChemResearch.RefinedBMV.Tail.Area
public import FormalChemResearch.RefinedBMV.Tail.Uniqueness

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton

abbrev Region := ℕ → ℕ → Bool

def funded (g : Region) (qs : List Allocation) := qs.all fun z =>
  g (z.move.k-1) z.move.left && g (z.move.k+1) z.move.right && g z.move.k z.move.j

def Outside (xs ys : Axis) (p : Panel) (g : Region) :=
  ∀ k < xs.length, 4 ≤ k → ∀ l < ys.length, 4 ≤ l → g k l = false →
    ∀ M s v w : ℝ, 0 ≤ M → 0 ≤ s → 0 ≤ v → 0 ≤ w → 0 ≤ sample p (adjusted M xs ys k l) s v w

theorem outside_charge {g : Region} {qs : List Allocation} (h : funded g qs = true)
    {k l : ℕ} (e : g k l = false) (x : Fin 4 → ℝ) :
    (qs.map (change x)).sum k l = 0 := by
  have dis (a b : ℕ) (ht : g a b = true) (z : ℝ) : Newton.atom a b z k l = 0 := by
    unfold Newton.atom
    split
    · rename_i he
      obtain ⟨rfl,rfl⟩ := he
      simp [ht] at e
    · rfl
  induction qs with
  | nil => rfl
  | cons a qs ih =>
    simp only [funded,List.all_cons,Bool.and_eq_true] at h
    simp only [List.map_cons,List.sum_cons,Pi.add_apply,ih h.2,add_zero,change,Pi.sub_apply]
    rw [dis _ _ h.1.1.1,dis _ _ h.1.1.2,dis _ _ h.1.2]
    ring

theorem remove_funded {g : Region} {qs : List Allocation} {xs ys : Axis} {p : Panel}
    (h : funded g qs = true) (hp : ∀ k l, g k l = true → Interior xs ys p qs k l)
    (ho : Outside xs ys p g) : Inside xs ys p qs := by
  intro k hk h₀ l hl h₁
  cases hkl : g k l with
  | true => exact hp k l hkl
  | false =>
    intro M s v w hM hs hv hw
    rw [outside_charge h hkl]
    exact ho k hk h₀ l hl h₁ hkl M s v w hM hs hv hw

end FormalChemResearch.RefinedBMV.Sweep
