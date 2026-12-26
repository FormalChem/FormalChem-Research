module

public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Coordinate

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.LithiumDianion

private theorem screen_on_cell (C : ScreenCell) (hC : C ∈ screenCells) (r : ℝ)
    (hl : (C.lo:ℝ) ≤ r) (hu : r ≤ C.hi) : li5Screen r = C.m*r+C.c := by
  have domain : ∀ A ∈ screenCells, 0 ≤ A.lo ∧ A.hi ≤ 700 := by decide +kernel
  have order : ∀ A ∈ screenCells, ∀ B ∈ screenCells,
      A = B ∨ A.hi ≤ B.lo ∨ B.hi ≤ A.lo := by decide +kernel
  have join : ∀ A ∈ screenCells, ∀ B ∈ screenCells, A.hi = B.lo →
      A.m*A.hi+A.c = B.m*A.hi+B.c := by decide +kernel
  obtain ⟨B,hB,bl,bu,h⟩ := li5_screen_cell r ((Rat.cast_nonneg.mpr (domain C hC).1).trans hl)
    (hu.trans (by exact_mod_cast (domain C hC).2))
  rw [h]
  rcases order B hB C hC with eq | left | right
  · rw [eq]
  · have le := (Rat.cast_le (K := ℝ)).mpr left
    have e : B.hi=C.lo := Rat.cast_injective (le_antisymm le (hl.trans bu))
    have atEnd : r = B.hi := le_antisymm bu (le.trans hl)
    rw [atEnd]
    exact_mod_cast join B hB C hC e
  · have le := (Rat.cast_le (K := ℝ)).mpr right
    have e : C.hi=B.lo := Rat.cast_injective (le_antisymm le (bl.trans hu))
    have atEnd : r = C.hi := le_antisymm hu (le.trans bl)
    rw [atEnd]
    exact_mod_cast (join C hC B hB e).symm

/-- The chord used in a Riccati polynomial evaluates the actual screen
    throughout the interval whenever it crosses no interior screen knot. -/
theorem li5Screen_segment_eq (l u : ℚ) (h0 : 0 ≤ l) (hlu : l < u)
    (cuts : ∀ p ∈ li5ScreenKnots, p.1 ≤ l ∨ u ≤ p.1) (r : ℝ)
    (hl : (l:ℝ) ≤ r) (hu : r ≤ u) :
    li5Screen r = (li5ScreenRat l : ℝ) +
      ((li5ScreenRat u:ℝ)-(li5ScreenRat l:ℝ))/((u:ℝ)-l)*(r-l) := by
  rw [li5Screen_cast,li5Screen_cast]
  have lt := (Rat.cast_lt (K := ℝ)).mpr hlu
  rcases cuts (20,-39/5) (by decide +kernel) with above|below
  · have h20 : (20:ℝ) ≤ l := by exact_mod_cast above
    rw [li5Screen_tail r (h20.trans hl),li5Screen_tail l h20,li5Screen_tail u (h20.trans lt.le)]
    ring
  · have hu20 : (u:ℝ) ≤ 20 := by exact_mod_cast below
    let t : ℝ := ((l:ℝ)+u)/2
    have midL : (l:ℝ)<t := by dsimp [t]; linarith
    have midU : t<(u:ℝ) := by dsimp [t]; linarith
    obtain ⟨C,hC,hlo,hhi,_⟩ := li5_screen_cell t
      ((Rat.cast_nonneg.mpr h0).trans midL.le) (by linarith)
    have bounds : ∀ A ∈ screenCells, (∃ p ∈ li5ScreenKnots, p.1=A.lo) ∧
        (A.hi=700 ∨ ∃ p ∈ li5ScreenKnots, p.1=A.hi) := by decide +kernel
    obtain ⟨⟨a,ha,ea⟩,hb⟩ := bounds C hC
    have left : (C.lo:ℝ) ≤ l := by
      rcases cuts a ha with h|h
      · rw [← ea]; exact_mod_cast h
      · rw [ea] at h
        exact False.elim ((not_le_of_gt midU) (((Rat.cast_le (K := ℝ)).mpr h).trans hlo))
    have right : (u:ℝ) ≤ C.hi := by
      rcases hb with h | ⟨b,hb,eb⟩
      · rw [h]; push_cast; linarith
      · rcases cuts b hb with h|h
        · rw [eb] at h
          exact False.elim ((not_le_of_gt midL) (hhi.trans ((Rat.cast_le (K := ℝ)).mpr h)))
        · rw [← eb]; exact_mod_cast h
    rw [screen_on_cell C hC r (left.trans hl) (hu.trans right),
      screen_on_cell C hC l left (lt.le.trans right), screen_on_cell C hC u (left.trans lt.le) right]
    field_simp [sub_ne_zero.mpr lt.ne']
    ring

end AtomicIonization.LithiumDianion
