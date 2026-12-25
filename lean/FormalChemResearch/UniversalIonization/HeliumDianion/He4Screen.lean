module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.HeliumDianion

/-- The 13 knots of the radial screen, with the first value at the origin. -/
def he4ScreenKnots : List (ℚ × ℚ) :=
  [(0, 0), (3/25, -1/4), (27/100, -11/20), (43/100, -9/10),
   (31/50, -8/5), (17/20, -49/20), (28/25, -17/5), (29/20, -43/10),
   (37/20, -101/20), (47/20, -57/10), (3, -61/10), (4, -129/20),
   (11/2, -133/20)]

def he4ScreenSegments :
    List ((ℚ × ℚ) × (ℚ × ℚ)) := he4ScreenKnots.zip he4ScreenKnots.tail

def screenIncrement {R : Type*} [Field R] [LinearOrder R]
    (r a b u v : R) : R :=
  (v - u) / (b - a) * max 0 (min r b - a)

def he4ScreenRat (r : ℚ) : ℚ :=
  (he4ScreenSegments.map fun ((a, u), (b, v)) => screenIncrement r a b u v).sum

noncomputable def he4Screen (r : ℝ) : ℝ :=
  (he4ScreenSegments.map fun ((a, u), (b, v)) =>
    screenIncrement r (a : ℝ) (b : ℝ) (u : ℝ) (v : ℝ)).sum

private theorem cast_increment (r a b u v : ℚ) :
    ((screenIncrement r a b u v : ℚ) : ℝ) =
      screenIncrement (r : ℝ) (a : ℝ) (b : ℝ) (u : ℝ) (v : ℝ) := by
  simp only [screenIncrement, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_max,
    Rat.cast_min, Rat.cast_zero]

theorem he4Screen_cast (r : ℚ) : (he4ScreenRat r : ℝ) = he4Screen r := by
  unfold he4ScreenRat he4Screen
  induction he4ScreenSegments with
  | nil => simp
  | cons pair rest ih =>
    obtain ⟨⟨a,u⟩,⟨b,v⟩⟩ := pair
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih, cast_increment]

theorem he4Screen_nonpos (r : ℝ) : he4Screen r ≤ 0 := by
  unfold he4Screen
  suffices ∀ terms : List ℝ, (∀ t ∈ terms, t ≤ 0) → terms.sum ≤ 0 by
    apply this
    intro term hterm
    obtain ⟨⟨⟨a,u⟩,⟨b,v⟩⟩, hp, rfl⟩ := List.mem_map.mp hterm
    have hm : ∀ p ∈ he4ScreenSegments, p.1.1 < p.2.1 ∧ p.2.2 ≤ p.1.2 := by
      decide +kernel
    obtain ⟨hab, hvu⟩ := hm _ hp
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hvu))
        (sub_nonneg.mpr (by exact_mod_cast hab.le))) (le_max_left _ _)
  intro terms
  induction terms with
  | nil => simp
  | cons t rest ih =>
    intro h
    exact add_nonpos (h t (by simp)) (ih fun v hv => h v (by simp [hv]))

private theorem clamp_interpolate (a b x y t : ℝ)
    (hxy : x ≤ y) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : a ≤ x ∨ y ≤ a) (hb : b ≤ x ∨ y ≤ b) (hab : a ≤ b) :
    max 0 (min ((1 - t) * x + t * y) b - a) =
      (1 - t) * max 0 (min x b - a) + t * max 0 (min y b - a) := by
  let z := (1 - t) * x + t * y
  have hxz : x ≤ z := by dsimp [z]; nlinarith only [mul_nonneg ht (sub_nonneg.mpr hxy)]
  have hzy : z ≤ y := by
    dsimp [z]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hxy)]
  change max 0 (min z b - a) = _
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · simp only [min_eq_right (hb.trans hxz), min_eq_right hb, min_eq_right (hb.trans hxy),
        max_eq_right (sub_nonneg.mpr hab)]
      ring
    · simp only [min_eq_left (hzy.trans hb), min_eq_left (hxy.trans hb), min_eq_left hb,
        max_eq_right (sub_nonneg.mpr (ha.trans hxz)), max_eq_right (sub_nonneg.mpr ha),
        max_eq_right (sub_nonneg.mpr (ha.trans hxy))]
      dsimp [z]
      ring
  · have h (w : ℝ) (hw : w ≤ y) : max 0 (min w b - a) = 0 :=
      max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans (hw.trans ha)))
    rw [h z hzy, h x hxy, h y le_rfl]
    ring

theorem he4Screen_interpolate (x y t : ℝ) (hxy : x ≤ y) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : ∀ p ∈ he4ScreenKnots, (p.1 : ℝ) ≤ x ∨ y ≤ (p.1 : ℝ)) :
    he4Screen ((1-t)*x+t*y) = (1-t)*he4Screen x+t*he4Screen y := by
  have hm : ∀ p ∈ he4ScreenSegments, p.1 ∈ he4ScreenKnots ∧ p.2 ∈ he4ScreenKnots ∧
      p.1.1 ≤ p.2.1 := by decide +kernel
  unfold he4Screen
  suffices ∀ (rows : List ((ℚ × ℚ) × (ℚ × ℚ))),
      (∀ p ∈ rows, p ∈ he4ScreenSegments) →
      (rows.map fun ((a,u),(b,v)) =>
        screenIncrement ((1-t)*x+t*y) (a : ℝ) (b : ℝ) (u : ℝ) (v : ℝ)).sum =
      (1-t) * (rows.map fun ((a,u),(b,v)) =>
        screenIncrement x (a : ℝ) (b : ℝ) (u : ℝ) (v : ℝ)).sum +
      t * (rows.map fun ((a,u),(b,v)) =>
        screenIncrement y (a : ℝ) (b : ℝ) (u : ℝ) (v : ℝ)).sum from
    this he4ScreenSegments (fun _ hp => hp)
  intro rows
  induction rows with
  | nil => simp
  | cons pair rest ih =>
    intro hrows
    obtain ⟨⟨a,u⟩,⟨b,v⟩⟩ := pair
    obtain ⟨ha,hb,hab⟩ := hm ((a,u),(b,v)) (hrows ((a,u),(b,v)) (by simp))
    simp only [List.map_cons, List.sum_cons, ih (fun p hp => hrows p (by simp [hp]))]
    unfold screenIncrement
    rw [clamp_interpolate (a : ℝ) (b : ℝ) x y t hxy ht ht' (h (a,u) ha) (h (b,v) hb)
      (by exact_mod_cast hab)]
    ring

theorem he4Screen_tail (r : ℝ) (hr : (11/2 : ℝ) ≤ r) :
    he4Screen r = -(133/20 : ℝ) := by
  have hmax : ∀ p ∈ he4ScreenSegments, p.2.1 ≤ (11/2 : ℚ) := by decide +kernel
  have heq : he4Screen r = he4Screen (11/2) := by
    unfold he4Screen
    congr 1
    apply List.map_congr_left
    intro pair hp
    obtain ⟨⟨a,u⟩,⟨b,v⟩⟩ := pair
    have hbq : b ≤ (11/2 : ℚ) := hmax ((a,u),(b,v)) hp
    have hb : (b : ℝ) ≤ 11/2 := calc
      (b : ℝ) ≤ ((11/2 : ℚ) : ℝ) := Rat.cast_le.mpr hbq
      _ = 11/2 := by norm_num
    simp [screenIncrement, min_eq_right hb, min_eq_right (hb.trans hr)]
  rw [heq, ← show ((11/2 : ℚ) : ℝ) = 11/2 by norm_num, ← he4Screen_cast]
  have h : he4ScreenRat (11/2) = -(133/20 : ℚ) := by decide +kernel
  rw [h]
  norm_num

end AtomicIonization.HeliumDianion
