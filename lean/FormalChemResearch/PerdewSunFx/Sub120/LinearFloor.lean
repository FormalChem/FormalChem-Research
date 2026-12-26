module

public import FormalChemResearch.PerdewSunFx.Sub120.Signal

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

open Set
set_option maxHeartbeats 1800000

@[expose] noncomputable def fraction (i h : ℕ) (x : ℝ) := (131072*x-i)/h

theorem coordinates {i h : ℕ} {x : ℝ} (hx : x ∈ Ico (grid i) (grid (i+h))) :
    fraction i h x ∈ Icc 0 1 ∧ blend (fraction i h x) (grid i) (grid (i+h)) = x := by
  have hp : 0 < h := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hx
  unfold fraction blend grid
  simp only [mem_Ico,grid,Nat.cast_add] at hx
  push_cast
  refine ⟨⟨div_nonneg (by linarith [hx.1]) (by positivity),
    (div_le_one (by positivity)).mpr (by linarith [hx.2])⟩,?_⟩
  field_simp
  ring

@[expose] def above (a b : Knot) (i h p q z : ℕ) : Bool :=
  ((b.1:ℤ)-a.1) * (((i:ℤ)+h-z)*p + ((z:ℤ)-i)*q) ≤
    1000*(h:ℤ)*(((b.1:ℤ)-z)*a.2 + ((z:ℤ)-a.1)*b.2)

private noncomputable def slack (a b : Knot) (i h p q : ℕ) (z : ℝ) :=
  1000*(h:ℝ)*((b.1-z)*a.2 + (z-a.1)*b.2) -
    ((b.1:ℝ)-a.1)*(((i:ℝ)+h-z)*p + (z-i)*q)

private theorem slack_ok (a b : Knot) (i h p q z : ℕ) (hz : above a b i h p q z = true) :
    0 ≤ slack a b i h p q z := by
  rw [slack,sub_nonneg]
  exact_mod_cast of_decide_eq_true hz

theorem floor_segment {a b : Knot} {i h p q : ℕ}
    (hl : above a b i h p q (max i a.1) = true)
    (hu : above a b i h p q (min (i+h) b.1) = true)
    {x : ℝ} (hx : x ∈ Ico (grid i) (grid (i+h))) (ha : x ∈ Ico (grid a.1) (grid b.1)) :
    blend (fraction i h x) p q / 10^9 ≤ curve a [b] x := by
  let l := ((max i a.1:ℕ):ℝ)
  let u := ((min (i+h) b.1:ℕ):ℝ)
  let z := 131072*x
  have e : l ≤ z ∧ z < u := by
    simp only [mem_Ico,grid,Nat.cast_add] at hx ha
    unfold l u z
    rw [Nat.cast_max,Nat.cast_min,Nat.cast_add,max_le_iff,lt_min_iff]
    constructor <;> constructor <;> linarith
  have f : 0 ≤ slack a b i h p q z := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr (e.1.trans_lt e.2))
    have hl' := mul_nonneg (sub_nonneg.mpr e.2.le) (slack_ok _ _ _ _ _ _ _ hl)
    have hu' := mul_nonneg (sub_nonneg.mpr e.1) (slack_ok _ _ _ _ _ _ _ hu)
    change 0 ≤ (u-z) * slack a b i h p q l at hl'
    change 0 ≤ (z-l) * slack a b i h p q u at hu'
    unfold slack at hl' hu' ⊢
    linarith only [hl',hu']
  unfold grid at ha
  rw [curve,curve,add_zero,segment,indicator_of_mem ha]
  simp only [mem_Ico,grid,Nat.cast_add] at hx ha
  have hb : (a.1:ℝ) < b.1 := by linarith
  have hp : (0:ℝ) < h := by linarith
  have hh : (0:ℝ) < b.1/131072-a.1/131072 := by linarith
  unfold blend fraction
  rw [div_le_div_iff₀ (by norm_num) hh]
  unfold slack z at f
  field_simp
  linarith only [f]

inductive Breaks where
  | gap
  | cut (mid : Knot) (l r : Breaks)

@[expose] def Breaks.points : Breaks → List Knot
  | .gap => []
  | .cut m l r => l.points ++ m :: r.points

@[expose] def encloses (i h p q : ℕ) : Breaks → Knot → Knot → Bool
  | .gap, a, b => above a b i h p q (max i a.1) && above a b i h p q (min (i+h) b.1)
  | .cut m l r, a, b =>
    (m.1 ≤ i || encloses i h p q l a m) && (i+h ≤ m.1 || encloses i h p q r m b)

private theorem curve_split (x : ℝ) (a m : Knot) (l r : List Knot) :
    curve a (l ++ m :: r) x = curve a (l ++ [m]) x + curve m r x := by
  induction l generalizing a with
  | nil => simp [curve]
  | cons b l ih =>
    simp only [List.cons_append,curve,ih,add_assoc]

theorem encloses_sound (t : Breaks) {a b : Knot} {i h p q : ℕ}
    (ok : encloses i h p q t a b = true) {x : ℝ}
    (hx : x ∈ Ico (grid i) (grid (i+h))) (ha : x ∈ Ico (grid a.1) (grid b.1)) :
    blend (fraction i h x) p q / 10^9 ≤ curve a (t.points ++ [b]) x := by
  induction t generalizing a b with
  | gap =>
    rw [encloses,Bool.and_eq_true] at ok
    exact floor_segment ok.1 ok.2 hx ha
  | cut m l r il ir =>
    simp only [encloses,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    rw [Breaks.points,List.append_assoc,List.cons_append,curve_split]
    have mono : Monotone grid := fun i j e => by unfold grid; gcongr
    rcases lt_or_ge x (grid m.1) with hm|hm
    · have h := ok.1.resolve_left fun h => hm.not_ge ((mono h).trans hx.1)
      exact le_add_of_le_of_nonneg (il h ⟨ha.1,hm⟩) (curve_nonnegative ..)
    · have h := ok.2.resolve_left fun h => hx.2.not_ge ((mono h).trans hm)
      exact le_add_of_nonneg_of_le (curve_nonnegative ..) (ir h ⟨hm,ha.2⟩)

end FormalChemResearch.PerdewSunFx.Sub120
