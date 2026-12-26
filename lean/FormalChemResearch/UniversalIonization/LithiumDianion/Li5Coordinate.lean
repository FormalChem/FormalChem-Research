module

public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Tail

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.LithiumDianion

structure ScreenCell where
  lo : ℚ
  hi : ℚ
  m : ℚ
  c : ℚ
  deriving DecidableEq

/-- The finite radius tree has root [0,700] in each coordinate. -/
def screenCells : List ScreenCell := [
  ⟨0, 3/25, -5/3, 0⟩,
  ⟨3/25, 27/100, -431/150, 181/1250⟩,
  ⟨27/100, 43/100, -87/20, 1087/2000⟩,
  ⟨43/100, 31/50, -1249/190, 14247/9500⟩,
  ⟨31/50, 17/20, -734/115, 3971/2875⟩,
  ⟨17/20, 28/25, -251/54, -2513/27000⟩,
  ⟨28/25, 29/20, -538/165, -10871/6600⟩,
  ⟨29/20, 37/20, -431/200, -13001/4000⟩,
  ⟨37/20, 47/20, -153/125, -24863/5000⟩,
  ⟨47/20, 3, -236/325, -79853/13000⟩,
  ⟨3, 4, -183/500, -7223/1000⟩,
  ⟨4, 11/2, -271/1500, -23893/3000⟩,
  ⟨11/2, 8, 3/625, -22461/2500⟩,
  ⟨8, 12, 333/4000, -2403/250⟩,
  ⟨12, 20, 813/8000, -3933/400⟩,
  ⟨20, 700, 0, -39/5⟩]

set_option maxHeartbeats 2000000 in
theorem li5_screen_cell (r : ℝ) (h0 : 0 ≤ r) (hR : r ≤ 700) :
    ∃ C ∈ screenCells, (C.lo:ℝ) ≤ r ∧ r ≤ C.hi ∧ li5Screen r = C.m*r+C.c := by
  have hneg : ¬ r < 0 := not_lt.mpr h0
  by_cases cut0 : r < 3/25
  · refine ⟨⟨0, 3/25, -5/3, 0⟩, by decide +kernel, ?_, ?_, ?_⟩
    · simpa using (h0 : 0 ≤ r)
    · simpa using (cut0.le : r ≤ 3/25)
    · rw [li5Screen_formula, ite_eq_right hneg, ite_eq_left cut0]
      norm_num
  by_cases cut1 : r < 27/100
  · refine ⟨⟨3/25, 27/100, -431/150, 181/1250⟩, by decide +kernel, ?_, ?_, ?_⟩
    · simpa using (le_of_not_gt cut0 : 3/25 ≤ r)
    · simpa using (cut1.le : r ≤ 27/100)
    · rw [li5Screen_formula, ite_eq_right hneg, ite_eq_right cut0, ite_eq_left cut1]
      norm_num; ring
  by_cases cut2 : r < 43/100
  · refine ⟨⟨27/100, 43/100, -87/20, 1087/2000⟩, by decide +kernel, ?_, ?_, ?_⟩
    · simpa using (le_of_not_gt cut1 : 27/100 ≤ r)
    · simpa using (cut2.le : r ≤ 43/100)
    · rw [li5Screen_formula, ite_eq_right hneg, ite_eq_right cut0, ite_eq_right cut1, ite_eq_left cut2]
      norm_num; ring
  by_cases cut3 : r < 31/50
  · refine ⟨⟨43/100, 31/50, -1249/190, 14247/9500⟩, by decide +kernel, ?_, ?_, ?_⟩
    · simpa using (le_of_not_gt cut2 : 43/100 ≤ r)
    · simpa using (cut3.le : r ≤ 31/50)
    · rw [li5Screen_formula, ite_eq_right hneg, ite_eq_right cut0, ite_eq_right cut1, ite_eq_right cut2, ite_eq_left cut3]
      norm_num; ring
  by_cases cut4 : r < 17/20
  · refine ⟨⟨31/50, 17/20, -734/115, 3971/2875⟩, by decide +kernel, ?_, ?_, ?_⟩
    · simpa using (le_of_not_gt cut3 : 31/50 ≤ r)
    · simpa using (cut4.le : r ≤ 17/20)
    · rw [li5Screen_formula, ite_eq_right hneg, ite_eq_right cut0, ite_eq_right cut1, ite_eq_right cut2, ite_eq_right cut3, ite_eq_left cut4]
      norm_num; ring
  by_cases cut5 : r < 28/25
  · refine ⟨⟨17/20, 28/25, -251/54, -2513/27000⟩, by decide +kernel, ?_, ?_, ?_⟩
    · simpa using (le_of_not_gt cut4 : 17/20 ≤ r)
    · simpa using (cut5.le : r ≤ 28/25)
    · rw [li5Screen_formula, ite_eq_right hneg, ite_eq_right cut0, ite_eq_right cut1, ite_eq_right cut2, ite_eq_right cut3, ite_eq_right cut4, ite_eq_left cut5]
      norm_num; ring
  by_cases cut6 : r < 29/20
  · refine ⟨⟨28/25, 29/20, -538/165, -10871/6600⟩, by decide +kernel, ?_, ?_, ?_⟩
    · simpa using (le_of_not_gt cut5 : 28/25 ≤ r)
    · simpa using (cut6.le : r ≤ 29/20)
    · rw [li5Screen_formula, ite_eq_right hneg, ite_eq_right cut0, ite_eq_right cut1, ite_eq_right cut2, ite_eq_right cut3, ite_eq_right cut4, ite_eq_right cut5, ite_eq_left cut6]
      norm_num; ring
  by_cases cut7 : r < 37/20
  · refine ⟨⟨29/20, 37/20, -431/200, -13001/4000⟩, by decide +kernel, ?_, ?_, ?_⟩
    · simpa using (le_of_not_gt cut6 : 29/20 ≤ r)
    · simpa using (cut7.le : r ≤ 37/20)
    · rw [li5Screen_formula, ite_eq_right hneg, ite_eq_right cut0, ite_eq_right cut1, ite_eq_right cut2, ite_eq_right cut3, ite_eq_right cut4, ite_eq_right cut5, ite_eq_right cut6, ite_eq_left cut7]
      norm_num; ring
  by_cases cut8 : r < 47/20
  · refine ⟨⟨37/20, 47/20, -153/125, -24863/5000⟩, by decide +kernel, ?_, ?_, ?_⟩
    · simpa using (le_of_not_gt cut7 : 37/20 ≤ r)
    · simpa using (cut8.le : r ≤ 47/20)
    · rw [li5Screen_formula, ite_eq_right hneg, ite_eq_right cut0, ite_eq_right cut1, ite_eq_right cut2, ite_eq_right cut3, ite_eq_right cut4, ite_eq_right cut5, ite_eq_right cut6, ite_eq_right cut7, ite_eq_left cut8]
      norm_num; ring
  by_cases cut9 : r < 3
  · refine ⟨⟨47/20, 3, -236/325, -79853/13000⟩, by decide +kernel, ?_, ?_, ?_⟩
    · simpa using (le_of_not_gt cut8 : 47/20 ≤ r)
    · simpa using (cut9.le : r ≤ 3)
    · rw [li5Screen_formula, ite_eq_right hneg, ite_eq_right cut0, ite_eq_right cut1, ite_eq_right cut2, ite_eq_right cut3, ite_eq_right cut4, ite_eq_right cut5, ite_eq_right cut6, ite_eq_right cut7, ite_eq_right cut8, ite_eq_left cut9]
      norm_num; ring
  by_cases cut10 : r < 4
  · refine ⟨⟨3, 4, -183/500, -7223/1000⟩, by decide +kernel, ?_, ?_, ?_⟩
    · simpa using (le_of_not_gt cut9 : 3 ≤ r)
    · simpa using (cut10.le : r ≤ 4)
    · rw [li5Screen_formula, ite_eq_right hneg, ite_eq_right cut0, ite_eq_right cut1, ite_eq_right cut2, ite_eq_right cut3, ite_eq_right cut4, ite_eq_right cut5, ite_eq_right cut6, ite_eq_right cut7, ite_eq_right cut8, ite_eq_right cut9, ite_eq_left cut10]
      norm_num; ring
  by_cases cut11 : r < 11/2
  · refine ⟨⟨4, 11/2, -271/1500, -23893/3000⟩, by decide +kernel, ?_, ?_, ?_⟩
    · simpa using (le_of_not_gt cut10 : 4 ≤ r)
    · simpa using (cut11.le : r ≤ 11/2)
    · rw [li5Screen_formula, ite_eq_right hneg, ite_eq_right cut0, ite_eq_right cut1, ite_eq_right cut2, ite_eq_right cut3, ite_eq_right cut4, ite_eq_right cut5, ite_eq_right cut6, ite_eq_right cut7, ite_eq_right cut8, ite_eq_right cut9, ite_eq_right cut10, ite_eq_left cut11]
      norm_num; ring
  by_cases cut12 : r < 8
  · refine ⟨⟨11/2, 8, 3/625, -22461/2500⟩, by decide +kernel, ?_, ?_, ?_⟩
    · simpa using (le_of_not_gt cut11 : 11/2 ≤ r)
    · simpa using (cut12.le : r ≤ 8)
    · rw [li5Screen_formula, ite_eq_right hneg, ite_eq_right cut0, ite_eq_right cut1, ite_eq_right cut2, ite_eq_right cut3, ite_eq_right cut4, ite_eq_right cut5, ite_eq_right cut6, ite_eq_right cut7, ite_eq_right cut8, ite_eq_right cut9, ite_eq_right cut10, ite_eq_right cut11, ite_eq_left cut12]
      norm_num; ring
  by_cases cut13 : r < 12
  · refine ⟨⟨8, 12, 333/4000, -2403/250⟩, by decide +kernel, ?_, ?_, ?_⟩
    · simpa using (le_of_not_gt cut12 : 8 ≤ r)
    · simpa using (cut13.le : r ≤ 12)
    · rw [li5Screen_formula, ite_eq_right hneg, ite_eq_right cut0, ite_eq_right cut1, ite_eq_right cut2, ite_eq_right cut3, ite_eq_right cut4, ite_eq_right cut5, ite_eq_right cut6, ite_eq_right cut7, ite_eq_right cut8, ite_eq_right cut9, ite_eq_right cut10, ite_eq_right cut11, ite_eq_right cut12, ite_eq_left cut13]
      norm_num; ring
  by_cases cut14 : r < 20
  · refine ⟨⟨12, 20, 813/8000, -3933/400⟩, by decide +kernel, ?_, ?_, ?_⟩
    · simpa using (le_of_not_gt cut13 : 12 ≤ r)
    · simpa using (cut14.le : r ≤ 20)
    · rw [li5Screen_formula, ite_eq_right hneg, ite_eq_right cut0, ite_eq_right cut1, ite_eq_right cut2, ite_eq_right cut3, ite_eq_right cut4, ite_eq_right cut5, ite_eq_right cut6, ite_eq_right cut7, ite_eq_right cut8, ite_eq_right cut9, ite_eq_right cut10, ite_eq_right cut11, ite_eq_right cut12, ite_eq_right cut13, ite_eq_left cut14]
      norm_num; ring
  refine ⟨⟨20, 700, 0, -39/5⟩, by decide +kernel, ?_, ?_, ?_⟩
  · simpa using (le_of_not_gt cut14 : 20 ≤ r)
  · simpa using (hR : r ≤ 700)
  · rw [li5Screen_formula, ite_eq_right hneg, ite_eq_right cut0, ite_eq_right cut1, ite_eq_right cut2, ite_eq_right cut3, ite_eq_right cut4, ite_eq_right cut5, ite_eq_right cut6, ite_eq_right cut7, ite_eq_right cut8, ite_eq_right cut9, ite_eq_right cut10, ite_eq_right cut11, ite_eq_right cut12, ite_eq_right cut13, ite_eq_right cut14]
    norm_num

def quadratic {R : Type*} [Field R] (a b c r : R) := a*r^2+b*r+c

/-- Minimum of a quadratic on a closed interval. -/
def minQuad (a b c l u : ℚ) : ℚ :=
  let q := quadratic a b c
  let p := -b/(2*a)
  if 0 < a ∧ l ≤ p ∧ p ≤ u then q p else min (q l) (q u)

theorem minQuad_le (a b c l u : ℚ) (r : ℝ) (hl : (l:ℝ) ≤ r) (hu : r ≤ u) :
    (minQuad a b c l u : ℝ) ≤ (a:ℝ)*r^2+b*r+c := by
  let p : ℝ := -(b:ℝ)/(2*a)
  have hp (ha : (a:ℝ) ≠ 0) : 2*(a:ℝ)*p = -b := by dsimp [p]; field_simp
  by_cases ha : 0 < a
  · have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
    have eqn (x y : ℝ) : a*x^2+b*x+c-(a*y^2+b*y+c) =
        (a:ℝ)*(x-y)*((x-p)+(y-p)) := by linear_combination (x-y)*(hp ha'.ne')
    by_cases h₁ : l ≤ -b/(2*a)
    · by_cases h₂ : -b/(2*a) ≤ u
      · simp only [minQuad, ha, h₁, h₂, and_self, ite_true, quadratic]
        push_cast
        change (a:ℝ)*p^2+b*p+c ≤ _
        have h := mul_nonneg ha'.le (sq_nonneg (r-p))
        linarith only [eqn r p, h]
      · simp [minQuad, ha, h₁, h₂, quadratic]
        right
        have hpr : (u:ℝ) ≤ p := by dsimp [p]; exact_mod_cast (le_of_not_ge h₂)
        have h := mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha'.le (sub_nonpos.mpr hu))
          (show r-p+((u:ℝ)-p) ≤ 0 by linarith)
        linarith only [eqn r u,h]
    · simp [minQuad, ha, h₁, quadratic]
      left
      have hpr : p ≤ (l:ℝ) := by dsimp [p]; exact_mod_cast (le_of_not_ge h₁)
      have h := mul_nonneg (mul_nonneg ha'.le (sub_nonneg.mpr hl))
        (show 0 ≤ r-p+((l:ℝ)-p) by linarith)
      linarith only [eqn r l,h]
  · simp [minQuad, ha, quadratic]
    have hna : (a:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt ha)
    by_cases h : 0 ≤ (a:ℝ)*(r+l)+b
    · left
      nlinarith only [mul_nonneg (sub_nonneg.mpr hl) h]
    · right
      have h' : (a:ℝ)*(r+u)+b ≤ 0 := by
        nlinarith only [mul_nonpos_of_nonpos_of_nonneg hna (sub_nonneg.mpr (hl.trans hu)), h]
      nlinarith only [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu) h']

def checkQuadratic (a b c lo hi floor : ℚ) : Bool :=
  decide (hi < lo ∨ floor ≤ minQuad a b c lo hi)

private theorem checkedQuadratic (a b c lo hi floor : ℚ) (r : ℝ)
    (hl : (lo:ℝ) ≤ r) (hu : r ≤ hi) (h : checkQuadratic a b c lo hi floor = true) :
    (floor:ℝ) ≤ a*r^2+b*r+c := by
  obtain hn | ok := of_decide_eq_true h
  · have bad : (hi:ℝ) < lo := by exact_mod_cast hn
    linarith
  · exact (Rat.cast_le.mpr ok).trans (minQuad_le _ _ _ _ _ _ hl hu)

def checkCoordinate (lo hi q m b d lam floor : ℚ) : Bool :=
  decide (0 ≤ lo ∧ hi ≤ 700) && screenCells.all fun C =>
    let l := max lo C.lo
    let u := min hi C.hi
    checkQuadratic q (m-C.m) (-C.c) l (min u b) floor &&
    checkQuadratic (q+lam) (m-C.m-2*lam*b) (lam*b^2-lam/(2*d)-C.c) (max l b) u floor

theorem checkCoordinate_sound (lo hi q m b d lam floor : ℚ) (r : ℝ)
    (hl : (lo:ℝ) ≤ r) (hu : r ≤ hi)
    (ok : checkCoordinate lo hi q m b d lam floor = true) :
    (floor:ℝ) ≤ m*r+q*r^2-li5Screen r+li5Moment b d lam r := by
  simp only [checkCoordinate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨C,hC,h₁,h₂,he⟩ := li5_screen_cell r ((Rat.cast_nonneg.mpr ok.1.1).trans hl)
    (hu.trans (by exact_mod_cast ok.1.2))
  have hlo : ((max lo C.lo : ℚ):ℝ) ≤ r := by simpa only [Rat.cast_max, max_le_iff] using And.intro hl h₁
  have hhi : r ≤ ((min hi C.hi : ℚ):ℝ) := by simpa only [Rat.cast_min, le_min_iff] using And.intro hu h₂
  obtain ⟨base,out⟩ := ok.2 C hC
  rw [he]
  unfold li5Moment
  split_ifs with hb
  · have h := checkedQuadratic _ _ _ _ _ _ r hlo (by
      rw [Rat.cast_min]; exact le_min hhi hb.le) base
    push_cast at h
    linarith
  · have h := checkedQuadratic _ _ _ _ _ _ r (by
      rw [Rat.cast_max]; exact max_le hlo (le_of_not_gt hb)) hhi out
    push_cast at h
    linarith

end AtomicIonization.LithiumDianion
