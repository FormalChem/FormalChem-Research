import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Conjectures.LJCrystallization.Lean.LJBochnerKernel
import Conjectures.LJCrystallization.Lean.LJMod36AtomicCert

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set LJBochnerKernel LJMod36AtomicCert

noncomputable section

namespace LJSineBarrier

theorem sine_pi_bounds :
    (314159265358979 / 100000000000000 : ℝ) ≤ Real.pi ∧
    Real.pi ≤ (15707963267949 / 5000000000000 : ℝ) := by
  constructor
  · linarith [Real.pi_gt_d20]
  · linarith [Real.pi_lt_d20]

/- One period starts at 29/2. Each row gives twice the left endpoint, the
   anchor, and twice the right endpoint. Shared endpoints go to the right. -/
private def cell : Fin 15 → ℕ × ℕ × ℕ :=
  ![(29, 16, 35), (35, 19, 40), (40, 21, 46), (46, 25, 52), (52, 27, 55),
    (55, 28, 59), (59, 31, 67), (67, 36, 73), (73, 37, 76), (76, 39, 79),
    (79, 40, 83), (83, 43, 88), (88, 45, 93), (93, 48, 97), (97, 49, 101)]

private def lo (i : Fin 15) : ℚ := (cell i).1 / 2
private def hi (i : Fin 15) : ℚ := (cell i).2.2 / 2
private def anchor (i : Fin 15) : ℕ := (cell i).2.1
private def pivot (i : Fin 15) : ℤ := (anchor i : ℤ) % 36
private def others (i : Fin 15) := mod36Residues.erase (pivot i)
private def radius (i : Fin 15) : ℚ := max (anchor i - lo i) (hi i - anchor i)
private def barrier (i : Fin 15) : ℚ := if anchor i < 25 then 3 else 54 / 1000

-- Choose the translate of each other root just to the left of the cell.
private def root (i : Fin 15) (a : ℤ) : ℤ :=
  a + 36 * (((anchor i : ℤ) - a) / 36)

private def step : ℚ := 3141592 / 36000000

private def slope (i : Fin 15) : ℚ :=
  2 * (step - step ^ 3 * radius i ^ 2 / 6)

private def lower (t : ℚ) : ℚ :=
  let x := step * min t (36 - t)
  2 * (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)

private def endpoint (i : Fin 15) (t : ℚ) : ℚ :=
  ∏ a ∈ others i, lower (t - root i a)

private theorem coverIndices :
    ∀ k : Fin 101, 29 ≤ k.val → ∃ i : Fin 15, (cell i).1 ≤ k.val ∧ k.val < (cell i).2.2 := by
  decide +kernel

private theorem anchor_info :
    ∀ i : Fin 15, pivot i ∈ mod36Residues ∧
      (anchor i < 25 → anchor i ∈ ({16, 19, 21} : Finset ℕ) ∧ hi i ≤ 23) ∧
      (25 ≤ anchor i → 23 ≤ lo i) ∧
      (lo i ≤ 23 → 23 < hi i → anchor i = 25) := by
  decide +kernel

private theorem geometry :
    ∀ i : Fin 15, lo i ≤ hi i ∧ radius i ≤ 3 ∧ 0 < slope i ∧
      ∀ a ∈ others i, (root i a : ℚ) < lo i ∧ hi i - root i a < 36 := by
  decide +kernel

private theorem endpoints :
    ∀ i : Fin 15,
      (∀ a ∈ others i, 0 ≤ lower (lo i - root i a) ∧ 0 ≤ lower (hi i - root i a)) ∧
      barrier i < (slope i * endpoint i (lo i)) ^ 2 ∧
      barrier i < (slope i * endpoint i (hi i)) ^ 2 := by
  decide +kernel

-- The alternating series argument follows openai/math #090, SineBarrierBase
-- (Apache-2.0), truncated here after four terms on the reduced arc.
private theorem sin_seventh {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  let f (j : ℕ) : ℝ := x ^ (2*j+1) / (2*j+1).factorial
  have ha : Antitone f := by
    apply antitone_nat_of_succ_le
    intro j
    have h : x ^ 2 ≤ ((2*j+3 : ℕ) : ℝ) * (↑(2*j+2 : ℕ) : ℝ) := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hf : 0 < ((2*j+1).factorial : ℝ) := by positivity
    dsimp only [f]
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega, pow_add,
      Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
    apply (div_le_div_iff₀ (by positivity) hf).mpr
    convert mul_le_mul_of_nonneg_left h (mul_nonneg (pow_nonneg hx (2*j+1)) hf.le) using 1
      <;> ring
  have ht : Filter.Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, (-1 : ℝ)^j * f j)
      Filter.atTop (nhds (Real.sin x)) := by
    simpa only [f, mul_div_assoc] using (Real.hasSum_sin x).tendsto_sum_nat
  have h := ha.alternating_series_le_tendsto ht 2
  norm_num [Finset.sum_range_succ, f] at h
  linarith

private theorem step_pos : (0 : ℝ) < step := by norm_num [step]

private theorem sin_step {d : ℝ} (h : 0 ≤ d) (hd : d ≤ 18) :
    Real.sin (step * d) ≤ Real.sin (Real.pi / 36 * d) := by
  have hstep : (step : ℝ) ≤ Real.pi / 36 := by
    norm_num [step]
    linarith [sine_pi_bounds.1]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr Real.pi_div_two_pos.le).trans (mul_nonneg step_pos.le h))
    (by nlinarith [Real.pi_pos]) (mul_le_mul_of_nonneg_right hstep h)

private def arc (t : ℝ) := 2 * Real.sin (Real.pi / 36 * t)

private theorem lower_le {t : ℚ} (h : 0 ≤ t) (ht : t ≤ 36) :
    (lower t : ℝ) ≤ arc t := by
  let d : ℝ := min (t : ℝ) (36 - t)
  have h₁ : (0 : ℝ) ≤ t := by exact_mod_cast h
  have h₂ : (t : ℝ) ≤ 36 := by exact_mod_cast ht
  have hd : 0 ≤ d := le_min h₁ (sub_nonneg.mpr h₂)
  have hd' : d ≤ 18 := by
    rcases le_total (t : ℝ) 18 with he | he
    · exact min_le_of_left_le he
    · exact min_le_of_right_le (by linarith)
  have he : Real.sin (Real.pi / 36 * d) = Real.sin (Real.pi / 36 * (t : ℝ)) := by
    rcases le_total (t : ℝ) (36 - t) with he | he
    · rw [show d = t from min_eq_left he]
    · rw [show d = 36 - t from min_eq_right he,
        show Real.pi / 36 * (36 - (t : ℝ)) = Real.pi - Real.pi / 36 * t by ring,
        Real.sin_pi_sub]
  have hs := (sin_seventh (mul_nonneg step_pos.le hd)
    (by norm_num [step]; linarith)).trans (sin_step hd hd')
  rw [he] at hs
  unfold lower arc
  push_cast
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

private theorem slope_le (i : Fin 15) {y : ℝ} (hy : |y| ≤ (radius i : ℝ)) :
    (slope i : ℝ) * |y| ≤ |arc y| := by
  have hr : (radius i : ℝ) ≤ 3 := by exact_mod_cast (geometry i).2.1
  have hd : |y| ≤ 18 := by linarith
  have hstep := sin_step (abs_nonneg y) hd
  have hs := (Real.sin_ge_sub_cube (mul_nonneg step_pos.le (abs_nonneg y))).trans hstep
  have ha : |Real.pi / 36 * y| = Real.pi / 36 * |y| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 36)]
  have hb : |Real.pi / 36 * y| ≤ Real.pi := by
    rw [ha]
    nlinarith [Real.pi_pos]
  have hsq := pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hc := mul_le_mul_of_nonneg_left hsq
    (mul_nonneg (pow_nonneg step_pos.le 3) (abs_nonneg y))
  unfold slope arc
  push_cast
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.abs_sin_eq_sin_abs_of_abs_le_pi hb, ha]
  linarith only [hs, hc]

private theorem angle_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 36) :
    Real.pi / 36 * t ∈ Ioo (0 : ℝ) Real.pi :=
  ⟨mul_pos (by positivity) ht.1, by nlinarith [Real.pi_pos, ht.2]⟩

private theorem arc_pos {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 36) : 0 < arc t :=
  mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (angle_mem h).1 (angle_mem h).2)

private theorem log_arc_concave : ConcaveOn ℝ (Ioo (0 : ℝ) 36) (Real.log ∘ arc) := by
  refine ⟨convex_Ioo _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hs := strictConcaveOn_sin_Icc.concaveOn.2
    (Ioo_subset_Icc_self (angle_mem hx)) (Ioo_subset_Icc_self (angle_mem hy)) ha hb hab
  have hl := strictConcaveOn_log_Ioi.concaveOn.2 (x := arc x) (y := arc y) (arc_pos hx) (arc_pos hy) ha hb hab
  refine hl.trans (Real.log_le_log ?_ ?_)
  · exact (convex_Ioi (0 : ℝ)) (arc_pos hx) (arc_pos hy) ha hb hab
  · simp only [smul_eq_mul, arc] at hs ⊢
    rw [show Real.pi / 36 * (a*x + b*y) =
      a * (Real.pi / 36 * x) + b * (Real.pi / 36 * y) by ring]
    linarith only [hs]

private def interval (i : Fin 15) := Icc (lo i : ℝ) (hi i : ℝ)

private theorem offset_mem {i : Fin 15} {a : ℤ} (ha : a ∈ others i)
    {s : ℝ} (hs : s ∈ interval i) : s - root i a ∈ Ioo (0 : ℝ) 36 := by
  obtain ⟨hl, hr⟩ := (geometry i).2.2.2 a ha
  have hl' : (root i a : ℝ) < lo i := by exact_mod_cast hl
  have hr' : (hi i : ℝ) - root i a < 36 := by exact_mod_cast hr
  exact ⟨sub_pos.mpr (hl'.trans_le hs.1), (sub_le_sub hs.2 le_rfl).trans_lt hr'⟩

-- On this interval all fourteen remaining factors are on their positive arcs.
private def rest (i : Fin 15) (s : ℝ) := ∏ a ∈ others i, arc (s - root i a)

private theorem rest_pos {i : Fin 15} {s : ℝ} (hs : s ∈ interval i) : 0 < rest i s :=
  Finset.prod_pos fun _ ha => arc_pos (offset_mem ha hs)

private theorem log_rest_concave (i : Fin 15) :
    ConcaveOn ℝ (interval i) (Real.log ∘ rest i) := by
  have hlog (x : ℝ) (hx : x ∈ interval i) :
      (Real.log ∘ rest i) x = ∑ a ∈ others i, Real.log (arc (x - root i a)) :=
    Real.log_prod fun _ ha => (arc_pos (offset_mem ha hx)).ne'
  have hc : Convex ℝ (interval i) := convex_Icc _ _
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  rw [hlog x hx, hlog y hy, hlog _ (hc hx hy ha hb hab),
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z hz
  have h := log_arc_concave.2 (offset_mem hz hx) (offset_mem hz hy) ha hb hab
  have he : a • x + b • y - (root i z : ℝ) =
      a • (x - root i z) + b • (y - root i z) := by
    simp only [smul_eq_mul]
    linear_combination (root i z : ℝ) * hab
  rw [he]
  exact h

private theorem endpoint_lt (i : Fin 15) {t : ℚ}
    (h : lo i ≤ t) (ht : t ≤ hi i) (hn : ∀ a ∈ others i, 0 ≤ lower (t - root i a))
    (hb : barrier i < (slope i * endpoint i t) ^ 2) :
    (barrier i : ℝ) < ((slope i : ℝ) * rest i t) ^ 2 := by
  have hle : (endpoint i t : ℝ) ≤ rest i t := by
    unfold endpoint rest
    rw [Rat.cast_prod]
    refine Finset.prod_le_prod₀ (fun a ha => by exact_mod_cast hn a ha) ?_
    intro a ha
    obtain ⟨hl, hr⟩ := (geometry i).2.2.2 a ha
    have hs := lower_le (sub_nonneg.mpr (hl.le.trans h))
      ((sub_le_sub ht (le_refl (root i a : ℚ))).trans hr.le)
    simpa only [Rat.cast_sub, Rat.cast_intCast] using hs
  have hn' : 0 ≤ (endpoint i t : ℝ) := by
    exact_mod_cast (Finset.prod_nonneg hn : 0 ≤ endpoint i t)
  have hp : (0 : ℝ) < slope i := by exact_mod_cast (geometry i).2.2.1
  have hb' : (barrier i : ℝ) < ((slope i : ℝ) * endpoint i t) ^ 2 := by exact_mod_cast hb
  exact hb'.trans_le (pow_le_pow_left₀ (mul_nonneg hp.le hn')
    (mul_le_mul_of_nonneg_left hle hp.le) 2)

private theorem rest_lower {i : Fin 15} {s : ℝ} (hs : s ∈ interval i) :
    (barrier i : ℝ) < ((slope i : ℝ) * rest i s) ^ 2 := by
  obtain ⟨hle, _, hp, _⟩ := geometry i
  obtain ⟨hn, hl, hr⟩ := endpoints i
  have hl' := endpoint_lt i le_rfl hle (fun a ha => (hn a ha).1) hl
  have hr' := endpoint_lt i hle le_rfl (fun a ha => (hn a ha).2) hr
  have h := sine_sq_factor_log_concave (g := rest i)
    (fun _ ht => rest_pos ht) (log_rest_concave i) hs
  have hp' : (0 : ℝ) ≤ slope i := by exact_mod_cast hp.le
  rcases min_le_iff.mp h with h | h
  · exact hl'.trans_le (pow_le_pow_left₀
      (mul_nonneg hp' (rest_pos (i := i) (left_mem_Icc.mpr (hs.1.trans hs.2))).le)
      (mul_le_mul_of_nonneg_left h hp') _)
  · exact hr'.trans_le (pow_le_pow_left₀
      (mul_nonneg hp' (rest_pos (i := i) (right_mem_Icc.mpr (hs.1.trans hs.2))).le)
      (mul_le_mul_of_nonneg_left h hp') _)

theorem sineProduct_periodic : Function.Periodic sineProduct 36 := by
  intro s
  unfold sineProduct
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [show Real.pi / 36 * (s + 36 - (a : ℝ)) =
    Real.pi / 36 * (s - a) + Real.pi by ring, Real.sin_add_pi]
  ring

theorem sineProduct_eq_zero_iff_int {s : ℝ} :
    sineProduct s = 0 ↔ ∃ m : ℤ, m % 36 ∈ mod36Residues ∧ s = (m : ℝ) := by
  simp only [sineProduct, Finset.prod_eq_zero_iff, sq_eq_zero_iff, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨a, ha, k, hk⟩
    have hr : ∀ a ∈ mod36Residues, a % 36 = a := by decide +kernel
    refine ⟨a + 36 * k, by rwa [Int.add_mul_emod_self_left, hr _ ha], ?_⟩
    push_cast
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith only [hk]
  · rintro ⟨m, hm, rfl⟩
    refine ⟨m % 36, hm, m / 36, ?_⟩
    have he : ((m % 36 : ℤ) : ℝ) + 36 * ((m / 36 : ℤ) : ℝ) = m := by
      exact_mod_cast Int.emod_add_mul_ediv m 36
    linear_combination Real.pi / 36 * he

theorem sineProduct_eq_zero_iff {s : ℝ} (hs : 0 < s) :
    sineProduct s = 0 ↔ ∃ q : ℕ, 1 ≤ q ∧ (q : ℤ) % 36 ∈ mod36Residues ∧ s = (q : ℝ) := by
  rw [sineProduct_eq_zero_iff_int]
  constructor
  · rintro ⟨m, hm, rfl⟩
    have h : 0 < m := by exact_mod_cast hs
    refine ⟨m.toNat, by omega, by rwa [Int.toNat_of_nonneg h.le], ?_⟩
    exact_mod_cast (Int.toNat_of_nonneg h.le).symm
  · rintro ⟨q, _, hq, rfl⟩
    exact ⟨q, hq, by simp⟩

theorem sineProduct_pos_of_not_shell {s : ℝ} (hs : 0 < s)
    (hoff : ∀ q : ℕ, 1 ≤ q → (q : ℤ) % 36 ∈ mod36Residues → s ≠ (q : ℝ)) :
    0 < sineProduct s := by
  refine lt_of_le_of_ne (Finset.prod_nonneg fun _ _ => sq_nonneg _) ?_
  intro h
  obtain ⟨q, hq, hr, he⟩ := (sineProduct_eq_zero_iff hs).mp h.symm
  exact hoff q hq hr he

private theorem arc_shift (s : ℝ) (a k : ℤ) :
    arc (s - a) ^ 2 = arc (s - ((a + 36*k : ℤ) : ℝ)) ^ 2 := by
  unfold arc
  have he : Real.pi / 36 * (s - (a : ℝ)) =
      Real.pi / 36 * (s - ((a + 36*k : ℤ) : ℝ)) + k * Real.pi := by push_cast; ring
  rw [he, Real.sin_add_int_mul_pi, ← sq_abs, ← sq_abs (2 * Real.sin _),
    abs_mul, abs_mul, abs_zpow]
  simp [abs_mul]

private theorem product_split (i : Fin 15) (s : ℝ) :
    sineProduct s = arc (s - anchor i) ^ 2 * rest i s ^ 2 := by
  change (∏ a ∈ mod36Residues, arc (s - a) ^ 2) = _
  rw [← Finset.mul_prod_erase _ _ (anchor_info i).1]
  apply congrArg₂ (· * ·)
  · have h := arc_shift s (pivot i) ((anchor i : ℤ) / 36)
    rw [pivot, Int.emod_add_mul_ediv, Int.cast_natCast] at h
    exact h
  · unfold rest
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun a _ => arc_shift s a _

private theorem cell_lower {s b : ℝ} {i : Fin 15}
    (hs : s ∈ interval i) (hb : b ≤ (barrier i : ℝ)) :
    b * (s - anchor i) ^ 2 ≤ sineProduct s ∧
    (s ≠ (anchor i : ℝ) → b * (s - anchor i) ^ 2 < sineProduct s) := by
  have hd : |s - (anchor i : ℝ)| ≤ (radius i : ℝ) := by
    unfold radius
    push_cast
    rw [abs_le]
    exact ⟨by linarith [hs.1, le_max_left ((anchor i : ℝ) - lo i) ((hi i : ℝ) - anchor i)],
      le_max_of_le_right (sub_le_sub hs.2 le_rfl)⟩
  have hp : (0 : ℝ) < slope i := by exact_mod_cast (geometry i).2.2.1
  have hslope := pow_le_pow_left₀ (mul_nonneg hp.le (abs_nonneg _)) (slope_le i hd) 2
  rw [mul_pow, sq_abs, sq_abs] at hslope
  have h : ((slope i : ℝ) * rest i s) ^ 2 * (s - anchor i) ^ 2 ≤ sineProduct s := by
    rw [product_split, mul_pow, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hslope (sq_nonneg _)
  have hcoef := hb.trans_lt (rest_lower hs)
  exact ⟨(mul_le_mul_of_nonneg_right hcoef.le (sq_nonneg _)).trans h,
    fun hne => (mul_lt_mul_of_pos_right hcoef (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))).trans_le h⟩

private theorem cover {s : ℝ} (hs : s ∈ Ico (29 / 2 : ℝ) (101 / 2)) :
    ∃ i : Fin 15, s ∈ Ico (lo i : ℝ) (hi i : ℝ) := by
  let k := ⌊2 * s⌋₊
  have hk : (k : ℝ) ≤ 2 * s := Nat.floor_le (by linarith [hs.1])
  have hk' : 2 * s < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hl : 29 ≤ k := Nat.le_floor (by push_cast; linarith [hs.1])
  have hr : k < 101 := by exact_mod_cast (show (k : ℝ) < 101 by linarith [hs.2])
  obtain ⟨i, hl', hr'⟩ := coverIndices ⟨k, hr⟩ hl
  have h₁ : ((cell i).1 : ℝ) ≤ k := by exact_mod_cast (show (cell i).1 ≤ k from hl')
  have h₂ : (k : ℝ) + 1 ≤ (cell i).2.2 := by
    exact_mod_cast (show k + 1 ≤ (cell i).2.2 from hr')
  refine ⟨i, ?_⟩
  unfold lo hi
  rw [mem_Ico]
  push_cast
  constructor <;> linarith

theorem sineProduct_middle_lower {s : ℝ} (hs : s ∈ Ico (29 / 2 : ℝ) 23) :
    ∃ m : ℕ, m ∈ ({16, 19, 21} : Finset ℕ) ∧ (m : ℤ) % 36 ∈ mod36Residues ∧
      29 / 2 ≤ (m : ℝ) ∧ (m : ℝ) < 23 ∧
      (3 : ℝ) * (s - m) ^ 2 ≤ sineProduct s ∧
      (s ≠ (m : ℝ) → (3 : ℝ) * (s - m) ^ 2 < sineProduct s) ∧
      uIcc (m : ℝ) s ⊆ Icc (29 / 2 : ℝ) 23 := by
  obtain ⟨i, hcell⟩ := cover (s := s) ⟨hs.1, by linarith [hs.2]⟩
  obtain ⟨hp, hsmall, hlarge, _⟩ := anchor_info i
  have h : anchor i < 25 := by
    by_contra! h
    have h' : (23 : ℝ) ≤ lo i := by exact_mod_cast hlarge h
    exact hs.2.not_ge (h'.trans hcell.1)
  have hm := (hsmall h).1
  have hm' : (anchor i : ℝ) ∈ Ico (29 / 2 : ℝ) 23 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with he | he | he <;> norm_num [he]
  have hb : (3 : ℝ) ≤ barrier i := by simp [barrier, h]
  obtain ⟨hle, hlt⟩ := cell_lower (i := i) (Ico_subset_Icc_self hcell) hb
  exact ⟨anchor i, hm, hp, hm'.1, hm'.2, hle, hlt,
    uIcc_subset_Icc (Ico_subset_Icc_self hm') (Ico_subset_Icc_self hs)⟩

theorem sineProduct_far_lower {s : ℝ} (hs : 23 ≤ s) :
    ∃ m : ℕ, 25 ≤ m ∧ (m : ℤ) % 36 ∈ mod36Residues ∧
      (54 / 1000 : ℝ) * (s - m) ^ 2 ≤ sineProduct s ∧
      (s ≠ (m : ℝ) → (54 / 1000 : ℝ) * (s - m) ^ 2 < sineProduct s) ∧
      uIcc (m : ℝ) s ⊆ Ici (23 : ℝ) ∧ (s = 23 → m = 25) := by
  let q := ⌊(s - 29 / 2) / 36⌋₊
  let t := s - (q : ℝ) * 36
  have hq : (q : ℝ) ≤ (s - 29 / 2) / 36 := Nat.floor_le (by linarith)
  have hq' : (s - 29 / 2) / 36 < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht : t ∈ Ico (29 / 2 : ℝ) (101 / 2) := by
    dsimp only [t]
    constructor <;> linarith
  obtain ⟨i, hcell⟩ := cover ht
  obtain ⟨hp, hsmall, _, hboundary⟩ := anchor_info i
  let m := anchor i + 36 * q
  have hm : 25 ≤ m := by
    by_cases he : q = 0
    · have ht' : t = s := by simp [t, he]
      have h : 25 ≤ anchor i := by
        by_contra! h
        have h' : (hi i : ℝ) ≤ 23 := by exact_mod_cast (hsmall h).2
        linarith [hcell.2]
      omega
    · omega
  have hr : (m : ℤ) % 36 ∈ mod36Residues := by
    unfold m
    push_cast
    rw [Int.add_mul_emod_self_left]
    exact hp
  have hb : (54 / 1000 : ℝ) ≤ barrier i := by
    unfold barrier
    split <;> norm_num
  have he : t - anchor i = s - (m : ℝ) := by
    dsimp only [t, m]
    push_cast
    ring
  have hper : sineProduct t = sineProduct s := sineProduct_periodic.sub_nat_mul_eq q
  obtain ⟨hle, hlt⟩ := cell_lower (i := i) (Ico_subset_Icc_self hcell) hb
  rw [he, hper] at hle hlt
  refine ⟨m, hm, hr, hle, fun h => hlt (by intro e; apply h; linarith), ?_, ?_⟩
  · have hm' : (25 : ℝ) ≤ m := by exact_mod_cast hm
    intro x hx
    exact (le_min (by linarith : (23 : ℝ) ≤ m) hs).trans hx.1
  · intro h
    have hq₀ : q = 0 := by
      have hlt' : (q : ℝ) < 1 := by linarith
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast hlt'))
    have ht' : t = 23 := by simp [t, hq₀, h]
    rw [ht'] at hcell
    have he' := hboundary (by exact_mod_cast hcell.1) (by exact_mod_cast hcell.2)
    simp [m, hq₀, he']

end LJSineBarrier
