module

public import FormalChemResearch.Morse8GlobalMin.Forces

@[expose] public section
noncomputable section
namespace FormalChemResearch.Morse8GlobalMin

open FormalChemResearch.Common

/-! ### Rational interval arithmetic for the contraction certificate -/

structure Band where
  lo : ℚ
  hi : ℚ

def exactBand (r : ℚ) : Band := ⟨r, r⟩
def Band.holds (b : Band) (x : ℝ) : Prop := b.lo ≤ x ∧ x ≤ b.hi
def Band.mag (b : Band) : ℚ := max (-b.lo) b.hi

instance : Add Band := ⟨fun a b => ⟨a.lo + b.lo, a.hi + b.hi⟩⟩
instance : Neg Band := ⟨fun a => ⟨-a.hi, -a.lo⟩⟩
instance : Sub Band := ⟨fun a b => a + -b⟩
instance : Mul Band := ⟨fun a b =>
  ⟨min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)),
   max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))⟩⟩
instance : Inv Band := ⟨fun a => ⟨a.hi⁻¹, a.lo⁻¹⟩⟩

def bandSum {ι : Type} [Fintype ι] (b : ι → Band) : Band :=
  ⟨∑ i, (b i).lo, ∑ i, (b i).hi⟩

theorem exact_holds (r : ℚ) : (exactBand r).holds r := ⟨le_rfl, le_rfl⟩

variable {a b : Band} {x y : ℝ}

theorem Band.holds.bound (h : a.holds x) : |x| ≤ (a.mag : ℝ) := by
  simp only [mag, Rat.cast_max, Rat.cast_neg]
  exact abs_le.mpr ⟨neg_le.mp ((neg_le_neg h.1).trans (le_max_left _ _)),
    h.2.trans (le_max_right _ _)⟩

theorem Band.holds.add (h : a.holds x) (g : b.holds y) : (a + b).holds (x + y) := by
  change ((a.lo + b.lo : ℚ) : ℝ) ≤ _ ∧ _ ≤ ((a.hi + b.hi : ℚ) : ℝ)
  push_cast
  exact ⟨add_le_add h.1 g.1, add_le_add h.2 g.2⟩

theorem Band.holds.neg (h : a.holds x) : (-a).holds (-x) := by
  change ((-a.hi : ℚ) : ℝ) ≤ _ ∧ _ ≤ ((-a.lo : ℚ) : ℝ)
  push_cast
  exact ⟨neg_le_neg h.2, neg_le_neg h.1⟩

theorem Band.holds.sub (h : a.holds x) (g : b.holds y) : (a - b).holds (x - y) :=
  h.add g.neg

private theorem mul_endpoints (g : b.holds y) (z : ℝ) :
    min (z * b.lo) (z * b.hi) ≤ z * y ∧ z * y ≤ max (z * b.lo) (z * b.hi) := by
  rcases le_total 0 z with hz | hz
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left g.1 hz),
      le_max_of_le_right (mul_le_mul_of_nonneg_left g.2 hz)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left g.2 hz),
      le_max_of_le_left (mul_le_mul_of_nonpos_left g.1 hz)⟩

theorem Band.holds.mul (h : a.holds x) (g : b.holds y) : (a * b).holds (x * y) := by
  unfold holds
  change ((min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : ℚ) : ℝ) ≤
      x * y ∧ x * y ≤
      ((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : ℚ) : ℝ)
  simp only [Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  rcases le_total 0 y with hy | hy
  · exact ⟨min_le_of_left_le ((mul_endpoints g a.lo).1.trans
        (mul_le_mul_of_nonneg_right h.1 hy)),
      le_max_of_le_right ((mul_le_mul_of_nonneg_right h.2 hy).trans
        (mul_endpoints g a.hi).2)⟩
  · exact ⟨min_le_of_right_le ((mul_endpoints g a.hi).1.trans
        (mul_le_mul_of_nonpos_right h.2 hy)),
      le_max_of_le_left ((mul_le_mul_of_nonpos_right h.1 hy).trans
        (mul_endpoints g a.lo).2)⟩

theorem Band.holds.pos (h : a.holds x) (ha : 0 < a.lo) : 0 < x :=
  lt_of_lt_of_le (by exact_mod_cast ha) h.1

theorem Band.holds.inv (h : a.holds x) (ha : 0 < a.lo) : (a⁻¹).holds x⁻¹ := by
  change ((a.hi⁻¹ : ℚ) : ℝ) ≤ _ ∧ _ ≤ ((a.lo⁻¹ : ℚ) : ℝ)
  push_cast
  exact ⟨by simpa using one_div_le_one_div_of_le (h.pos ha) h.2,
    by simpa using one_div_le_one_div_of_le (show 0 < (a.lo : ℝ) by exact_mod_cast ha) h.1⟩

theorem sum_holds {ι : Type} [Fintype ι] {bs : ι → Band} {f : ι → ℝ}
    (h : ∀ i, (bs i).holds (f i)) : (bandSum bs).holds (∑ i, f i) := by
  simp only [bandSum, Band.holds, Rat.cast_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (h i).1, Finset.sum_le_sum fun i _ => (h i).2⟩

/-- A shared rational exponential enclosure built from the Common Taylor remainder. -/
def expRange (n : ℕ) (x : ℚ) : QInterval :=
  (QInterval.unitExp (x / 16) n).pow 16

theorem mem_expRange (n : ℕ) (x : ℚ) (hx : |x| ≤ 8) :
    QInterval.mem (Real.exp (x : ℝ)) (expRange n x) := by
  have hq : |x / 16| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 16)]
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 16)]
    norm_num
    linarith [abs_nonneg x]
  have h := QInterval.mem_pow (QInterval.mem_unitExp (x / 16) n hq) 16
  have hcast : Real.exp (x : ℝ) = (Real.exp (((x / 16 : ℚ) : ℝ))) ^ 16 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hcast]
  exact h

def expBand (n : ℕ) (x : ℚ) : Band :=
  let I := expRange n x
  ⟨I.lo, I.hi⟩

theorem mem_expBand (n : ℕ) (x : ℚ) (hx : |x| ≤ 8) :
    (expBand n x).holds (Real.exp (x : ℝ)) := by
  have h := mem_expRange n x hx
  exact h

structure Radial where
  r : Band
  u : Band

noncomputable def Radial.ok (w : Radial) (q : Band) : Bool :=
  decide (0 < w.r.lo ∧ 0 ≤ w.r.hi ∧ w.r.lo ^ 2 ≤ q.lo ∧ q.hi ≤ w.r.hi ^ 2 ∧
    |3 * (1 - w.r.lo)| ≤ 8 ∧ |3 * (1 - w.r.hi)| ≤ 8 ∧
    w.u.lo ≤ (expBand 18 (3 * (1 - w.r.hi))).lo ∧
    (expBand 18 (3 * (1 - w.r.lo))).hi ≤ w.u.hi)

def Radial.force (w : Radial) : Band := (w.u * w.u - w.u) * w.r⁻¹

def Radial.slope (w : Radial) : Band :=
  (exactBand (-3) * w.u * (w.u + w.u - exactBand 1) - w.force) * w.r⁻¹ * (w.r + w.r)⁻¹

theorem Radial.encloses (w : Radial) (h : w.ok a = true) (hx : a.holds x) :
    0 < x ∧ w.r.holds (Real.sqrt x) ∧ w.u.holds (morseU (Real.sqrt x)) := by
  obtain ⟨hp, hph, hl, hh, ha, hb, hu, hv⟩ := of_decide_eq_true h
  have hp' : 0 < (w.r.lo : ℝ) := by exact_mod_cast hp
  have hl' : (w.r.lo : ℝ) ^ 2 ≤ x := le_trans (by exact_mod_cast hl) hx.1
  have hh' : x ≤ (w.r.hi : ℝ) ^ 2 := hx.2.trans (by exact_mod_cast hh)
  have hr := Real.le_sqrt_of_sq_le hl'
  have hs := Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hph, hh'⟩
  have h₁ := ((Rat.cast_le (K := ℝ)).mpr hu).trans (mem_expBand 18 _ hb).1
  have h₂ := (mem_expBand 18 _ ha).2.trans ((Rat.cast_le (K := ℝ)).mpr hv)
  push_cast at h₁ h₂
  have hmU : morseU (Real.sqrt x) = Real.exp (3 * (1 - Real.sqrt x)) := rfl
  refine ⟨(sq_pos_of_pos hp').trans_le hl', ⟨hr, hs⟩, ?_⟩
  rw [hmU]
  exact ⟨h₁.trans (Real.exp_le_exp.mpr (by linarith only [hs])),
    (Real.exp_le_exp.mpr (by linarith only [hr])).trans h₂⟩

theorem Radial.force_bound (w : Radial) (hp : 0 < w.r.lo) (hr : w.r.holds x)
    (hu : w.u.holds (morseU x)) : w.force.holds (morseGamma x) := by
  rw [morseGamma, pow_two, div_eq_mul_inv]
  exact ((hu.mul hu).sub hu).mul (hr.inv hp)

private theorem sec_exp (x y : ℝ) (hx : a.holds (Real.exp x)) (hy : a.holds (Real.exp y)) :
    ∃ t, a.holds t ∧ Real.exp x - Real.exp y = t * (x - y) := by
  rcases eq_or_ne x y with he | he
  · subst y
    exact ⟨_, hx, by ring⟩
  have H (p q : ℝ) : Real.exp q * (p - q) ≤ Real.exp p - Real.exp q := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (p - q)) (Real.exp_pos q).le
    rw [← Real.exp_add, add_sub_cancel] at h
    linarith only [h]
  refine ⟨(Real.exp x - Real.exp y) / (x - y), ?_,
    (div_mul_cancel₀ _ (sub_ne_zero.mpr he)).symm⟩
  rcases lt_or_gt_of_ne he with h | h
  · exact ⟨hx.1.trans ((le_div_iff_of_neg (sub_neg.mpr h)).mpr (by linarith only [H y x])),
      ((div_le_iff_of_neg (sub_neg.mpr h)).mpr (H x y)).trans hy.2⟩
  · exact ⟨hy.1.trans ((le_div_iff₀ (sub_pos.mpr h)).mpr (H x y)),
      ((div_le_iff₀ (sub_pos.mpr h)).mpr (by linarith only [H y x])).trans hx.2⟩

theorem Radial.secant (w : Radial) (h : w.ok a = true) (hx : a.holds x) (hy : a.holds y) :
    ∃ t, w.slope.holds t ∧
      morseGamma (Real.sqrt x) - morseGamma (Real.sqrt y) = t * (x - y) := by
  obtain ⟨px, rx, ux⟩ := w.encloses h hx
  obtain ⟨py, ry, uy⟩ := w.encloses h hy
  obtain ⟨s, hs, he⟩ := sec_exp _ _ ux uy
  have hp := (of_decide_eq_true h).1
  have ht : 0 < (w.r + w.r).lo := add_pos hp hp
  refine ⟨_, (((((exact_holds (-3)).mul hs).mul ((ux.add uy).sub (exact_holds 1))).sub
    (w.force_bound hp ry uy)).mul (rx.inv hp)).mul ((rx.add ry).inv ht), ?_⟩
  change morseU (Real.sqrt x) - morseU (Real.sqrt y) = _ at he
  have he' : morseU (Real.sqrt x) - morseU (Real.sqrt y) =
      -3 * s * (Real.sqrt x - Real.sqrt y) := by
    rw [he]
    unfold rho
    ring
  have eq : x - y = (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) := by
    nlinarith only [Real.sq_sqrt px.le, Real.sq_sqrt py.le]
  rw [eq]
  push_cast
  unfold morseGamma
  have p := Real.sqrt_pos_of_pos px
  have q := Real.sqrt_pos_of_pos py
  field_simp
  linear_combination (Real.sqrt y * (morseU (Real.sqrt x) + morseU (Real.sqrt y) - 1)) * he'

end FormalChemResearch.Morse8GlobalMin
