module

public import FormalChemResearch.PerdewSunFx.Sub120.Windows

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

open Real Set MeasureTheory

private theorem oscillation (c a b : ℝ) (hc : |c| ≤ 1) (ha : 0 < a) (hab : a ≤ b) :
    c * (∫ t in a..b, sinc t) ≤ 2/a := by
  let f := fun x : ℝ => -(1+c*cos x)/x
  let d := fun x : ℝ => (c*sin x*x + (1+c*cos x))/x^2
  have h₀ (x) (hx : x ∈ uIcc a b) : 0 < x := ha.trans_le ((uIcc_of_le hab ▸ hx : x ∈ Icc a b).1)
  have hd (x) (hx : x ∈ uIcc a b) : HasDerivAt f (d x) x := by
    have hn := (h₀ x hx).ne'
    convert! (((hasDerivAt_cos x).const_mul c).const_add 1).neg.div (hasDerivAt_id x) hn using 1
    unfold d
    simp only [id_eq,Pi.neg_apply]
    ring
  have hi : IntervalIntegrable d volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx => pow_ne_zero 2 (h₀ x hx).ne')
  have hcos (x : ℝ) : |c*cos x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one x)).trans hc
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_mono_on hab
    (continuous_const.mul continuous_sinc |>.intervalIntegrable _ _) hi ?_).trans ?_
  · intro x hx
    have h := ha.trans_le hx.1
    dsimp only [d, Pi.mul_apply]
    rw [sinc_of_ne_zero h.ne']
    field_simp
    linarith [(abs_le.mp (hcos x)).1]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    have hb := ha.trans_le hab
    have h₁ : f b ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (by linarith [(abs_le.mp (hcos b)).1]) hb.le
    have h₂ : -f a ≤ 2/a := by
      unfold f
      rw [← neg_div, neg_neg]
      exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hcos a)).2]) ha.le
    linarith

theorem sinc_tail {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |∫ t in a..b, sinc t| ≤ 2/a := by
  have hu := oscillation 1 a b (by norm_num) ha hab
  have hl := oscillation (-1) a b (by norm_num) ha hab
  exact abs_le.mpr ⟨by linarith, by linarith⟩

noncomputable section

def wave (a : ℝ) (b : Band) (x : ℝ) :=
  (Ioc (b.start:ℝ) b.stop).indicator (fun _ => (b.height:ℝ)) (x/a)

theorem wave_support {a : ℝ} (ha : 0 < a) (b : Band) (x : ℝ) :
    wave a b x = (Ioc (b.start*a) (b.stop*a)).indicator (fun _ => (b.height:ℝ)) x := by
  simp [wave, indicator,lt_div_iff₀ ha,div_le_iff₀ ha]

theorem band_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p q : Band) :
    let l := max (p.start*a) (q.start*b)
    let r := min (p.stop*a) (q.stop*b)
    Integrable (fun t => wave a p t * wave b q t * sinc t) ∧
      (∫ t, wave a p t * wave b q t * sinc t) =
        if l ≤ r then (p.height:ℝ)*q.height*(∫ t in l..r, sinc t) else 0 := by
  intro l r
  have eq : (fun t => wave a p t * wave b q t * sinc t) =
      (Ioc l r).indicator (fun t => (p.height:ℝ)*q.height*sinc t) := by
    funext t
    rw [wave_support ha, wave_support hb]
    simp only [l,r,indicator,mem_Ioc,max_lt_iff, le_min_iff]
    split_ifs <;> first | ring1 | tauto
  rw [eq]
  have hi : IntegrableOn (fun t => (p.height:ℝ)*q.height*sinc t) (Ioc l r) :=
    ((continuous_const.mul continuous_sinc).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  refine ⟨hi.integrable_indicator measurableSet_Ioc,?_⟩
  rw [integral_indicator measurableSet_Ioc, integral_const_mul]
  split
  · rename_i h
    rw [intervalIntegral.integral_of_le h]
  · rename_i h
    simp [Ioc_eq_empty_of_le (le_of_not_ge h)]

def radiusCost (p : Band) : ℚ := 2 * p.height.natAbs / p.start

def rightCost (qs : List Band) : ℚ := (qs.map fun q => (q.height.natAbs:ℚ)).sum

def leftCost (ps : List Band) : ℚ := (ps.map radiusCost).sum

def familyCost (rows : List FilterRow) : ℚ :=
  (rows.map fun r => (r.1 / (2^33:ℚ)) * (leftCost r.2 * rightCost r.2)).sum

theorem exact_tail : familyCost data = 112970458669771 / 56822417326080 := by decide +kernel

private theorem band_tail {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p q : Band) (hp : 0 < p.start) :
    a * |∫ t, wave a p t * wave b q t * sinc t| ≤ (radiusCost p : ℝ) * q.height.natAbs := by
  rw [(band_integral ha hb p q).2]
  unfold radiusCost
  push_cast
  split
  · rename_i h
    have h₀ : 0 < p.start*a := by positivity
    have hh := h₀.trans_le (le_max_left _ (q.start*b))
    have he := (sinc_tail hh h).trans (div_le_div_of_nonneg_left
      (by norm_num) h₀ (le_max_left _ _))
    rw [abs_mul,abs_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ |(p.height:ℝ)| * |(q.height:ℝ)|)) ha.le).trans_eq ?_
    field_simp
    norm_cast
    simp
  · rw [abs_zero,mul_zero]
    positivity

private theorem right_tail {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : Band)
    (hp : 0 < p.start) (qs : List Band) :
    Integrable (fun t => wave a p t * (step qs).f (t/b) * sinc t) ∧
    a * |∫ t, wave a p t * (step qs).f (t/b) * sinc t| ≤ radiusCost p * (rightCost qs : ℝ) := by
  induction qs with
  | nil => simp [step,rightCost]
  | cons q qs ih =>
    have e (x) : (step (q :: qs)).f (x/b) = wave b q x + (step qs).f (x/b) := rfl
    simp_rw [e, mul_add, add_mul]
    have hi := (band_integral ha hb p q).1
    refine ⟨hi.add ih.1, ?_⟩
    rw [integral_add hi ih.1]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) ha.le).trans ?_
    rw [mul_add]
    refine (add_le_add (band_tail ha hb p q hp) ih.2).trans_eq ?_
    simp [rightCost,mul_add]

private theorem row_tail {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ps qs : List Band)
    (hp : ∀ p ∈ ps, 0 < p.start) :
    Integrable (fun t => (step ps).f (t/a) * (step qs).f (t/b) * sinc t) ∧
    a * |∫ t, (step ps).f (t/a) * (step qs).f (t/b) * sinc t| ≤
      (leftCost ps : ℝ) * (rightCost qs : ℝ) := by
  induction ps with
  | nil => simp [step,leftCost]
  | cons p ps ih =>
    have e (x) : (step (p :: ps)).f (x/a) = wave a p x + (step ps).f (x/a) := rfl
    simp_rw [e, add_mul]
    have hi := right_tail ha hb p (hp p List.mem_cons_self) qs
    have hj := ih (fun q hq => hp q (List.mem_cons_of_mem p hq))
    refine ⟨hi.1.add hj.1, ?_⟩
    rw [integral_add hi.1 hj.1]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) ha.le).trans ?_
    rw [mul_add]
    refine (add_le_add hi.2 hj.2).trans_eq ?_
    simp [leftCost,add_mul]

private theorem family_tail {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (rows : List FilterRow) (h : ∀ r ∈ rows, ∀ p ∈ r.2, 0 < p.start) :
    a * Envelope.superpose (fun r : FilterRow => step r.2) Prod.fst (2^33) rows a b ≤
      (familyCost rows : ℝ) := by
  induction rows with
  | nil => simp [familyCost,Envelope.superpose]
  | cons r rs ih =>
    have hi := ih (fun s hs => h s (List.mem_cons_of_mem r hs))
    have hr : a * (step r.2).correction a b ≤ (leftCost r.2:ℝ) * (rightCost r.2:ℝ) :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) ha.le).trans
        (row_tail ha hb r.2 r.2 (h r List.mem_cons_self)).2
    have hc := mul_le_mul_of_nonneg_left hr (by positivity : (0:ℝ) ≤ r.1 / (2^33:ℕ))
    unfold Envelope.superpose familyCost at hi ⊢
    simp only [List.map_cons,List.sum_cons,mul_add,Rat.cast_add,Rat.cast_mul,
      Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat]
    norm_num at hc hi ⊢
    exact add_le_add (by rw [mul_left_comm]; exact hc) hi

theorem tail_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * G a b ≤ 112970458669771 / 56822417326080 := by
  have hr := family_tail ha hb data (by
    intro r hr p hp
    have h := List.all_eq_true.mp (List.all_eq_true.mp data_valid.2 r hr) p hp
    have h₀ := (of_decide_eq_true h).1
    exact lt_of_lt_of_le (by norm_num : 0 < (3:ℕ)) h₀)
  rw [exact_tail] at hr
  norm_num at hr ⊢
  exact hr

theorem tail_nonpositive {a b : ℝ} (ha : 2 ≤ a) (hb : 0 < b) :
    1 - a - b + G a b ≤ 0 := by
  have ht := tail_bound (by linarith : 0 < a) hb
  by_contra! h
  nlinarith [mul_pos (by linarith : 0 < a) h]

theorem exchange_of_interior
    (h : ∀ x y, 0 < x → x ≤ y → y < 2 → x^3*y^3*(1 - x - y + G y x) ≤
      x^6*curve (0,657925) knots x + y^6*curve (0,657925) knots y) :
    ExchangeBound (ENNReal.ofReal coefficient) := by
  intro n u ν hp
  refine exchange_of_control_inequality ?_ u ν hp
  intro x y hx hy
  rcases lt_or_ge y 2 with hlt|hle
  · exact h x y hx hy hlt
  · have hy' := hx.trans_le hy
    have hn := tail_nonpositive hle hx
    have hc := curve_nonnegative (0,657925) knots
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [hn])).trans
      (add_nonneg (mul_nonneg (by positivity) (hc x)) (mul_nonneg (by positivity) (hc y)))

end
end FormalChemResearch.PerdewSunFx.Sub120
