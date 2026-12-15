import PerdewSunSchurPSD6.S6Assembly

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace PerdewSunSchurPSD6

/-- Absolute-coefficient bound with each monomial maximized on `[xmin,∞)`. -/
def lagTail (k : ℕ) (xmin : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), |(lag k).coeff j| *
    (max (j : ℝ) xmin ^ j * Real.exp (-max (j : ℝ) xmin))

theorem lagTail_nonneg (k : ℕ) (xmin : ℝ) : 0 ≤ lagTail k xmin := by
  refine Finset.sum_nonneg fun j _ => ?_
  have h : 0 ≤ max (j : ℝ) xmin := (Nat.cast_nonneg j).trans (le_max_left _ _)
  positivity

theorem s7_monomial_tail_le (j : ℕ) {xmin x : ℝ} (hx : 0 ≤ x) (h : xmin ≤ x) :
    x ^ j * Real.exp (-x) ≤ max (j : ℝ) xmin ^ j * Real.exp (-max (j : ℝ) xmin) := by
  rcases le_total (j : ℝ) xmin with hj | hj
  · rw [max_eq_right hj]
    exact pow_mul_exp_antitoneOn j hj (hj.trans h) h
  rw [max_eq_left hj]
  have hp := pow_mul_exp_neg_half_le j (show 0 ≤ 2 * x by positivity)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), mul_pow, mul_pow,
    mul_assoc, mul_assoc] at hp
  exact (mul_le_mul_iff_of_pos_left (by positivity : (0 : ℝ) < 2 ^ j)).mp hp

theorem lagTail_sound (k : ℕ) {xmin x : ℝ} (hx : 0 ≤ x) (h : xmin ≤ x) :
    |(lag k).eval x| * Real.exp (-x) ≤ lagTail k xmin := by
  refine (mul_le_mul_of_nonneg_right (lag_eval_abs_le_lagAbsPoly k hx)
    (Real.exp_pos _).le).trans ?_
  rw [lagAbsPoly, Finset.sum_mul, lagTail]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (s7_monomial_tail_le j hx h) (abs_nonneg _)

theorem s7_hermiteSingle6_tail_le {p : ℝ} (hp : 0 < p) (k : ℕ) {xmin u : ℝ}
    (h : xmin ≤ p * u ^ 2) :
    |hermiteSingle6 p k u| ≤ s6Pi32 p * lagTail k xmin := by
  change |s6Pi32 p * (lag k).eval (p * u ^ 2) * Real.exp (-(p * u ^ 2))| ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg (s6Pi32_nonneg hp.le),
    abs_of_pos (Real.exp_pos _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (lagTail_sound k (by positivity) h) (s6Pi32_nonneg hp.le)

/-- For a pair with second width `q = pⱼ t²`, both ratio weights are at most one
and the combined width is at most `q`. -/
theorem s7_hermitePair6_tail_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (k l : ℕ) (u : ℝ) :
    |hermitePair6 p q k l u| ≤ s6Pi32 q * lagTail (k + l) 0 := by
  have hw : 0 < p * q / (p + q) := by positivity
  have hs : p * q / (p + q) ≤ q := by
    rw [div_le_iff₀ (by positivity : 0 < p + q)]
    nlinarith
  have hwq : s6Pi32 (p * q / (p + q)) ≤ s6Pi32 q :=
    Real.rpow_le_rpow (div_nonneg hw.le Real.pi_pos.le)
      (div_le_div_of_nonneg_right hs Real.pi_pos.le) (by norm_num)
  have hfac : (q / (p + q)) ^ k * (p / (p + q)) ^ l ≤ 1 :=
    (mul_le_of_le_one_left (by positivity)
      (ratio_pow_le_one (by positivity) hq.le (by linarith) k)).trans
      (ratio_pow_le_one (by positivity) hp.le (by linarith) l)
  rw [hermitePair6, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (q / (p + q)) ^ k * (p / (p + q)) ^ l)]
  refine (mul_le_of_le_one_left (abs_nonneg _) hfac).trans ?_
  exact (s7_hermiteSingle6_tail_le hw (k + l) (by positivity : 0 ≤ p * q / (p + q) * u ^ 2)).trans
    (mul_le_mul_of_nonneg_right hwq (lagTail_nonneg _ _))

/-- Entrywise form of the Gaussian contribution. Both the scaled column
and the pair carry `hi * t₀³`; only the direct column uses the lower endpoint. -/
def s7HermSmallIv (cs : ComplexCertSpec) (t0 lo hi : ℝ) :
    Option (Fin cs.nE × Fin 7) → Option (Fin cs.nE × Fin 7) → ℝ
  | none, none => 0
  | some (i, k), none => hi * (s6Pi32 (cs.p i) * lagTail k.val (cs.p i * lo ^ 2))
  | none, some (j, l) => hi * (t0 ^ 3 * s6Pi32 (cs.p j) * lagTail l.val 0)
  | some (_, k), some (j, l) =>
      hi * (t0 ^ 3 * s6Pi32 (cs.p j) * lagTail (k.val + l.val) 0)

/-- Yukawa direct decay starts at `lo`. Other entries use the Stage 6
scaled and pair bounds, which already contain the factor `t₀²`. -/
def s7YukSmallIv (cs : ComplexCertSpec) (t0 lo hi : ℝ) :
    Option (Fin cs.nY) → Option (Fin cs.nY) → ℝ
  | some i, none => cs.y i ^ 2 / (4 * Real.pi) * Real.exp (-cs.y i * lo)
  | i, j => s6YukSmall cs t0 hi i j

theorem s7_hermiteEntry6_interval_le {cs : ComplexCertSpec} {t t0 u lo hi : ℝ}
    (ht : 0 < t) (htt : t ≤ t0) (hlo : 0 ≤ lo) (hlu : lo ≤ u) (huh : u ≤ hi) :
    ∀ i j, u * |hermiteEntry6 cs.p 1 t u i j| ≤ s7HermSmallIv cs t0 lo hi i j := by
  have hu := hlo.trans hlu
  have hhi := hu.trans huh
  have hscaled (j : Fin cs.nE) (n : ℕ) :
      s6Pi32 (cs.p j * t ^ 2) * lagTail n 0 ≤ t0 ^ 3 * s6Pi32 (cs.p j) * lagTail n 0 := by
    rw [s6Pi32_mul_sq (cs.p_pos j) ht]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ht.le htt 3) (s6Pi32_nonneg (cs.p_pos j).le)) (lagTail_nonneg _ _)
  rintro (_ | ⟨i, k⟩) (_ | ⟨j, l⟩)
  · simp [hermiteEntry6, s7HermSmallIv]
  · refine mul_le_mul huh ?_ (abs_nonneg _) hhi
    exact (s7_hermiteSingle6_tail_le (mul_pos (cs.p_pos j) (pow_pos ht 2)) l.val
      (mul_nonneg (mul_nonneg (cs.p_pos j).le (sq_nonneg t)) (sq_nonneg u))).trans (hscaled j l.val)
  · simp only [hermiteEntry6, one_pow, mul_one, s7HermSmallIv]
    exact mul_le_mul huh (s7_hermiteSingle6_tail_le (cs.p_pos i) k.val
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo hlu 2) (cs.p_pos i).le)) (abs_nonneg _) hhi
  · refine mul_le_mul huh ?_ (abs_nonneg _) hhi
    exact (s7_hermitePair6_tail_le (mul_pos (cs.p_pos i) (pow_pos one_pos 2))
      (mul_pos (cs.p_pos j) (pow_pos ht 2)) k.val l.val u).trans (hscaled j _)

theorem s7_yukawaEntry6_interval_le {cs : ComplexCertSpec} {t t0 u lo hi : ℝ}
    (ht : 0 < t) (htt : t ≤ t0) (ht1 : t0 ≤ 1) (hu : 0 < u) (hlu : lo ≤ u) (huh : u ≤ hi) :
    ∀ i j, u * |yukawaEntry6 cs.y 1 t u i j| ≤ s7YukSmallIv cs t0 lo hi i j := by
  have h := yukawaEntry6_abs_le_small (cs := cs) ht htt ht1 hu huh
  rintro (_ | i) (_ | j)
  · exact h none none
  · exact h none (some j)
  · simp only [yukawaEntry6, mul_one, s7YukSmallIv, yukawaSingle_abs_eq (cs.y_pos i) hu]
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlu (neg_nonpos.mpr (cs.y_pos i).le))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
    exact le_of_eq (by field_simp)
  · exact h (some i) (some j)

/-- `contact + t₀² (Yscaled + hi (Ypair + t₀ Epair))`, distributed
over the entries so that the factors refer to the original Gram columns. -/
def s7SmallScaleSpecBound (cs : ComplexCertSpec) (t0 lo hi : ℝ) : ℝ :=
  (∑ b, ∑ i, ∑ j, cBlockAbsWeight (cs.E b) i j * s7HermSmallIv cs t0 lo hi i j) +
    ∑ b, ∑ i, ∑ j, cBlockAbsWeight (cs.Y b) i j * s7YukSmallIv cs t0 lo hi i j

theorem s7_block_interval_le {ι : Type} [Fintype ι] (B : CBlock ι)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (M : Option ι → Option ι → ℝ)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hb : ∀ i j, u * |K 1 t u i j| ≤ M i j) :
    |t * u * cBlockReal B K 1 t u| ≤ ∑ i, ∑ j, cBlockAbsWeight B i j * M i j := by
  rw [abs_mul, abs_of_pos (mul_pos ht hu)]
  refine (mul_le_mul_of_nonneg_left (abs_cBlockReal_le B K ht) (mul_pos ht hu).le).trans ?_
  rw [← mul_assoc, mul_comm t u, mul_assoc u t, mul_inv_cancel₀ ht.ne', mul_one]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb i j) (cBlockAbsWeight_nonneg _ _ _)

theorem s7_smallScaleKernel_interval_le (cs : ComplexCertSpec) {t t0 u lo hi : ℝ}
    (ht : 0 < t) (htt : t ≤ t0) (ht1 : t0 ≤ 1) (hu : 0 < u)
    (hlo : 0 ≤ lo) (hlu : lo ≤ u) (huh : u ≤ hi) :
    |t * u * complexOffDiagKernel cs 1 t u| ≤ s7SmallScaleSpecBound cs t0 lo hi := by
  rw [complexOffDiagKernel, mul_add, Finset.mul_sum, Finset.mul_sum, s7SmallScaleSpecBound]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ =>
      s7_block_interval_le (cs.E b) _ _ ht hu (s7_hermiteEntry6_interval_le ht htt hlo hlu huh))
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ =>
      s7_block_interval_le (cs.Y b) _ _ ht hu (s7_yukawaEntry6_interval_le ht htt ht1 hu hlu huh))

/-- An interval is specified by its right endpoint and a certified profile
floor. Its left endpoint is the preceding right endpoint, initially zero. -/
structure S7RadialPanel where
  hi : ℝ
  hmin : ℝ

/-- For a piecewise affine profile it suffices to check both endpoints
of each segment clipped to the radial panel. -/
theorem s7_affine_profile_floor {h : ℝ → ℝ} {lo hi hmin : ℝ}
    (hsegments : ∀ u ∈ Set.Ioc lo hi, ∃ a b m c : ℝ, a ≤ u ∧ u ≤ b ∧
      h u = m * u + c ∧ hmin ≤ m * max a lo + c ∧ hmin ≤ m * min b hi + c) :
    ∀ u ∈ Set.Ioc lo hi, hmin ≤ h u := by
  intro u hu
  obtain ⟨a, b, m, c, hl, hr, he, hleft, hright⟩ := hsegments u hu
  rw [he]
  rcases le_total 0 m with hm | hm
  · exact hleft.trans (add_le_add_left (mul_le_mul_of_nonneg_left (max_le hl hu.1.le) hm) c)
  · exact hright.trans (add_le_add_left (mul_le_mul_of_nonpos_left (le_min hr hu.2) hm) c)

def S7SmallScaleIntervalOK (cs : ComplexCertSpec) (t0 lo : ℝ) (h : ℝ → ℝ)
    (p : S7RadialPanel) : Prop :=
  lo < p.hi ∧
  (∀ u ∈ Set.Ioc lo p.hi, p.hmin ≤ h u) ∧
  t0 ^ 2 * (t0 + 2 * s7SmallScaleSpecBound cs t0 lo p.hi) ≤ p.hmin

/-- Check increasing endpoints, each local budget and the exact terminal cutoff. -/
def S7SmallScaleFrom (cs : ComplexCertSpec) (t0 U : ℝ) (h : ℝ → ℝ) :
    ℝ → List S7RadialPanel → Prop
  | lo, [] => lo = U
  | lo, p :: ps => S7SmallScaleIntervalOK cs t0 lo h p ∧ S7SmallScaleFrom cs t0 U h p.hi ps

/-- Only the strip geometry and damping are inherited. The single global
`boundM` and `hmin` fields of `SmallScaleData` are superseded by the panels. -/
def S7SmallScalePartitionOK (cs : ComplexCertSpec) (d : SmallScaleData)
    (h : ℝ → ℝ) (ps : List S7RadialPanel) : Prop :=
  0 < d.t0 ∧ d.t0 ≤ 1 ∧ 0 < d.alpha ∧ 0 < d.Uslab ∧
    S7SmallScaleFrom cs d.t0 d.Uslab h 0 ps

theorem s7_smallScale_interval_sound {cs : ComplexCertSpec} {t0 lo α : ℝ}
    {h : ℝ → ℝ} {p : S7RadialPanel} (hok : S7SmallScaleIntervalOK cs t0 lo h p)
    (ha : 0 < α) (ht1 : t0 ≤ 1) (hlo : 0 ≤ lo)
    {t u : ℝ} (ht : 0 < t) (htt : t ≤ t0) (hu : u ∈ Set.Ioc lo p.hi)
    (hh : 0 ≤ h (t * u)) :
    smallScaleResidual α (fun t u => complexOffDiagKernel cs 1 t u) t u ≤
      h u / u + t ^ 6 * h (t * u) / u := by
  have hu0 := hlo.trans_lt hu.1
  have hK := s7_smallScaleKernel_interval_le cs ht htt ht1 hu0 hlo hu.1.le hu.2
  have hb := mul_le_mul (pow_le_pow_left₀ ht.le htt 2)
    (add_le_add htt (mul_le_mul_of_nonneg_left hK (by norm_num : (0 : ℝ) ≤ 2)))
    (by positivity) (sq_nonneg t0)
  apply (mul_le_mul_iff_of_pos_left hu0).mp
  have hres : u * smallScaleResidual α (fun t u => complexOffDiagKernel cs 1 t u) t u =
      t ^ 2 * (t + 2 * (t * u * complexOffDiagKernel cs 1 t u)) -
        α * t ^ 3 * (1 + t) * u := by
    unfold smallScaleResidual
    field_simp
  rw [hres, mul_add u, mul_div_cancel₀ _ hu0.ne', mul_div_cancel₀ _ hu0.ne']
  refine (sub_le_self _ (by positivity)).trans ?_
  refine le_trans ?_ ((hb.trans hok.2.2).trans ((hok.2.1 u hu).trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) hh))))
  gcongr
  exact le_abs_self _

theorem s7_smallScale_cover {cs : ComplexCertSpec} {t0 U : ℝ} {h : ℝ → ℝ}
    {ps : List S7RadialPanel} {a u : ℝ} (hps : S7SmallScaleFrom cs t0 U h a ps)
    (ha : 0 ≤ a) (hu : a < u) (huU : u ≤ U) :
    ∃ (lo : ℝ) (p : S7RadialPanel), 0 ≤ lo ∧ u ∈ Set.Ioc lo p.hi ∧ S7SmallScaleIntervalOK cs t0 lo h p := by
  induction ps generalizing a with
  | nil =>
    rw [S7SmallScaleFrom] at hps
    exact False.elim ((not_lt_of_ge huU) (hps ▸ hu))
  | cons p ps ih =>
    rw [S7SmallScaleFrom] at hps
    rcases le_or_gt u p.hi with hup | hup
    · exact ⟨a, p, ha, ⟨hu, hup⟩, hps.1⟩
    · exact ih hps.2 (ha.trans hps.1.1.le) hup

/-- The scaled radius may fall in a different panel. Its nonnegative
profile value follows from that panel's budget and the absolute kernel bound. -/
theorem s7_smallScale_partition_sound (cs : ComplexCertSpec) (d : SmallScaleData)
    (h : ℝ → ℝ) (ps : List S7RadialPanel) (hok : S7SmallScalePartitionOK cs d h ps) :
    ∀ t u : ℝ, 0 < t → t ≤ (d.t0 : ℝ) → 0 < u → u ≤ (d.Uslab : ℝ) →
      smallScaleResidual (d.alpha : ℝ) (fun t u => complexOffDiagKernel cs 1 t u) t u ≤
        h u / u + t ^ 6 * h (t * u) / u := by
  obtain ⟨_, ht1, ha, _, hps⟩ := hok
  intro t u ht htt hu huU
  have ht1' : (d.t0 : ℝ) ≤ 1 := by exact_mod_cast ht1
  obtain ⟨lo, p, hlo, hup, hp⟩ := s7_smallScale_cover hps le_rfl hu huU
  refine s7_smallScale_interval_sound hp (by exact_mod_cast ha) ht1' hlo ht htt hup ?_
  have htu := mul_pos ht hu
  have htuU := (mul_le_of_le_one_left hu.le (htt.trans ht1')).trans huU
  obtain ⟨a, q, ha0, htuq, hq⟩ := s7_smallScale_cover hps le_rfl htu htuU
  have hM := (abs_nonneg _).trans
    (s7_smallScaleKernel_interval_le cs ht htt ht1' htu ha0 htuq.1.le htuq.2)
  exact (mul_nonneg (sq_nonneg _) (add_nonneg (ht.le.trans htt)
    (mul_nonneg (by norm_num) hM))).trans (hq.2.2.trans (hq.2.1 _ htuq))

end PerdewSunSchurPSD6
