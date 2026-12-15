import Conjectures.CoupledCluster.CCMajorant
import Conjectures.CoupledCluster.CCResolventDegree

/-! # Coupled-cluster discriminants, global real roots, and re-centered continuation -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace W4_CoupledCluster.CCFoldBifurcation

open W4_CoupledCluster.CCMajorant
open Set Metric

/-! ## Minimal-basis hydrogen -/

def h2Residual (Δ K t : ℝ) : ℝ := K + 2 * Δ * t - K * t ^ 2

def tPhys (Δ K : ℝ) : ℝ := (Δ - Real.sqrt (Δ ^ 2 + K ^ 2)) / K

def tSpur (Δ K : ℝ) : ℝ := (Δ + Real.sqrt (Δ ^ 2 + K ^ 2)) / K

theorem h2_discriminant_pos {Δ K : ℝ} (hΔ : 0 < Δ) (hK : 0 < K) :
    0 < 4 * (Δ ^ 2 + K ^ 2) := by positivity

theorem h2_exact_roots {Δ K : ℝ} (hΔ : 0 < Δ) (hK : 0 < K) :
    h2Residual Δ K (tPhys Δ K) = 0 ∧ h2Residual Δ K (tSpur Δ K) = 0 ∧
    -1 < tPhys Δ K ∧ tPhys Δ K < 0 ∧ 1 < tSpur Δ K ∧
    ∀ t, h2Residual Δ K t = 0 ↔ t = tPhys Δ K ∨ t = tSpur Δ K := by
  let s := Real.sqrt (Δ ^ 2 + K ^ 2)
  have hs : s ^ 2 = Δ ^ 2 + K ^ 2 := Real.sq_sqrt (by positivity)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hroots (t : ℝ) : h2Residual Δ K t = 0 ↔ t = tPhys Δ K ∨ t = tSpur Δ K := by
    change K + 2 * Δ * t - K * t ^ 2 = 0 ↔ t = (Δ - s) / K ∨ t = (Δ + s) / K
    rw [eq_div_iff hK.ne', eq_div_iff hK.ne']
    have hfac : (t * K - (Δ - s)) * (t * K - (Δ + s)) =
        -K * (K + 2 * Δ * t - K * t ^ 2) := by linear_combination -hs
    rw [← sub_eq_zero (a := t * K) (b := Δ - s), ← sub_eq_zero (a := t * K) (b := Δ + s),
      ← mul_eq_zero, hfac, mul_eq_zero]
    simp [hK.ne']
  refine ⟨(hroots _).2 (Or.inl rfl), (hroots _).2 (Or.inr rfl), ?_, ?_, ?_, hroots⟩
  · change -1 < (Δ - s) / K
    rw [lt_div_iff₀ hK]
    nlinarith [mul_pos hΔ hK, sq_lt_sq₀ hs₀ (add_nonneg hΔ.le hK.le) |>.1
      (show s ^ 2 < (Δ + K) ^ 2 by nlinarith [mul_pos hΔ hK])]
  · change (Δ - s) / K < 0
    exact div_neg_of_neg_of_pos (sub_neg.mpr ((sq_lt_sq₀ hΔ.le hs₀).1 (by nlinarith [sq_pos_of_pos hK]))) hK
  · change 1 < (Δ + s) / K
    rw [lt_div_iff₀ hK]
    linarith [(sq_lt_sq₀ hK.le hs₀).1 (show K ^ 2 < s ^ 2 by nlinarith [sq_pos_of_pos hΔ])]

def h2Majorant (Δ K : ℝ) (hΔ : 0 < Δ) (hK : 0 < K) : QuarticMajorant where
  β₀ := K / (2 * Δ)
  M₂ := K / Δ
  M₃ := 0
  M₄ := 0
  hβ₀ := by positivity
  hM₂ := by positivity
  hM₃ := le_rfl
  hM₄ := le_rfl
  hM_pos := by simpa using div_pos hK hΔ

theorem h2_kant_vs_rs_thresholds {Δ K : ℝ} (hΔ : 0 < Δ) (hK : 0 < K) :
    let m := h2Majorant Δ K hΔ hK
    (m.phi m.rStar < 0 ↔ K < Δ) ∧
      ((∃ R > 0, m.β₀ < m.rsMargin R) ↔ K < Δ / Real.sqrt 2) := by
  let m := h2Majorant Δ K hΔ hK
  change (m.phi m.rStar < 0 ↔ _) ∧ ((∃ R > 0, m.β₀ < m.rsMargin R) ↔ _)
  have h₂ : 0 < m.M₂ := div_pos hK hΔ
  have hRS : (∃ R > 0, m.β₀ < m.rsMargin R) ↔ m.β₀ < 1 / (4 * m.M₂) :=
    ⟨fun ⟨R, _, h⟩ => h.trans_le (m.quadratic_rs_upper rfl rfl R),
     fun h => ⟨_, one_div_pos.mpr (mul_pos (by norm_num) h₂),
       (m.quadratic_rs_attained rfl rfl).symm ▸ h⟩⟩
  rw [m.subcritical_iff, m.quadratic_betaCritKant rfl rfl, hRS]
  change (K / (2 * Δ) < 1 / (2 * (K / Δ)) ↔ _) ∧
    (K / (2 * Δ) < 1 / (4 * (K / Δ)) ↔ _)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  constructor
  · field_simp
    constructor
    · intro h
      apply (sq_lt_sq₀ hK.le hΔ.le).1
      linarith
    · intro h
      linarith [(sq_lt_sq₀ hK.le hΔ.le).2 h]
  · rw [lt_div_iff₀ hs, ← sq_lt_sq₀ (mul_nonneg hK.le hs.le) hΔ.le, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
    constructor <;> intro h <;> linarith

/-! ## The symmetric two-pair model -/

structure TwoPairParams where
  Δ : ℝ
  c : ℝ
  v : ℝ
  u : ℝ

def f₁ (p : TwoPairParams) (x y : ℝ) : ℝ :=
  p.v + p.Δ * x + p.c * y + (p.u - p.v) * x * y - p.v * x ^ 2

def f₂ (p : TwoPairParams) (x y : ℝ) : ℝ :=
  p.v + p.c * x + p.Δ * y + (p.u - p.v) * x * y - p.v * y ^ 2

def f₁C (p : TwoPairParams) (x y : ℂ) : ℂ :=
  p.v + p.Δ * x + p.c * y + ((p.u : ℂ) - p.v) * x * y - p.v * x ^ 2

def f₂C (p : TwoPairParams) (x y : ℂ) : ℂ :=
  p.v + p.c * x + p.Δ * y + ((p.u : ℂ) - p.v) * x * y - p.v * y ^ 2

def discSym (p : TwoPairParams) : ℝ := (p.Δ + p.c) ^ 2 - 4 * p.v * (p.u - 2 * p.v)

def discAsym (p : TwoPairParams) : ℝ :=
  p.u * (p.u * (p.Δ - p.c) ^ 2 + 4 * p.v * p.c * (p.Δ - p.c) + 4 * p.v ^ 3)

private theorem diagonal_eq (p : TwoPairParams) (x : ℝ) :
    f₁ p x x = (p.u - 2 * p.v) * x ^ 2 + (p.Δ + p.c) * x + p.v ∧
    f₂ p x x = f₁ p x x := by constructor <;> simp only [f₁, f₂] <;> ring

theorem twoPair_branch_factorization (p : TwoPairParams) (x y : ℝ)
    (h : f₁ p x y = 0 ∧ f₂ p x y = 0) :
    (x = y ∧ (p.u - 2 * p.v) * x ^ 2 + (p.Δ + p.c) * x + p.v = 0) ∨
    p.v * (x + y) = p.Δ - p.c := by
  have he : (x - y) * ((p.Δ - p.c) - p.v * (x + y)) = f₁ p x y - f₂ p x y := by
    unfold f₁ f₂
    ring
  rw [h.1, h.2, sub_self, mul_eq_zero] at he
  rcases he with he | he
  · obtain rfl := sub_eq_zero.mp he
    exact Or.inl ⟨rfl, (diagonal_eq p x).1.symm.trans h.1⟩
  · exact Or.inr (sub_eq_zero.mp he).symm

/-- Eliminate the second amplitude on the exchange-asymmetric line. -/
theorem twoPair_asymmetric_discriminant (p : TwoPairParams) (x y : ℝ)
    (h : p.v * (x + y) = p.Δ - p.c) :
    p.v * f₁ p x y = (-p.u * p.v) * x ^ 2 + p.u * (p.Δ - p.c) * x +
      (p.v ^ 2 + p.c * (p.Δ - p.c)) ∧
    discrim (-p.u * p.v) (p.u * (p.Δ - p.c)) (p.v ^ 2 + p.c * (p.Δ - p.c)) =
      discAsym p := by
  constructor
  · unfold f₁
    linear_combination (p.c + (p.u - p.v) * x) * h
  · unfold discrim discAsym
    ring

theorem size_consistency_no_fold (p : TwoPairParams) (hu : p.u = p.v) (hv : p.v ≠ 0) :
    discSym p = (p.Δ + p.c) ^ 2 + 4 * p.v ^ 2 ∧ 0 < discSym p := by
  have he : discSym p = (p.Δ + p.c) ^ 2 + 4 * p.v ^ 2 := by rw [discSym, hu]; ring
  exact ⟨he, he ▸ by positivity⟩

def twoPairJacDet (p : TwoPairParams) (x y : ℝ) : ℝ :=
  (p.Δ + (p.u - p.v) * y - 2 * p.v * x) * (p.Δ + (p.u - p.v) * x - 2 * p.v * y) -
    (p.c + (p.u - p.v) * x) * (p.c + (p.u - p.v) * y)

theorem twoPairJacDet_eq_jacobian_det (p : TwoPairParams) (x y : ℝ) :
    twoPairJacDet p x y = (!![deriv (fun t => f₁ p t y) x, deriv (fun t => f₁ p x t) y;
      deriv (fun t => f₂ p t y) x, deriv (fun t => f₂ p x t) y] : Matrix (Fin 2) (Fin 2) ℝ).det := by
  simp (disch := fun_prop) [Matrix.det_fin_two, twoPairJacDet, f₁, f₂, deriv_fun_sub,
    deriv_fun_add, deriv_fun_mul]
  ring

theorem twoPair_fold_jacobian_singular (p : TwoPairParams) (hu : 2 * p.v < p.u)
    (hd : discSym p = 0) :
    let x := -(p.Δ + p.c) / (2 * (p.u - 2 * p.v))
    f₁ p x x = 0 ∧ f₂ p x x = 0 ∧ twoPairJacDet p x x = 0 := by
  dsimp only
  let a := p.u - 2 * p.v
  let b := p.Δ + p.c
  let x := -b / (2 * a)
  have ha : 0 < a := sub_pos.mpr hu
  have hd' : discrim a b p.v = 0 := by simpa [discrim, discSym, a, b, mul_comm, mul_left_comm] using hd
  have hroot := (quadratic_eq_zero_iff_of_discrim_eq_zero ha.ne' hd' x).2 rfl
  have hf : f₁ p x x = 0 := (diagonal_eq p x).1.trans (by simpa only [sq] using hroot)
  refine ⟨hf, (diagonal_eq p x).2.trans hf, ?_⟩
  have hlin : 2 * a * x + b = 0 := by dsimp [x]; field_simp; ring
  calc
    twoPairJacDet p x x = (2 * a * x + b) * (p.Δ - p.c - 2 * p.v * x) := by
      unfold twoPairJacDet a b
      ring
    _ = 0 := by rw [hlin, zero_mul]

def xPhys (p : TwoPairParams) : ℝ :=
  (-(p.Δ + p.c) + Real.sqrt (discSym p)) / (2 * (p.u - 2 * p.v))

def xSpur (p : TwoPairParams) : ℝ :=
  (-(p.Δ + p.c) - Real.sqrt (discSym p)) / (2 * (p.u - 2 * p.v))

private theorem diagonal_roots (p : TwoPairParams) (ha : p.u - 2 * p.v ≠ 0)
    (hd : 0 ≤ discSym p) (x : ℝ) :
    f₁ p x x = 0 ↔ x = xPhys p ∨ x = xSpur p := by
  rw [(diagonal_eq p x).1, sq]
  apply quadratic_eq_zero_iff ha
  rw [Real.mul_self_sqrt hd]
  unfold discSym discrim
  ring

theorem twoPair_subcritical_two_real_roots (p : TwoPairParams) (hu : 2 * p.v < p.u)
    (hv : 0 < p.v) (hb : 0 < p.Δ + p.c) (hd : 0 < discSym p) :
    xSpur p < xPhys p ∧ xPhys p < 0 ∧
    (f₁ p (xPhys p) (xPhys p) = 0 ∧ f₂ p (xPhys p) (xPhys p) = 0) ∧
    (f₁ p (xSpur p) (xSpur p) = 0 ∧ f₂ p (xSpur p) (xSpur p) = 0) := by
  have ha := sub_pos.mpr hu
  have hden : 0 < 2 * (p.u - 2 * p.v) := by positivity
  have hs := Real.sqrt_pos.2 hd
  have hlt : Real.sqrt (discSym p) < p.Δ + p.c := by
    rw [← sq_lt_sq₀ hs.le hb.le, Real.sq_sqrt hd.le]
    unfold discSym
    linarith [mul_pos hv ha]
  have h₁ := (diagonal_roots p ha.ne' hd.le (xPhys p)).2 (Or.inl rfl)
  have h₂ := (diagonal_roots p ha.ne' hd.le (xSpur p)).2 (Or.inr rfl)
  exact ⟨(div_lt_div_iff_of_pos_right hden).2 (by linarith),
    div_neg_of_neg_of_pos (by linarith) hden, ⟨h₁, (diagonal_eq p _).2.trans h₁⟩,
    ⟨h₂, (diagonal_eq p _).2.trans h₂⟩⟩


/-! ## Global real-algebraic certificates -/

/-- The eventual signs at the two ends of the real line are opposite in odd degree.
The polynomial sign lemmas use the intermediate value theorem. -/
theorem odd_degree_global_real_root (P : Polynomial ℝ) (h : Odd P.natDegree) :
    ∃ E : ℝ, P.eval E = 0 := by
  by_contra! hn
  have left (y : ℝ) (hy : P.IsRoot y) : y < 0 := False.elim (hn y hy)
  have right (y : ℝ) (hy : P.IsRoot y) : 0 < y := False.elim (hn y hy)
  have hsign : Int.negOnePow (P.natDegree : ℤ) = -1 := Int.negOnePow_odd _ ((Int.odd_natCast _).2 h)
  rcases le_total 0 P.leadingCoeff with hc | hc
  · have h₁ := Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg left hc
    have h₂ := Polynomial.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg right hc
    simp [hsign] at h₂
    linarith
  · have h₁ := Polynomial.eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos left hc
    have h₂ := Polynomial.negOnePow_mul_eval_lt_zero_of_lt_roots_of_leadingCoeff_nonpos right hc
    simp [hsign] at h₂
    linarith

open W4_CoupledCluster.CCResolventDegree in
/-- Odd degree guarantees a real energy zero of the single-exterior resolvent. -/
theorem single_extrap_odd_ccdeg_global_real_root {k m : ℕ} (s : CCData ℝ m)
    (Φ : MvPolynomial (Fin m) ℝ) (hdeg : (s.F_resolvent k Φ).natDegree = k * m + 1)
    (he : Even (k * m)) : ∃ E : ℝ, (s.F_resolvent k Φ).eval E = 0 := by
  apply odd_degree_global_real_root
  rw [hdeg]
  exact he.add_odd odd_one

open W4_CoupledCluster.CCResolventDegree in
/-- The leading exterior coupling certifies the exact degree without a degree hypothesis. -/
theorem single_extrap_real_root_of_nonzero_exterior {k m : ℕ} (s : CCData ℝ m)
    {Φ : MvPolynomial (Fin m) ℝ} (hk : 1 ≤ k) (hExt : s.hExt ≠ 0) (hΦ : Φ.totalDegree ≤ k)
    (he : Even (k * m)) : ∃ E : ℝ, (s.F_resolvent k Φ).eval E = 0 :=
  single_extrap_odd_ccdeg_global_real_root s Φ (resolvent_natDegree_eq s hk hExt hΦ) he

theorem sos_positivstellensatz_no_real_root {k : ℕ} (P : ℝ → ℝ) (g : Fin k → ℝ → ℝ)
    (ε : ℝ) (hε : 0 < ε) (h : ∀ x, P x = ε + ∑ i, (g i x) ^ 2) :
    ∀ x, P x ≠ 0 := by
  intro x
  rw [h]
  exact (add_pos_of_pos_of_nonneg hε (Finset.sum_nonneg fun i _ => sq_nonneg (g i x))).ne'

theorem quadratic_neg_disc_sos_cert (a b c : ℝ) (ha : 0 < a) (hd : b ^ 2 - 4 * a * c < 0) :
    0 < (4 * a * c - b ^ 2) / (4 * a) ∧
    ∀ x : ℝ, a * x ^ 2 + b * x + c =
      a * (x + b / (2 * a)) ^ 2 + (4 * a * c - b ^ 2) / (4 * a) ∧
      0 < a * x ^ 2 + b * x + c := by
  let ε := (4 * a * c - b ^ 2) / (4 * a)
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have he (x : ℝ) : a * x ^ 2 + b * x + c = a * (x + b / (2 * a)) ^ 2 + ε := by
    dsimp [ε]
    field_simp
    ring
  have hn := sos_positivstellensatz_no_real_root (fun x => a * x ^ 2 + b * x + c)
    (fun (_ : Fin 1) x => Real.sqrt a * (x + b / (2 * a))) ε hε (fun x => by
      rw [he]
      simp [mul_pow, Real.sq_sqrt ha.le, add_comm])
  refine ⟨hε, fun x => ⟨he x, lt_of_le_of_ne ?_ (Ne.symm (hn x))⟩⟩
  rw [he]
  exact add_nonneg (mul_nonneg ha.le (sq_nonneg _)) hε.le

theorem quartic_sos_no_real_root (c₀ c₁ c₂ c₃ c₄ p₂ p₁ p₀ q₁ q₀ ε : ℝ) (hε : 0 < ε)
    (h : ∀ x : ℝ, c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 =
      ε + (p₂ * x ^ 2 + p₁ * x + p₀) ^ 2 + (q₁ * x + q₀) ^ 2) :
    ∀ x : ℝ, c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 ≠ 0 := by
  apply sos_positivstellensatz_no_real_root _ (fun i x => ![p₂ * x ^ 2 + p₁ * x + p₀, q₁ * x + q₀] i) ε hε
  intro x
  simpa [Fin.sum_univ_two, add_assoc] using h x

theorem twoPair_supercritical_complex_conjugate_pair (p : TwoPairParams) (hu : 2 * p.v < p.u)
    (hd : discSym p < 0) :
    (∀ x : ℝ, f₁ p x x ≠ 0) ∧ ∃ z : ℂ, z.im ≠ 0 ∧ z ≠ starRingEnd ℂ z ∧
      f₁C p z z = 0 ∧ f₂C p z z = 0 ∧
      f₁C p (starRingEnd ℂ z) (starRingEnd ℂ z) = 0 ∧
      f₂C p (starRingEnd ℂ z) (starRingEnd ℂ z) = 0 := by
  let a := p.u - 2 * p.v
  let b := p.Δ + p.c
  have ha : 0 < a := sub_pos.mpr hu
  have hd' : b ^ 2 - 4 * a * p.v < 0 := by
    simpa [discSym, a, b, mul_comm, mul_left_comm] using hd
  constructor
  · intro x
    rw [(diagonal_eq p x).1]
    exact ((quadratic_neg_disc_sos_cert a b p.v ha hd').2 x).2.ne'
  let s := Real.sqrt (-(b ^ 2 - 4 * a * p.v))
  have hs : s ^ 2 = -(b ^ 2 - 4 * a * p.v) := Real.sq_sqrt (by linarith)
  have hspos : 0 < s := Real.sqrt_pos.2 (by linarith)
  let z : ℂ := ⟨-b / (2 * a), s / (2 * a)⟩
  have him : 0 < z.im := div_pos hspos (by positivity)
  have hpoly : (a : ℂ) * z ^ 2 + b * z + p.v = 0 := by
    apply Complex.ext <;>
      simp [z, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, pow_two] <;>
      field_simp <;> nlinarith only [hs]
  have diag (w : ℂ) (hw : (a : ℂ) * w ^ 2 + b * w + p.v = 0) :
      f₁C p w w = 0 ∧ f₂C p w w = 0 := by
    dsimp [a, b] at hw
    push_cast at hw
    constructor <;> simp only [f₁C, f₂C] <;> linear_combination hw
  have hconj := congrArg (starRingEnd ℂ) hpoly
  simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, map_zero] at hconj
  refine ⟨z, him.ne', ?_, (diag z hpoly).1, (diag z hpoly).2, diag _ hconj⟩
  intro he
  have hh := congrArg Complex.im he
  change z.im = -z.im at hh
  linarith

/-! ## Exact majorant radii on the symmetric branch -/

def symMajorant (p : TwoPairParams) (hu : 2 * p.v < p.u) (hv : 0 < p.v) (hb : 0 < p.Δ + p.c) :
    QuarticMajorant where
  β₀ := p.v / (p.Δ + p.c)
  M₂ := 2 * (p.u - 2 * p.v) / (p.Δ + p.c)
  M₃ := 0
  M₄ := 0
  hβ₀ := (div_pos hv hb).le
  hM₂ := (div_pos (mul_pos (by norm_num) (sub_pos.mpr hu)) hb).le
  hM₃ := le_rfl
  hM₄ := le_rfl
  hM_pos := by simpa using div_pos (mul_pos (by norm_num) (sub_pos.mpr hu)) hb

theorem zero_slack_fold_equivalence (p : TwoPairParams) (hu : 2 * p.v < p.u) (hv : 0 < p.v)
    (hb : 0 < p.Δ + p.c) :
    let m := symMajorant p hu hv hb
    (2 * m.M₂ * m.β₀ = 1 ↔ discSym p = 0) ∧
    (2 * m.M₂ * m.β₀ < 1 ↔ 0 < discSym p) := by
  dsimp [symMajorant, discSym]
  constructor <;> field_simp <;> constructor <;> intro h <;> linarith

theorem zero_slack_radii_exact (p : TwoPairParams) (hu : 2 * p.v < p.u) (hv : 0 < p.v)
    (hb : 0 < p.Δ + p.c) (hd : 0 < discSym p) :
    let m := symMajorant p hu hv hb
    m.AnnulusRoots |xPhys p| |xSpur p| ∧
    ∀ rMin rMax, m.AnnulusRoots rMin rMax → rMin = |xPhys p| ∧ rMax = |xSpur p| := by
  let m := symMajorant p hu hv hb
  have hc := (zero_slack_fold_equivalence p hu hv hb).2.2 hd
  have H := (m.quadratic_annulus_exact rfl rfl hc).1
  have ord := twoPair_subcritical_two_real_roots p hu hv hb hd
  have classify (r : ℝ) (hr : m.phi r = 0) : -r = xPhys p ∨ -r = xSpur p := by
    apply (diagonal_roots p (sub_pos.mpr hu).ne' hd.le _).1
    rw [(diagonal_eq p _).1]
    simp [m, QuarticMajorant.phi, QuarticMajorant.psi, symMajorant] at hr
    field_simp at hr
    linarith only [hr]
  have eqs {l r : ℝ} (hr : m.AnnulusRoots l r) : l = |xPhys p| ∧ r = |xSpur p| := by
    have hlt := hr.2.1.trans hr.2.2.1
    rw [abs_of_neg ord.2.1, abs_of_neg (ord.1.trans ord.2.1)]
    rcases classify l hr.2.2.2.1 with hl | hl <;>
      rcases classify r hr.2.2.2.2.1 with hr | hr <;> constructor <;> linarith [ord.1]
  obtain ⟨hl, hr⟩ := eqs H
  exact ⟨hl ▸ hr ▸ H, fun _ _ => eqs⟩


/-! ## Hermite matrix and continuous ordered root branches -/

def hermiteMat2 (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2, -b / a; -b / a, (b ^ 2 - 2 * a * c) / a ^ 2]

theorem hermiteMat2_det (a b c : ℝ) (ha : a ≠ 0) :
    (hermiteMat2 a b c).det = (b ^ 2 - 4 * a * c) / a ^ 2 := by
  simp [hermiteMat2, Matrix.det_fin_two]
  field_simp
  ring

private theorem real_quadratic_roots {a b c : ℝ} (ha : a ≠ 0)
    (hd : 0 ≤ b ^ 2 - 4 * a * c) (x : ℝ) :
    a * x ^ 2 + b * x + c = 0 ↔
    x = (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) ∨
    x = (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) := by
  rw [sq (a := x)]
  exact quadratic_eq_zero_iff ha (Real.mul_self_sqrt hd).symm x

theorem hermiteMat2_global_real_count (a b c : ℝ) (ha : a ≠ 0) :
    (0 < (hermiteMat2 a b c).det ↔ ∃ x₁ x₂ : ℝ, x₁ ≠ x₂ ∧
      a * x₁ ^ 2 + b * x₁ + c = 0 ∧ a * x₂ ^ 2 + b * x₂ + c = 0) ∧
    ((hermiteMat2 a b c).det < 0 ↔ ∀ x : ℝ, a * x ^ 2 + b * x + c ≠ 0) := by
  let D := b ^ 2 - 4 * a * c
  rw [hermiteMat2_det a b c ha, div_pos_iff_of_pos_right (sq_pos_of_ne_zero ha),
    div_lt_iff₀ (sq_pos_of_ne_zero ha), zero_mul]
  have square (x : ℝ) (hx : a * x ^ 2 + b * x + c = 0) : D = (2 * a * x + b) ^ 2 :=
    discrim_eq_sq_of_quadratic_eq_zero (by simpa only [sq] using hx)
  constructor
  · constructor
    · intro hd
      have hs := Real.sqrt_pos.2 hd
      refine ⟨_, _, ?_, (real_quadratic_roots ha hd.le _).2 (Or.inl rfl),
        (real_quadratic_roots ha hd.le _).2 (Or.inr rfl)⟩
      intro he
      have hh := (div_left_inj₀ (mul_ne_zero (by norm_num) ha)).1 he
      linarith
    · rintro ⟨x, y, hxy, hx, hy⟩
      have hD : 0 ≤ D := (square x hx) ▸ sq_nonneg _
      apply lt_of_le_of_ne hD
      intro hzero
      have eqroot := quadratic_eq_zero_iff_of_discrim_eq_zero (b := b) (c := c) ha hzero.symm
      exact hxy (((eqroot x).1 (by simpa only [sq] using hx)).trans
        ((eqroot y).1 (by simpa only [sq] using hy)).symm)
  · constructor
    · intro hd x hx
      exact (not_lt_of_ge (show 0 ≤ D from (square x hx) ▸ sq_nonneg _)) hd
    · intro hn
      by_contra! hD
      exact hn _ ((real_quadratic_roots ha hD _).2 (Or.inl rfl))

theorem discriminant_chamber_continuous_roots (a b c : ℝ → ℝ)
    (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1))
    (hc : ContinuousOn c (Icc 0 1))
    (h : ∀ s ∈ Icc 0 1, 0 < a s ∧ 0 < (b s) ^ 2 - 4 * a s * c s) :
    ∃ r₁ r₂ : ℝ → ℝ, ContinuousOn r₁ (Icc 0 1) ∧ ContinuousOn r₂ (Icc 0 1) ∧
      ∀ s ∈ Icc 0 1, r₁ s < r₂ s ∧
        a s * (r₁ s) ^ 2 + b s * r₁ s + c s = 0 ∧
        a s * (r₂ s) ^ 2 + b s * r₂ s + c s = 0 := by
  let d (s : ℝ) := Real.sqrt ((b s) ^ 2 - 4 * a s * c s)
  have hd : ContinuousOn d (Icc 0 1) :=
    ((hb.pow 2).sub ((continuousOn_const.mul ha).mul hc)).sqrt
  have hden (s : ℝ) (hs : s ∈ Icc 0 1) : 2 * a s ≠ 0 := mul_ne_zero (by norm_num) (h s hs).1.ne'
  refine ⟨fun s => (-b s - d s) / (2 * a s), fun s => (-b s + d s) / (2 * a s),
    (hb.neg.sub hd).div (continuousOn_const.mul ha) hden,
    (hb.neg.add hd).div (continuousOn_const.mul ha) hden, ?_⟩
  intro s hs
  obtain ⟨ha', hd'⟩ := h s hs
  have hh : 0 < d s := Real.sqrt_pos.2 hd'
  exact ⟨(div_lt_div_iff_of_pos_right (mul_pos (by norm_num) ha')).2 (by linarith),
    (real_quadratic_roots ha'.ne' hd'.le _).2 (Or.inr rfl),
    (real_quadratic_roots ha'.ne' hd'.le _).2 (Or.inl rfl)⟩

/-! ## Finite continuation with re-centered Banach-space certificates -/

section Continuation

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]

/-- A majorized decomposition of the original residual in coordinates centered at `t₀`. -/
structure RecenteredCCStep (𝕜 : Type*) {V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [CompleteSpace V] (f : V → V) (t₀ : V) where
  model : PreconditionedCCMap 𝕜 V
  shift : ∀ u, model.residual u = f (t₀ + u)

private theorem shifted_derivative {f : V → V} {t₀ : V} (S : RecenteredCCStep 𝕜 f t₀) (u : V) :
    HasFDerivAt f (S.model.A.toContinuousLinearMap + S.model.DQ u) (t₀ + u) := by
  apply (hasFDerivAt_comp_add_left t₀).1
  have he : (fun v => f (t₀ + v)) = S.model.residual := funext fun v => (S.shift v).symm
  rw [he]
  exact S.model.hasFDerivAt_residual u

/-- The residual and linear preconditioner in shifted coordinates are the actual
residual and Fréchet derivative at the chosen center. -/
theorem recentered_center_data {f : V → V} {t₀ : V} (S : RecenteredCCStep 𝕜 f t₀) :
    S.model.b = f t₀ ∧ fderiv 𝕜 f t₀ = S.model.A.toContinuousLinearMap := by
  have hcomp : S.model.A.symm.toContinuousLinearMap.comp (S.model.DQ 0) = 0 := by
    apply norm_le_zero_iff.mp
    simpa [QuarticMajorant.psiDeriv] using S.model.hBound 0
  have hDQ : S.model.DQ 0 = 0 := by
    ext v
    apply S.model.A.symm.injective
    simpa using congrArg (fun L : V →L[𝕜] V => L v) hcomp
  exact ⟨by simpa [PreconditionedCCMap.residual, S.model.hQ0] using S.shift 0,
    by simpa [hDQ] using (shifted_derivative S 0).fderiv⟩

/-- The annulus hypothesis already implies strict subcriticality by its interior sign. -/
theorem recentered_existence_uniqueness_and_annulus {f : V → V} {t₀ : V}
    (S : RecenteredCCStep 𝕜 f t₀) {rMin rMax : ℝ} (H : S.model.m.AnnulusRoots rMin rMax) :
    ∃ tStar ∈ closedBall t₀ rMin, f tStar = 0 ∧
      (∀ t ∈ closedBall t₀ rMin, f t = 0 → t = tStar) ∧
      (∀ t, f t = 0 → t ≠ tStar → rMax ≤ ‖t - t₀‖) ∧ (fderiv 𝕜 f tStar).IsInvertible := by
  obtain ⟨u, hu, hf, unique, _⟩ := S.model.existsUnique_solution_closedBall H
  obtain ⟨A, hA, _⟩ := S.model.jacobian_invertible_at_solution H hu
  have shiftBack (t : V) : t₀ + (t - t₀) = t := by abel
  have rootBack (t : V) (h : f t = 0) : S.model.residual (t - t₀) = 0 := by
    rwa [S.shift, shiftBack]
  have backEq (t : V) (he : t - t₀ = u) : t = t₀ + u := by rw [← he, shiftBack]
  refine ⟨t₀ + u, ?_, (S.shift u).symm.trans hf, ?_, ?_, ⟨A, hA.trans (shifted_derivative S u).fderiv.symm⟩⟩
  · simpa [mem_closedBall, dist_eq_norm] using hu
  · intro t ht hf'
    apply backEq t (unique _ ?_ (rootBack t hf'))
    simpa [mem_closedBall, dist_eq_norm] using ht
  · intro t ht hne
    exact S.model.spurious_free_annulus H hu hf (rootBack t ht) (fun he => hne (backEq t he))

/-- Possible centers reached from the initial point using zeros in the preceding
closed balls. This predicate quantifies the step hypothesis only along reachable prefixes. -/
def tubeCenters {N : ℕ} (f : Fin (N + 1) → V → V) (t₀ : V) (rMin : Fin N → ℝ) :
    Fin (N + 1) → Set V :=
  Fin.induction (motive := fun _ => Set V) {t₀} fun k centers =>
    {y | f k.succ y = 0 ∧ ∃ x ∈ centers, ‖y - x‖ ≤ rMin k}

/-- Every edge uses the previous certified zero as its center. Step zero also
allows a chain of length zero. -/
theorem nonsingular_tube_continuation_chain {N : ℕ} (f : Fin (N + 1) → V → V) (t₀ : V)
    (rMin rMax : Fin N → ℝ) (h₀ : f 0 t₀ = 0) (hD₀ : (fderiv 𝕜 (f 0) t₀).IsInvertible)
    (step : ∀ (k : Fin N) (x : V), x ∈ tubeCenters f t₀ rMin k.castSucc →
      ∃ S : RecenteredCCStep 𝕜 (f k.succ) x, S.model.m.AnnulusRoots (rMin k) (rMax k)) :
    ∃ t : Fin (N + 1) → V, t 0 = t₀ ∧
      (∀ k, f k (t k) = 0 ∧ (fderiv 𝕜 (f k) (t k)).IsInvertible) ∧
      ∀ k : Fin N, ‖t k.succ - t k.castSucc‖ ≤ rMin k ∧
        ∀ y, f k.succ y = 0 → y ≠ t k.succ → rMax k ≤ ‖y - t k.castSucc‖ := by
  let State (k : Fin (N + 1)) := {x : V // x ∈ tubeCenters f t₀ rMin k ∧ f k x = 0 ∧
    (fderiv 𝕜 (f k) x).IsInvertible}
  have advance (k : Fin N) (x : State k.castSucc) :
      ∃ y : State k.succ, ‖y.val - x.val‖ ≤ rMin k ∧
        ∀ z, f k.succ z = 0 → z ≠ y.val → rMax k ≤ ‖z - x.val‖ := by
    obtain ⟨S, H⟩ := step k x x.property.1
    obtain ⟨y, hy, hfy, _, hfar, hDy⟩ := recentered_existence_uniqueness_and_annulus S H
    have hbound : ‖y - x.val‖ ≤ rMin k := by simpa [mem_closedBall, dist_eq_norm] using hy
    exact ⟨⟨y, ⟨hfy, x.val, x.property.1, hbound⟩, hfy, hDy⟩, hbound, hfar⟩
  let seq : (k : Fin (N + 1)) → State k := Fin.induction (motive := State)
    ⟨t₀, rfl, h₀, hD₀⟩ (fun k x => (advance k x).choose)
  exact ⟨fun k => (seq k).val, rfl, fun k => (seq k).property.2,
    fun k => (advance k (seq k.castSucc)).choose_spec⟩

end Continuation

end W4_CoupledCluster.CCFoldBifurcation
