import BivariateExpPoly

namespace RefinedBMV.AllNCubic.Interior
open Set Finset
noncomputable section

/-- The common coordinates cancel in the gap. Only the extra anchor coordinates
need to be charged against the uniform epsilon endpoint. -/
def loss (H X U V E : ℝ) (extra : ℕ) := H-X + E*min 0 (V-U-extra)

def axisBound (K t d : ℕ) (ρ H lo : ℝ) :=
  ρ^(K-max t d) * (H^(d-t)/lo^(t-d)) *
    (if t ≤ d then ((K-t).descFactorial (d-t):ℝ)⁻¹ else ((K-d).descFactorial (t-d):ℝ))

def differenceBound (K t d : ℕ) (ρ H E : ℝ) :=
  (E + H / ((K-d+1:ℕ):ℝ))^(d-t) * ρ^(K-t)

private theorem gap_le {H X U V E e u v : ℝ} {extra : ℕ}
    (he : 0 ≤ e) (he' : e ≤ E) (hd : V-U-extra ≤ V+u-(U+v)) :
    loss H X U V E extra ≤ (H-e*(U+v))-(X-e*(V+u)) := by
  have hm : min 0 (V-U-extra) ≤ V+u-(U+v) := (min_le_right ..).trans hd
  unfold loss
  nlinarith [mul_le_mul_of_nonneg_left hm he,
    mul_le_mul_of_nonpos_right he' (min_le_left 0 (V-U-extra))]

private theorem ratio_le {H g x y : ℝ} (hH : 0 < H) (hg : 0 ≤ g)
    (hy : y ≤ H) (hxy : g ≤ y-x) : x ≤ (1-g/H)*y := by
  rw [sub_mul,one_mul,div_mul_eq_mul_div,le_sub_comm,div_le_iff₀ hH]
  nlinarith [mul_le_mul_of_nonneg_left hy hg,mul_le_mul_of_nonneg_right hxy hH.le]

private theorem translate_mean (d j : ℕ) (C e u : ℝ) :
    cubeMean d (fun s => (C-e*s)^j) u =
      cubeMean d (fun s => (C-e*(u+s))^j) 0 := by
  simpa only [zero_add,add_zero,add_comm] using cubeMean_shift d (fun s => (C-e*s)^j) 0 u

theorem axis_bound {K t d : ℕ} {H X U V E e : ℝ}
    (hK : max t d ≤ K) (he : 0 ≤ e) (he' : e ≤ E)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hlo : 0 < H-E*(U+d))
    (hx : 0 ≤ X-E*(V+t)) (hg : 0 ≤ loss H X U V E (d-t))
    (hr : 0 ≤ 1-loss H X U V E (d-t)/H) :
    gapMoment K t X e V ≤ axisBound K t d (1-loss H X U V E (d-t)/H) H (H-E*(U+d)) *
      gapMoment K d H e U := by
  let ρ := 1-loss H X U V E (d-t)/H
  let lo := H-E*(U+d)
  let R := ρ^(K-max t d) * (H^(d-t)/lo^(t-d))
  have hH : 0 < H := by linarith [mul_nonneg (he.trans he') (add_nonneg hU (Nat.cast_nonneg d))]
  have hm := coupled_cubeMean (min t d) (t-min t d) (d-min t d)
    (f := fun u => (X-e*(V+u))^(K-t)) (g := fun v => (H-e*(U+v))^(K-d))
    (by fun_prop) (by fun_prop) R 0
  simp only [Nat.add_sub_of_le (min_le_left t d),Nat.add_sub_of_le (min_le_right t d),zero_add] at hm
  have hmean := hm (by
    intro s hs u hu v hv
    have hut : u ≤ t := by
      have hh := hu.2; rw [Nat.cast_sub (min_le_left ..)] at hh; linarith [hs.2]
    have hvd : v ≤ d := by
      have hh := hv.2; rw [Nat.cast_sub (min_le_right ..)] at hh; linarith [hs.2]
    have hu₀ := hs.1.trans hu.1
    have hv₀ := hs.1.trans hv.1
    have hc := gap_le (H := H) (X := X) he he' (extra := d-t) (U := U) (V := V)
      (u := u) (v := v) (by
        have hh := hv.2; rw [show d-min t d = d-t by omega] at hh; linarith [hu.1])
    have hx₀ : 0 ≤ X-e*(V+u) := by
      linarith [mul_le_mul he' (add_le_add_right hut V) (add_nonneg hV hu₀) (he.trans he')]
    have hl : lo ≤ H-e*(U+v) := by
      dsimp [lo]; linarith [mul_le_mul he' (add_le_add_right hvd U) (add_nonneg hU hv₀) (he.trans he')]
    have hy : H-e*(U+v) ≤ H := by linarith [mul_nonneg he (add_nonneg hU hv₀)]
    have h := moment_power_ratio hK hx₀ (hlo.le.trans hl) hr (ratio_le hH hg hy hc)
      (show X-e*(V+u) ≤ H by linarith) hlo hl
    simpa [R,ρ,lo,div_eq_mul_inv,mul_assoc] using h)
  have hf : (K.descFactorial t:ℝ)*R = axisBound K t d ρ H lo * (K.descFactorial d:ℝ) := by
    unfold axisBound
    change _ = R*_ * _
    by_cases h : t ≤ d
    · simp only [h,ite_true]
      have hp : ((K-t).descFactorial (d-t):ℝ) ≠ 0 := by
        exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : d-t ≤ K-t)).ne'
      rw [← Nat.descFactorial_mul_descFactorial (n := K) h,Nat.cast_mul]
      field_simp
    · simp only [h,ite_false]
      rw [← Nat.descFactorial_mul_descFactorial (n := K) (by omega : d ≤ t),Nat.cast_mul]
      ring
  unfold gapMoment
  rw [translate_mean t,translate_mean d]
  simpa only [← mul_assoc,hf] using mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg (α := ℝ) (K.descFactorial t))

theorem axis_bound_antitone {k K t d : ℕ} {ρ H lo : ℝ} (hk : K ≤ k) (hd : max t d ≤ K)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hH : 0 ≤ H) (hl : 0 ≤ lo)
    (hstep : d < t → ρ*((K:ℝ)-d+1) ≤ (K:ℝ)-t+1) :
    axisBound k t d ρ H lo ≤ axisBound K t d ρ H lo := by
  let F := H^(d-t)/lo^(t-d)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  unfold axisBound
  by_cases h : t ≤ d
  · simp only [h,ite_true,max_eq_right h]
    have hpow : ρ^(k-d) ≤ ρ^(K-d) := pow_le_pow_of_le_one hr hr' (by omega)
    have hfall : ((K-t).descFactorial (d-t):ℝ) ≤ (k-t).descFactorial (d-t) := by
      exact_mod_cast Nat.descFactorial_le (d-t) (by omega : K-t ≤ k-t)
    have hp : (0:ℝ) < (K-t).descFactorial (d-t) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega : d-t ≤ K-t)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hpow hF) (inv_anti₀ hp hfall)
      (by positivity) (mul_nonneg (pow_nonneg hr _) hF)
  · have hh : d < t := by omega
    simp only [h,ite_false,max_eq_left hh.le]
    have hb := falling_ratio_antitone (d := t-d) (K := K-d) hr hr' (by omega)
      (by rw [Nat.cast_sub (by omega : d ≤ K),Nat.cast_sub hh.le]; linarith [hstep hh])
      (k-d) (by omega)
    rw [show k-d-(t-d) = k-t by omega,show K-d-(t-d) = K-t by omega] at hb
    calc
      _ = (((k-d).descFactorial (t-d):ℝ)*ρ^(k-t))*F := by ring
      _ ≤ (((K-d).descFactorial (t-d):ℝ)*ρ^(K-t))*F := mul_le_mul_of_nonneg_right hb hF
      _ = _ := by ring

theorem difference_bound {K t d : ℕ} {H X U V E e : ℝ} (ht : t ≤ d) (hd : d ≤ K)
    (he : 0 ≤ e) (he' : e ≤ E) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hlo : 0 < H-E*(U+d)) (hx : 0 ≤ X-E*(V+t)) (hg : 0 ≤ loss H X U V E 0)
    (hr : 0 ≤ 1-loss H X U V E 0/H) :
    gapMoment K t X e V ≤ differenceBound K t d (1-loss H X U V E 0/H) H E * gapMoment K d H e U := by
  let ρ := 1-loss H X U V E 0/H
  have hH : 0 < H := by linarith [mul_nonneg (he.trans he') (add_nonneg hU (Nat.cast_nonneg d))]
  have hl : 0 < H-e*(U+d) := by
    linarith [mul_le_mul_of_nonneg_right he' (add_nonneg hU (Nat.cast_nonneg d))]
  have hc := shift_gapMoment_le (k := K) (d := t) (A := X) (B := H) (v := V) (u := U) (ρ := ρ)
    (ε := e) (fun x hx' => by
      linarith [mul_le_mul he' (add_le_add le_rfl hx'.2) (add_nonneg hV hx'.1) (he.trans he')])
    (fun x hx' => ratio_le hH hg (by linarith [mul_nonneg he (add_nonneg hU hx'.1)])
      (gap_le he he' (extra := 0) (by simp)))
  have hm := gapMoment_raise_to (k := K) ht hd he hU hl
  have hm' := gapMoment_nonneg (k := K) he hl.le
  have hinc : e+H/((K-d+1:ℕ):ℝ) ≤ E+H/((K-d+1:ℕ):ℝ) := add_le_add he' le_rfl
  have hpow := pow_le_pow_left₀ (add_nonneg he (div_nonneg hH.le (by positivity))) hinc (d-t)
  apply hc.trans
  calc
    _ ≤ ρ^(K-t) * ((e+H/((K-d+1:ℕ):ℝ))^(d-t)*gapMoment K d H e U) :=
      mul_le_mul_of_nonneg_left hm (pow_nonneg hr _)
    _ ≤ ρ^(K-t) * ((E+H/((K-d+1:ℕ):ℝ))^(d-t)*gapMoment K d H e U) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hm') (pow_nonneg hr _)
    _ = _ := by unfold differenceBound; dsimp [ρ]; ring

theorem difference_bound_antitone {k K t d : ℕ} {ρ H E : ℝ} (hk : K ≤ k)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hH : 0 ≤ H) (hE : 0 ≤ E) :
    differenceBound k t d ρ H E ≤ differenceBound K t d ρ H E := by
  unfold differenceBound
  have hden : ((K-d+1:ℕ):ℝ) ≤ (k-d+1:ℕ) := by exact_mod_cast (by omega : K-d+1 ≤ k-d+1)
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (add_le_add_right (div_le_div_of_nonneg_left hH (by positivity) hden) E) _)
    (pow_le_pow_of_le_one hr hr' (by omega)) (pow_nonneg hr _) (by positivity)

/-- Evidence for an outward-rounded axis bound at the first order. All numerical
conditions are checked there and at the epsilon endpoint. -/
inductive AxisComparison (K : ℕ) (a p : Axis) (shift : ℕ) (E r : ℝ) : Prop
  | coupled
    (order : max a.degree p.degree ≤ K)
    (positive : 0 < p.base shift - E*(p.step+p.degree))
    (negative : 0 ≤ a.base shift - E*(a.step+a.degree))
    (gap : 0 ≤ loss (p.base shift) (a.base shift) p.step a.step E (p.degree-a.degree))
    (letR : ℝ)
    (ratio : letR = 1-loss (p.base shift) (a.base shift) p.step a.step E (p.degree-a.degree)/(p.base shift))
    (nonneg : 0 ≤ letR)
    (slope : p.degree < a.degree → letR*((K:ℝ)-p.degree+1) ≤ (K:ℝ)-a.degree+1)
    (rounding : axisBound K a.degree p.degree letR (p.base shift)
      (p.base shift-E*(p.step+p.degree)) ≤ r)
  | raised
    (order : p.degree ≤ K) (degree : a.degree ≤ p.degree)
    (positive : 0 < p.base shift - E*(p.step+p.degree))
    (negative : 0 ≤ a.base shift - E*(a.step+a.degree))
    (gap : 0 ≤ loss (p.base shift) (a.base shift) p.step a.step E 0)
    (letR : ℝ)
    (ratio : letR = 1-loss (p.base shift) (a.base shift) p.step a.step E 0/(p.base shift))
    (nonneg : 0 ≤ letR)
    (rounding : differenceBound K a.degree p.degree letR (p.base shift) E ≤ r)

theorem axis_comparison_tail {K k shift : ℕ} {a p : Axis} {E e r : ℝ}
    (c : AxisComparison K a p shift E r) (hk : K ≤ k) (he : 0 ≤ e) (he' : e ≤ E) :
    0 ≤ a.moment shift k e ∧ 0 ≤ p.moment shift k e ∧
    a.moment shift k e ≤ r*p.moment shift k e := by
  have low (b : Axis) : b.base shift-E*((b.step:ℝ)+b.degree) ≤
      b.base shift-e*((b.step:ℝ)+b.degree) := by
    linarith [mul_le_mul_of_nonneg_right he' (show 0 ≤ (b.step:ℝ)+b.degree by positivity)]
  have base (hp : 0 < p.base shift-E*((p.step:ℝ)+p.degree)) : 0 < p.base shift := by
    linarith [mul_nonneg (he.trans he') (show 0 ≤ (p.step:ℝ)+p.degree by positivity)]
  cases c with
  | coupled ord hp ha hg ρ hr hr₀ step round =>
    subst ρ
    have hn := gapMoment_nonneg (k := k) he (ha.trans (low a))
    have hpos := gapMoment_nonneg (k := k) he (hp.le.trans (low p))
    refine ⟨hn,hpos,?_⟩
    have h := axis_bound (ord.trans hk) he he' (Nat.cast_nonneg p.step) (Nat.cast_nonneg a.step) hp ha hg hr₀
    exact h.trans (mul_le_mul_of_nonneg_right ((axis_bound_antitone hk ord hr₀
      (by linarith [div_nonneg hg (base hp).le]) (base hp).le hp.le step).trans round) hpos)
  | raised ord deg hp ha hg ρ hr hr₀ round =>
    subst ρ
    have hn := gapMoment_nonneg (k := k) he (ha.trans (low a))
    have hpos := gapMoment_nonneg (k := k) he (hp.le.trans (low p))
    refine ⟨hn,hpos,?_⟩
    have h := difference_bound deg (ord.trans hk) he he' (Nat.cast_nonneg p.step) (Nat.cast_nonneg a.step)
      hp ha hg hr₀
    exact h.trans (mul_le_mul_of_nonneg_right ((difference_bound_antitone hk hr₀
      (by linarith [div_nonneg hg (base hp).le]) (base hp).le (he.trans he')).trans round) hpos)

theorem axis_moment_nonneg (p : Axis) (shift k : ℕ) {E e : ℝ} (he : 0 ≤ e) (hE : e ≤ E)
    (hbase : 0 ≤ p.base shift-E*((p.step:ℝ)+p.degree)) : 0 ≤ p.moment shift k e := by
  apply gapMoment_nonneg he
  linarith [mul_le_mul_of_nonneg_right hE (show 0 ≤ (p.step:ℝ)+p.degree by positivity)]

private theorem charge_account {α γ : Type*} (s : Finset α) (ns : α → Finset γ)
    (p : α → ℝ) (debit charge : α → γ → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (cost : ∀ i ∈ s, ∀ j ∈ ns i, debit i j ≤ charge i j*p i)
    (budget : ∀ i ∈ s, (∑ j ∈ ns i, charge i j) < 1) :
    0 ≤ ∑ i ∈ s, (p i - ∑ j ∈ ns i, debit i j) := by
  apply sum_nonneg
  intro i hi
  apply sub_nonneg.mpr
  calc
    _ ≤ ∑ j ∈ ns i, charge i j*p i := sum_le_sum (cost i hi)
    _ = _ := (sum_mul ..).symm
    _ ≤ p i := by simpa using mul_le_mul_of_nonneg_right (budget i hi).le (hp i hi)

/-- The negative terms are grouped under their assigned anchors. A lower
decomposition also permits uncharged positive terms and common positive scalings. -/
theorem rectangle_tail {α γ : Type*} (s : Finset α) (ns : α → Finset γ)
    (p : α → Term) (neg : α → γ → Term) (rb rq charge : α → γ → ℝ)
    (N A B K₀ L₀ : ℕ) (c : ℕ → ℕ → ℝ → ℝ)
    (beta : ∀ i ∈ s, ∀ j ∈ ns i, AxisComparison K₀ (neg i j).beta (p i).beta A (1/N) (rb i j))
    (gap : ∀ i ∈ s, ∀ j ∈ ns i, AxisComparison L₀ (neg i j).gap (p i).gap B (1/N) (rq i j))
    (rounded : ∀ i ∈ s, ∀ j ∈ ns i, 0 ≤ rb i j ∧ 0 ≤ rq i j)
    (budget : ∀ i ∈ s, (∑ j ∈ ns i, charge i j) < 1)
    (weights : ∀ e, 0 < e → e ≤ 1/(N:ℝ) → ∀ i ∈ s, ∀ j ∈ ns i,
      0 ≤ (neg i j).weight e ∧ (neg i j).weight e*rb i j*rq i j ≤ charge i j*(p i).weight e)
    (positive : ∀ i ∈ s, 0 ≤ (p i).beta.base A-(1/(N:ℝ))*(((p i).beta.step:ℝ)+(p i).beta.degree) ∧
      0 ≤ (p i).gap.base B-(1/(N:ℝ))*(((p i).gap.step:ℝ)+(p i).gap.degree) ∧
      ∀ e, 0 < e → e ≤ 1/(N:ℝ) → 0 ≤ (p i).weight e)
    (decomp : ∀ K ≥ K₀, ∀ L ≥ L₀, ∀ e, 0 < e → e ≤ 1/(N:ℝ) →
      (∑ i ∈ s, ((p i).moment A B K L e - ∑ j ∈ ns i, (neg i j).moment A B K L e)) ≤ c K L e) :
    ∀ K ≥ K₀, ∀ L ≥ L₀, ∀ e, 0 < e → e ≤ 1/(N:ℝ) → 0 ≤ c K L e := by
  intro K hK L hL e he hN
  apply le_trans _ (decomp K hK L hL e he hN)
  apply charge_account s ns _ _ charge (fun i hi =>
    mul_nonneg (mul_nonneg ((positive i hi).2.2 e he hN)
      (axis_moment_nonneg _ _ _ he.le hN (positive i hi).1))
      (axis_moment_nonneg _ _ _ he.le hN (positive i hi).2.1)) _ budget
  intro i hi j hj
  obtain ⟨nb,pb,hb⟩ := axis_comparison_tail (beta i hi j hj) hK he.le hN
  obtain ⟨nq,pq,hq⟩ := axis_comparison_tail (gap i hi j hj) hL he.le hN
  obtain ⟨hw,hc⟩ := weights e he hN i hi j hj
  obtain ⟨hr,_⟩ := rounded i hi j hj
  have h := mul_le_mul_of_nonneg_left (mul_le_mul hb hq nq (mul_nonneg hr pb)) hw
  have h' := mul_le_mul_of_nonneg_right hc (mul_nonneg pb pq)
  unfold Term.moment
  calc
    _ = (neg i j).weight e * ((neg i j).beta.moment A K e * (neg i j).gap.moment B L e) := by ring
    _ ≤ _ := h
    _ = ((neg i j).weight e*rb i j*rq i j)*((p i).beta.moment A K e*(p i).gap.moment B L e) := by ring
    _ ≤ _ := h'
    _ = _ := by ring

/-- A fixed-order strip can group all coefficients with the same remaining
axis before allocating charges. The weights may depend on the fixed order and ε. -/
theorem strip_tail {α γ : Type*} (s : Finset α) (ns : α → Finset γ)
    (p : α → Axis) (neg : α → γ → Axis) (wp : α → ℝ → ℝ) (wn : α → γ → ℝ → ℝ)
    (bound charge : α → γ → ℝ) (N shift cut : ℕ) (c : ℕ → ℝ → ℝ)
    (axis : ∀ i ∈ s, ∀ j ∈ ns i, AxisComparison cut (neg i j) (p i) shift (1/N) (bound i j))
    (budget : ∀ i ∈ s, (∑ j ∈ ns i, charge i j) < 1)
    (weights : ∀ e, 0 < e → e ≤ 1/(N:ℝ) → ∀ i ∈ s, ∀ j ∈ ns i,
      0 ≤ wn i j e ∧ wn i j e*bound i j ≤ charge i j*wp i e)
    (positive : ∀ i ∈ s, 0 ≤ (p i).base shift-(1/(N:ℝ))*(((p i).step:ℝ)+(p i).degree) ∧
      ∀ e, 0 < e → e ≤ 1/(N:ℝ) → 0 ≤ wp i e)
    (decomp : ∀ k ≥ cut, ∀ e, 0 < e → e ≤ 1/(N:ℝ) →
      (∑ i ∈ s, (wp i e*(p i).moment shift k e -
        ∑ j ∈ ns i, wn i j e*(neg i j).moment shift k e)) ≤ c k e) :
    ∀ k ≥ cut, ∀ e, 0 < e → e ≤ 1/(N:ℝ) → 0 ≤ c k e := by
  intro k hk e he hN
  apply le_trans _ (decomp k hk e he hN)
  apply charge_account s ns _ _ charge (fun i hi =>
    mul_nonneg ((positive i hi).2 e he hN) (axis_moment_nonneg _ _ _ he.le hN (positive i hi).1)) _ budget
  intro i hi j hj
  obtain ⟨_,hp,h⟩ := axis_comparison_tail (axis i hi j hj) hk he.le hN
  obtain ⟨hw,hc⟩ := weights e he hN i hi j hj
  calc
    _ ≤ wn i j e*(bound i j*(p i).moment shift k e) := mul_le_mul_of_nonneg_left h hw
    _ = (wn i j e*bound i j)*(p i).moment shift k e := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc hp).trans_eq (by ring)

structure StripData (α γ : Type*) where
  anchors : Finset α
  assigned : α → Finset γ
  anchor : α → Axis
  negative : α → γ → Axis
  anchorWeight : α → ℝ → ℝ
  magnitude : α → γ → ℝ → ℝ
  ratio : α → γ → ℝ
  charge : α → γ → ℝ

def StripData.lower {α γ : Type*} (s : StripData α γ) (shift k : ℕ) (e : ℝ) :=
  ∑ i ∈ s.anchors, (s.anchorWeight i e*(s.anchor i).moment shift k e -
    ∑ j ∈ s.assigned i, s.magnitude i j e*(s.negative i j).moment shift k e)

structure StripChecks {α γ : Type*} (s : StripData α γ) (N shift cut : ℕ) : Prop where
  axis : ∀ i ∈ s.anchors, ∀ j ∈ s.assigned i,
    AxisComparison cut (s.negative i j) (s.anchor i) shift (1/N) (s.ratio i j)
  budget : ∀ i ∈ s.anchors, (∑ j ∈ s.assigned i, s.charge i j) < 1
  weights : ∀ e, 0 < e → e ≤ 1/(N:ℝ) → ∀ i ∈ s.anchors, ∀ j ∈ s.assigned i,
    0 ≤ s.magnitude i j e ∧ s.magnitude i j e*s.ratio i j ≤ s.charge i j*s.anchorWeight i e
  positive : ∀ i ∈ s.anchors,
    0 ≤ (s.anchor i).base shift-(1/(N:ℝ))*(((s.anchor i).step:ℝ)+(s.anchor i).degree) ∧
    ∀ e, 0 < e → e ≤ 1/(N:ℝ) → 0 ≤ s.anchorWeight i e

theorem beta_strip_tail {α γ : Type*} (s : StripData α γ) (N B K : ℕ) (lcut : ℕ → ℕ)
    (c : ℕ → ℕ → ℝ → ℝ) (h : StripChecks s N B (lcut K))
    (identity : ∀ L ≥ lcut K, ∀ e, 0 < e → e ≤ 1/(N:ℝ) → s.lower B L e ≤ c K L e) :
    ∀ L ≥ lcut K, ∀ e, 0 < e → e ≤ 1/(N:ℝ) → 0 ≤ c K L e :=
  strip_tail _ _ _ _ _ _ _ _ _ _ _ _ h.axis h.budget h.weights h.positive identity

theorem q_strip_tail {α γ : Type*} (s : StripData α γ) (N A L : ℕ) (kcut : ℕ → ℕ)
    (c : ℕ → ℕ → ℝ → ℝ) (h : StripChecks s N A (kcut L))
    (identity : ∀ K ≥ kcut L, ∀ e, 0 < e → e ≤ 1/(N:ℝ) → s.lower A K e ≤ c K L e) :
    ∀ K ≥ kcut L, ∀ e, 0 < e → e ≤ 1/(N:ℝ) → 0 ≤ c K L e :=
  strip_tail _ _ _ _ _ _ _ _ _ _ _ (fun K e => c K L e) h.axis h.budget h.weights h.positive identity

end
end RefinedBMV.AllNCubic.Interior
