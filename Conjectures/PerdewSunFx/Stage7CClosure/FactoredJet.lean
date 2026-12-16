import Stage7CClosure.FactoredKernel
import Stage7CClosure.SignedRect

noncomputable section
namespace Stage7C.Factored
open Signed
set_option maxHeartbeats 650000

theorem lower60 {x : ℝ} {b : ℕ} (h : x ≤ number b) :
    number (unit - (b/2^60 + 1)) ≤ Real.exp (-(x/2^60)) := by
  rcases le_or_gt (b/2^60+1) unit with hb | hb
  · apply le_trans _ (Real.add_one_le_exp _)
    have hu := Dyad.up_spec b (2^60) (by positivity)
    unfold Dyad.up at hu
    have hd := upos
    unfold number at *
    rw [Nat.cast_sub hb]
    norm_num at hu ⊢
    field_simp at h ⊢
    linarith only [hu,h]
  · rw [Nat.sub_eq_zero_of_le hb.le,number,Nat.cast_zero,zero_div]
    exact (Real.exp_pos _).le

theorem upper60 {x : ℝ} {a : ℕ} (h : number a ≤ x) :
    Real.exp (-(x/2^60)) ≤ number (unit*unit*2^60/(unit*2^60+a)+1) := by
  have hn := (number_nn _).trans h
  rw [Real.exp_neg]
  refine (inv_anti₀ (by positivity : 0 < x/2^60 + 1) (Real.add_one_le_exp _)).trans ?_
  have hd := upos
  have ht := Dyad.up_spec (unit*unit*2^60) (unit*2^60+a) (by push_cast; positivity)
  unfold Dyad.up at ht
  generalize unit*unit*2^60 / (unit*2^60+a) + 1 = w at ht ⊢
  push_cast at ht
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^60)) le_rfl)
    (number_nn w))
  unfold number
  field_simp
  linarith only [ht]

theorem decay60_has {a : Range} {x : ℝ} (h : Has a x) (hx : 0 ≤ x) :
    Has (decay60 a) (Real.exp (-x)) := by
  have l : number a.lo.toNat ≤ x := by
    rcases le_total 0 a.lo with hs | hs
    · rw [number_eq,Int.toNat_of_nonneg hs]; exact h.1
    · rw [Int.toNat_of_nonpos hs,number,Nat.cast_zero,zero_div]; exact hx
  have u : x ≤ number a.hi.toNat := h.2.trans
    (div_le_div_of_nonneg_right (by exact_mod_cast Int.self_le_toNat a.hi) upos.le)
  have ht := repeated (lower60 u) (upper60 l) 60
  rw [← Real.exp_nat_mul] at ht
  push_cast at ht
  rw [show (1152921504606846976:ℝ) * -(x/2^60) = -x by ring] at ht
  simpa only [Has,decay60,← number_eq,show (2:ℕ)^60=1152921504606846976 by decide +kernel] using ht

theorem exp_secant {x y : ℝ} {e : Range} (hx : Has e (Real.exp x)) (hy : Has e (Real.exp y)) :
    ∃ v, Has e v ∧ Real.exp y = Real.exp x + (y-x)*v := by
  have h (a b : ℝ) : (b-a)*Real.exp a ≤ Real.exp b - Real.exp a := by
    have p := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
    rw [← Real.exp_add,sub_add_cancel] at p
    linarith
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · have hp := sub_pos.mpr hxy
    refine ⟨(Real.exp y - Real.exp x)/(y-x),⟨hx.1.trans ((le_div_iff₀ hp).mpr (by rw [mul_comm]; exact h x y)),
      ((div_le_iff₀ hp).mpr (by linarith only [h y x])).trans hy.2⟩,?_⟩
    rw [mul_div_cancel₀ _ hp.ne',add_sub_cancel]
  · exact ⟨_,hx,by ring⟩
  · have hp := sub_neg.mpr hxy
    refine ⟨(Real.exp y - Real.exp x)/(y-x),⟨hy.1.trans ((le_div_iff_of_neg hp).mpr (by linarith only [h y x])),
      ((div_le_iff_of_neg hp).mpr (by rw [mul_comm]; exact h x y)).trans hx.2⟩,?_⟩
    rw [mul_div_cancel₀ _ hp.ne,add_sub_cancel]

structure Models (δ : ℝ) (p : Jet) (x y : ℝ) : Prop where
  base : Has p.base x
  left : Has p.full x
  full : Has p.full y
  slope : ∃ d, Has p.slope d ∧ y = x + δ*d

variable {δ x y z r : ℝ} {p q : Jet} {a : Range}

theorem constant (h : Has a x) : Models δ (constJ a) x x :=
  ⟨h,h,h,0,zero_has,by ring⟩

theorem variable_has {b : Range} (h : Has a x) (hl : Has b x) (hr : Has b y) :
    Models (y-x) (variableJ a b) x y := ⟨h,hl,hr,1,unit_has,by ring⟩

theorem Models.add (h : Models δ p x y) (g : Models δ q z r) :
    Models δ (p.add q) (x+z) (y+r) := by
  obtain ⟨u,hu,e⟩ := h.slope
  obtain ⟨v,hv,f⟩ := g.slope
  exact ⟨h.base.add g.base,h.left.add g.left,h.full.add g.full,_,hu.add hv,by rw [e,f]; ring⟩

theorem Models.mul (h : Models δ p x y) (g : Models δ q z r) :
    Models δ (p.mul q) (x*z) (y*r) := by
  obtain ⟨u,hu,e⟩ := h.slope
  obtain ⟨v,hv,f⟩ := g.slope
  exact ⟨h.base.mul g.base,h.left.mul g.left,h.full.mul g.full,_,
    (h.full.mul hv).add (hu.mul g.base),by rw [e,f]; ring⟩

theorem Models.times (h : Models δ p x y) (g : Has a z) :
    Models δ (p.times a) (x*z) (y*z) := by
  obtain ⟨u,hu,e⟩ := h.slope
  exact ⟨h.base.mul g,h.left.mul g,h.full.mul g,_,hu.mul g,by rw [e]; ring⟩

theorem Models.pow (h : Models δ p x y) (n : ℕ) :
    Models δ (p.pow n) (x^n) (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact constant unit_has
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem Models.decay (h : Models δ p x y) (hl : 0 ≤ x) (hr : 0 ≤ y) :
    Models δ p.decay (Real.exp (-x)) (Real.exp (-y)) := by
  obtain ⟨u,hu,e⟩ := h.slope
  have l := decay60_has h.left hl
  have r := decay60_has h.full hr
  obtain ⟨v,hv,f⟩ := exp_secant l r
  refine ⟨decay60_has h.base hl,l,r,_,hu.mul hv.neg,?_⟩
  rw [f,e]; ring

theorem Models.value {d : Range} (h : Models δ p x y) (hd : Has d δ) :
    Has (p.base.add (d.mul p.slope)) y := by
  obtain ⟨u,hu,e⟩ := h.slope
  rw [e]; exact h.base.add (hd.mul hu)

theorem sum_models {n : ℕ} {F : ℕ → Jet} {f g : Fin n → ℝ}
    (h : ∀ i, Models δ (F i.val) (f i) (g i)) :
    Models δ (sumJ F n) (∑ i, f i) (∑ i, g i) := by
  induction n with
  | zero => simpa [sumJ] using constant (δ := δ) zero_has
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
    exact (ih (f := fun i => f i.castSucc) (g := fun i => g i.castSucc)
      (fun i => h i.castSucc)).add (h (Fin.last n))

end Stage7C.Factored
