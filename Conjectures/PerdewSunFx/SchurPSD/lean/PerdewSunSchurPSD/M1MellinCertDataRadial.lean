import PerdewSunSchurPSD.M1MellinCertDataTrig

set_option autoImplicit false
namespace PerdewSunSchurPSD.MellinInterval
open Finset

variable {a b : NBox} {x y : ℝ}

noncomputable def phi (x : ℝ) : ℝ := if x = 0 then 1 else (1 - Real.exp (-x))/x

theorem phi_nonneg (h : 0 ≤ x) : 0 ≤ phi x := by
  unfold phi
  split
  · norm_num
  · exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) h

theorem phi_le_one (h : 0 ≤ x) : phi x ≤ 1 := by
  by_cases hx : x = 0
  · simp [phi,hx]
  rw [phi,ite_eq_right hx,div_le_iff₀ (h.lt_of_ne (Ne.symm hx))]
  linarith [Real.add_one_le_exp (-x)]

theorem phi_error (hx : 0 ≤ x) (hu : x ≤ 1) {n : ℕ} (hn : 0 < n) :
    |phi x - ∑ i ∈ range n, (-x)^i / ((i+1).factorial : ℝ)| ≤
      x^n * ((↑(n+1).succ : ℝ) / (↑(n+1).factorial * ↑(n+1))) := by
  by_cases h : x = 0
  · subst x
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [sum_range_succ']
    simp [phi]
  have hx' := hx.lt_of_ne (Ne.symm h)
  have hb := Real.exp_bound (x := -x) (by rwa [abs_neg, abs_of_nonneg hx]) (Nat.succ_pos n)
  rw [abs_neg, abs_of_nonneg hx, sum_range_succ'] at hb
  apply le_of_mul_le_mul_left _ hx'
  rw [← abs_of_pos hx', ← abs_mul]
  rw [abs_of_pos hx']
  have e : x * (phi x - ∑ i ∈ range n, (-x)^i / ((i+1).factorial : ℝ)) =
      -(Real.exp (-x) - ((∑ i ∈ range n, (-x)^(i+1) / ((i+1).factorial : ℝ)) +
        (-x)^0 / (Nat.factorial 0 : ℝ))) := by
    rw [phi,ite_eq_right h,mul_sub,mul_div_cancel₀ _ h,Finset.mul_sum]
    simp only [← mul_div_assoc, pow_succ', neg_mul, neg_div, sum_neg_distrib,
      pow_zero,Nat.factorial_zero,Nat.cast_one]
    ring
  rw [e,abs_neg, ← mul_assoc, ← pow_succ']
  exact hb

def NBox.phi (a : NBox) : NBox :=
  if 32*a.hi ≤ Q then taylor a 1 16 else
    if 0 < a.lo then ((whole 1).sub a.expNeg).div a else ⟨0,Q⟩

theorem NHas.phi (h : NHas a x) : NHas a.phi (phi x) := by
  unfold NBox.phi
  split
  · rename_i hh
    have hx : x ≤ 1 := h.2.trans (by
      have hq : a.hi ≤ Q := by omega
      simpa [R,QRpos.ne'] using R_le hq)
    have he := h.expError 1 16 (by decide)
    have hv := ((h.series 1 16).inflate he (phi_error h.nonneg hx (by decide : 0 < 16))).posPart
    rw [max_eq_left (phi_nonneg h.nonneg)] at hv
    exact hv
  · split
    · rename_i hp
      rw [MellinInterval.phi,ite_eq_right (h.pos hp).ne']
      exact (one_has.sub_of_le h.expNeg (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.nonneg))).div h hp
    · exact ⟨by simpa using phi_nonneg h.nonneg,by simpa [R,QRpos.ne'] using phi_le_one h.nonneg⟩

def piBox : NBox :=
  ⟨(rat 314159265358979323846 100000000000000000000).lo,
   (rat 314159265358979323847 100000000000000000000).hi⟩

theorem piBox_has : NHas piBox Real.pi := by
  constructor
  · apply le_trans _ Real.pi_gt_d20.le
    norm_num [piBox,rat,R,Q]
  · apply le_trans Real.pi_lt_d20.le
    norm_num [piBox,rat,R,Q,ceilDiv]

def NBox.pref (a : NBox) : NBox :=
  let v := a.div piBox
  v.mul v.sqrt

theorem NHas.pref (h : NHas a x) : NHas a.pref ((x/Real.pi)*Real.sqrt (x/Real.pi)) := by
  have hv := h.div piBox_has (by decide)
  exact hv.mul hv.sqrt

def NBox.minimum (a b : NBox) : NBox := ⟨min a.lo b.lo,min a.hi b.hi⟩

theorem NHas.minimum (h : NHas a x) (g : NHas b y) : NHas (a.minimum b) (min x y) := by
  have he (m n : ℕ) : R (min m n) = min (R m) (R n) := by
    rcases le_total m n with ha|ha
    · rw [min_eq_left ha,min_eq_left (R_le ha)]
    · rw [min_eq_right ha,min_eq_right (R_le ha)]
  simp only [NHas,NBox.minimum,he]
  exact ⟨min_le_min h.1 g.1,min_le_min h.2 g.2⟩

def NBox.gap (a b : NBox) : NBox := (a.sub b).add (b.sub a)

theorem NHas.gap (h : NHas a x) (g : NHas b y) : NHas (a.gap b) |x-y| := by
  rw [show |x-y| = max (x-y) 0 + max (y-x) 0 by rw [abs_eq_max_neg]; grind]
  exact (h.sub g).add (g.sub h)

def NBox.yuk (a b r : NBox) : NBox :=
  ((((a.pow 2).mul (b.pow 2)).div ((piBox.scale 4).mul (a.add b))).mul
    ((a.minimum b).mul r).expNeg).mul (((b.gap a).mul r).phi)

theorem NHas.yuk {r : NBox} {u : ℝ} (h : NHas a x) (g : NHas b y) (hr : NHas r u)
    (hd : 0 < ((piBox.scale 4).mul (a.add b)).lo) :
    NHas (a.yuk b r)
      (x^2*y^2/(4*Real.pi*(x+y)) * Real.exp (-min x y*u) * MellinInterval.phi (|y-x| * u)) := by
  have hp : NHas (piBox.scale 4) (4 * Real.pi) := by simpa using piBox_has.scale 4
  rw [neg_mul]
  exact (((((h.pow 2).mul (g.pow 2)).div (hp.mul (h.add g)) hd).mul
    ((h.minimum g).mul hr).expNeg).mul ((g.gap h).mul hr).phi)

end PerdewSunSchurPSD.MellinInterval
