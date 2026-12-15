import PerdewSunSchurPSD.M1MellinCertDataCore
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

namespace PerdewSunSchurPSD.MellinInterval

open Finset

variable {a b : NBox} {s : SBox} {x y : ℝ}

def SBox.inflate (v : SBox) (e : NBox) : SBox :=
  ⟨⟨v.p.lo, v.p.hi + e.hi⟩, ⟨v.n.lo, v.n.hi + e.hi⟩⟩

theorem SHas.inflate {d : ℝ} (hs : SHas s x) (hb : NHas b d) (h : |y-x| ≤ d) :
    SHas (s.inflate b) y := by
  simp only [SHas, SBox.inflate, R_add]
  rcases abs_le.mp h with ⟨h₁,h₂⟩
  constructor <;> linarith [hs.1,hs.2,hb.2]

def altTerm (v : NBox) (shift i : ℕ) : SBox :=
  let t := ((v.pow i).divNat (i+shift).factorial).signed
  if i % 2 = 0 then t else t.neg

def series (v : NBox) (shift : ℕ) : ℕ → SBox
  | 0 => (point 0).signed
  | n+1 => (series v shift n).add (altTerm v shift n)

theorem NHas.series (ha : NHas a x) (shift n : ℕ) :
    SHas (series a shift n) (∑ i ∈ range n, (-x)^i / ((i+shift).factorial : ℝ)) := by
  induction n with
  | zero => rw [sum_range_zero]; exact zero_has.signed
  | succ n ih =>
    rw [sum_range_succ, MellinInterval.series]
    apply ih.add
    have ht := ((ha.pow n).divNat (Nat.factorial_pos (n+shift))).signed
    unfold altTerm
    dsimp only
    split
    · rename_i he
      rw [(Nat.even_iff.mpr he).neg_pow]; exact ht
    · rename_i he
      rw [(Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp he)).neg_pow, neg_div]; exact ht.neg

def expError (a : NBox) (shift n : ℕ) :=
  (a.pow n).mul (rat ((n+shift)+1) ((n+shift).factorial * (n+shift)))

def taylor (a : NBox) (shift n : ℕ) :=
  ((series a shift n).inflate (expError a shift n)).norm.p

theorem NHas.expError (h : NHas a x) (shift n : ℕ) (hn : 0 < n+shift) :
    NHas (expError a shift n)
      (x^n * ((↑(n+shift).succ : ℝ) / (↑(n+shift).factorial * ↑(n+shift)))) := by
  simpa only [MellinInterval.expError,Nat.cast_mul,Nat.succ_eq_add_one] using (h.pow n).mul
    (rat_has (n+shift+1) (Nat.mul_pos (Nat.factorial_pos (n+shift)) hn))

theorem NHas.expSmall (h : NHas a x) (hx : x ≤ 1) (n : ℕ) (hn : 0 < n) :
    NHas (taylor a 0 n) (Real.exp (-x)) := by
  have hb := Real.exp_bound (x := -x) (by rwa [abs_neg,abs_of_nonneg h.nonneg]) hn
  rw [abs_neg,abs_of_nonneg h.nonneg] at hb
  have he := h.expError 0 n hn
  simpa only [taylor,max_eq_left (Real.exp_pos (-x)).le] using
    ((h.series 0 n).inflate he hb).posPart

def squares (a : NBox) : ℕ → NBox
  | 0 => a
  | n+1 => let r := squares a n; r.mul r

theorem NHas.squares (h : NHas a x) (n : ℕ) :
    NHas (squares a n) (x^(2^n)) := by
  induction n with
  | zero => rw [pow_zero,pow_one]; exact h
  | succ n ih => rw [pow_succ 2, pow_mul, sq]; exact ih.mul ih

theorem joint_antitone {z w : ℝ} {j : ℕ} (hz : 0 < z) (hj : (j:ℝ) ≤ z) (hw : z ≤ w) :
    w^j * Real.exp (-w) ≤ z^j * Real.exp (-z) := by
  have hd : 0 ≤ (w-z)/z := div_nonneg (sub_nonneg.mpr hw) hz.le
  have h₁ : w/z ≤ Real.exp ((w-z)/z) := by
    rw [show w/z = (w-z)/z+1 by field_simp; ring]
    exact Real.add_one_le_exp _
  have h₂ := pow_le_pow_left₀ (div_nonneg (hz.le.trans hw) hz.le) h₁ j
  rw [div_pow, ← Real.exp_nat_mul] at h₂
  have h₃ : (j:ℝ) * ((w-z)/z) ≤ w-z := by
    simpa [mul_div_cancel₀ _ hz.ne', mul_div_assoc] using mul_le_mul_of_nonneg_right hj hd
  have h₄ := (div_le_iff₀ (pow_pos hz j)).mp (h₂.trans (Real.exp_le_exp.mpr h₃))
  calc
    _ ≤ (Real.exp (w-z) * z^j) * Real.exp (-w) :=
      mul_le_mul_of_nonneg_right h₄ (Real.exp_pos _).le
    _ = _ := by rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; ring_nf

theorem joint_tail {x : ℝ} (hx : 128 ≤ x) (j : ℕ) (hj : j ≤ 4) :
    x^j * Real.exp (-x) ≤ R 1024 := by
  have he : Real.exp (-128) ≤ (3/8:ℝ)^128 := by
    have h : Real.exp (-1) ≤ 3/8 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]
      linarith [Real.exp_one_gt_d9]
    have hp := pow_le_pow_left₀ (Real.exp_pos _).le h 128
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp ⊢
    exact hp
  have hj' : (j:ℝ) ≤ 4 := by exact_mod_cast hj
  refine (joint_antitone (by norm_num) (by linarith) hx).trans ?_
  refine (mul_le_mul (pow_le_pow_right₀ (show (1:ℝ) ≤ 128 by norm_num) hj)
    he (Real.exp_pos _).le (by norm_num)).trans ?_
  norm_num [R,Q]

def expPoint (k : ℕ) : NBox :=
  if 128*Q ≤ k then ⟨0,1024⟩ else
    squares (taylor ((point k).divNat 32768) 0 16) 15

theorem expPoint_has (k : ℕ) : NHas (expPoint k) (Real.exp (-(R k))) := by
  unfold expPoint
  split
  · rename_i hk
    have h : 128 ≤ R k := by
      have := R_le hk
      simpa [R,QRpos.ne'] using this
    refine ⟨by simpa using (Real.exp_pos (-(R k))).le, ?_⟩
    simpa only [pow_zero,one_mul] using joint_tail h 0 (by decide)
  · rename_i hk
    have h : R k ≤ 128 := by
      have := R_le (le_of_not_ge hk)
      simpa [R,QRpos.ne'] using this
    have hv := (point_has k).divNat (show 0 < 32768 by decide)
    have he := (hv.expSmall (by norm_num; linarith) 16 (by decide)).squares 15
    rw [← Real.exp_nat_mul] at he
    norm_num at he
    rw [show 32768 * (R k / 32768) = R k by ring] at he
    exact he

def NBox.expNeg (a : NBox) := NBox.mk (expPoint a.hi).lo (expPoint a.lo).hi

theorem NHas.expNeg (h : NHas a x) : NHas a.expNeg (Real.exp (-x)) :=
  ⟨(expPoint_has _).1.trans (Real.exp_le_exp.mpr (neg_le_neg h.2)),
    (Real.exp_le_exp.mpr (neg_le_neg h.1)).trans (expPoint_has _).2⟩

def NBox.joint (a : NBox) (j : ℕ) : NBox :=
  if 128*Q ≤ a.lo then ⟨0,1024⟩ else
    let capped := NBox.mk a.lo (min a.hi (128*Q))
    let v := (capped.pow j).mul capped.expNeg
    if 128*Q < a.hi then ⟨0,max 1024 v.hi⟩ else v

theorem NHas.joint (h : NHas a x) (j : ℕ) (hj : j ≤ 4) :
    NHas (a.joint j) (x^j * Real.exp (-x)) := by
  have he : R (128*Q) = 128 := by simp [R,QRpos.ne']
  have hn := mul_nonneg (pow_nonneg h.nonneg j) (Real.exp_pos (-x)).le
  unfold NBox.joint
  split
  · rename_i hl
    exact ⟨R_zero.symm ▸ hn, joint_tail (by linarith [R_le hl,h.1]) j hj⟩
  · dsimp only
    split
    · rename_i hh
      refine ⟨by simpa using hn, ?_⟩
      rcases le_total 128 x with hx | hx
      · exact (joint_tail hx j hj).trans (R_le (le_max_left _ _))
      · have hc : NHas ⟨a.lo,min a.hi (128*Q)⟩ x :=
          ⟨h.1,by rw [min_eq_right hh.le, he]; exact hx⟩
        exact ((hc.pow j).mul hc.expNeg).2.trans (R_le (le_max_right _ _))
    · rename_i hh
      rw [min_eq_left (le_of_not_gt hh)]
      exact (h.pow j).mul h.expNeg

end PerdewSunSchurPSD.MellinInterval
