module

public import FormalChemResearch.PerdewSunFx.CoarseFloor

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Coarse
open Reciprocal Partition

@[expose] def valid (p q : Edge) (c : ℕ) :=
  let a := floorOn (2^40+p.1) (2^40+p.2) q.1 q.2 0 panels
  let b := floorOn (2^40-p.2) (2^40-p.1) q.1 q.2 0 panels
  decide (p.1 ≤ p.2 ∧ p.2 ≤ 2^40 ∧ q.1 ≤ q.2 ∧ 0 < q.2 ∧
    c*(2*2^80*q.2^3*10^36) ≤
      (3*61*61*62*2^120*2^44)*(2^80-p.2^2)*((2^40-p.2)^3*a+(2^40+p.1)^3*b))

private theorem ratio {l h u v : ℕ} {r w : ℝ} (hr : 0 < r) (hw : 0 < w)
    (hl : (l:ℝ) ≤ 2^40*r) (hh : 2^40*r ≤ (h:ℝ))
    (hu : (u:ℝ) ≤ 2^40*w) (hv : 2^40*w ≤ (v:ℝ)) (ht : r/w ≤ node lastKnot) :
    (floorOn l h u v 0 panels:ℝ)/10^36 ≤ chart tailCap lastKnot panels (r/w) := by
  apply chart_bound (div_pos hr hw) ht
  · rw [div_mul_eq_mul_div,le_div_iff₀ hw]
    exact (mul_le_mul_of_nonneg_right hl hw.le).trans (by
      linarith only [mul_le_mul_of_nonneg_left hv hr.le])
  · rw [div_mul_eq_mul_div,div_le_iff₀ hw]
    exact (mul_le_mul_of_nonneg_left hu hr.le).trans (by
      linarith only [mul_le_mul_of_nonneg_right hh hw.le])

private theorem credit_aux (s t v a b c : ℝ) (hv : 0 < v)
    (h : c*(2*2^80*v^3*10^36) ≤
      (3*61*61*62*2^120*2^44)*(2^80-t^2)*((2^40-t)^3*a+(2^40+s)^3*b)) :
    c ≤ scaleGrid*(1-(t/2^40)^2)*
      (((2^40-t)/v)^3*(a/10^36)/2+((2^40+s)/v)^3*(b/10^36)/2) := by
  unfold scaleGrid
  field_simp
  linarith only [h]

theorem valid_credit {p q : Edge} {c : ℕ} (h : valid p q c = true)
    {r u : ℝ} (hi : inside (root p q) r u) (hr : r ∈ Set.Ico 0 1)
    (hu : u ∈ Set.Ioc 0 1) (ht : (1+r)/u ≤ node lastKnot) :
    (c:ℝ) ≤ scaleGrid * adjustment false r u := by
  unfold valid at h
  replace h := of_decide_eq_true h
  obtain ⟨hp,hq,_,hv,h⟩ := h
  have hv' : 0 < (q.2:ℝ) := by exact_mod_cast hv
  have hd : p.2^2 ≤ 2^80 := (Nat.pow_le_pow_left hq 2).trans (by norm_num)
  have hb := (Nat.cast_le (α:=ℝ)).mpr h
  simp only [Nat.cast_sub hd,Nat.cast_sub hq,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] at hb
  have hf := credit_aux p.1 p.2 q.2 _ _ c hv' hb
  have hw := hu.1
  have ha : 0 < 1+r := by linarith [hr.1]
  have hm := sub_pos.mpr hr.2
  simp only [inside,root] at hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hi
  have h₅ : (q.1:ℝ) ≤ 2^40*u := by linarith only [h₃]
  have h₆ : 2^40*u ≤ (q.2:ℝ) := by linarith only [h₄]
  have A := ratio (l:=2^40+p.1) (h:=2^40+p.2) ha hw
    (by push_cast; linarith only [h₁]) (by push_cast; linarith only [h₂]) h₅ h₆ ht
  have B := ratio (l:=2^40-p.2) (h:=2^40-p.1) hm hw
    (by rw [Nat.cast_sub hq]; push_cast; linarith only [h₂])
    (by rw [Nat.cast_sub (hp.trans hq)]; push_cast; linarith only [h₁]) h₅ h₆
    ((div_le_div_of_nonneg_right (by linarith [hr.1]) hw.le).trans ht)
  have hs : (p.2:ℝ) ≤ 2^40 := by exact_mod_cast hq
  have hz : 0 ≤ 2^40-(p.2:ℝ) := by linarith
  have H : (2^40-(p.2:ℝ))/q.2 ≤ (1-r)/u := by
    rw [div_le_div_iff₀ hv' hw]
    linarith only [mul_le_mul_of_nonneg_right h₂ hw.le,mul_le_mul_of_nonneg_left h₆ hm.le]
  have J : (2^40+(p.1:ℝ))/q.2 ≤ (1+r)/u := by
    rw [div_le_div_iff₀ hv' hw]
    linarith only [mul_le_mul_of_nonneg_right h₁ hw.le,mul_le_mul_of_nonneg_left h₆ ha.le]
  have hpos : 0 ≤ 1-((p.2:ℝ)/2^40)^2 := by
    nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg p.2 (α:=ℝ)) hs 2]
  have hrad : 1-((p.2:ℝ)/2^40)^2 ≤ (1-r)*(1+r) := by
    nlinarith only [pow_le_pow_left₀ hr.1 h₂ 2]
  have hS := scale_positive
  simp only [adjustment,Bool.false_eq_true,↓reduceIte,one_mul,payment,sub_neg_eq_add,
    ← sub_eq_add_neg]
  rw [← mul_assoc]
  refine hf.trans (mul_le_mul (mul_le_mul_of_nonneg_left hrad hS.le) ?_
    (by positivity) (mul_nonneg hS.le (hpos.trans hrad)))
  exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀
    (by positivity) H 3) A (by positivity) (by positivity)) (by norm_num))
    (div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) J 3) B
      (by positivity) (by positivity)) (by norm_num))

end Coarse

end FormalChemResearch.PerdewSunFx.D128
