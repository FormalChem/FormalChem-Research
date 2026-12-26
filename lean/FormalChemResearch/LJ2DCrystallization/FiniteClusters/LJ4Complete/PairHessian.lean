module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Complete.Curvature

@[expose] public section

set_option synthInstance.maxSize 100000

open LJ2DSeparationAndWitness
namespace MorseAnd2DLJ.Slice
open Curvature
noncomputable section

def q (a p d t : ℝ) := a + 2*t*p + t^2*d
def slope (a p d t : ℝ) := g (q a p d t) * (2*(p+t*d))
def hess (a p d t : ℝ) :=
  (42/(q a p d t)^8-24/(q a p d t)^5)*(2*(p+t*d))^2 + 2*g (q a p d t)*d

theorem derivatives {a p d t : ℝ} (h : 0 < q a p d t) :
    HasDerivAt (fun x => ljPair (q a p d x)) (slope a p d t) t ∧
    HasDerivAt (slope a p d) (hess a p d t) t := by
  have ht := hasDerivAt_id' t
  have hd : HasDerivAt (q a p d) (2*(p+t*d)) t := by
    convert ((((ht.const_mul 2).mul_const p).const_add a).add ((ht.pow 2).mul_const d)) using 1
    · rfl
    ring
  refine ⟨(first h).comp t hd,?_⟩
  convert ((second h).comp t hd).mul (((ht.mul_const d).const_add p).const_mul 2) using 1
  · rfl
  unfold hess
  simp only [Function.comp_apply]
  ring

theorem shift {a p d t : ℝ} (ha : a ≤ 3) (hp : p^2 ≤ a*d)
    (hd : d ∈ Set.Icc (0:ℝ) (2/10^8)) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a-1/1000 ≤ q a p d t ∧ q a p d t ≤ a+1/1000 := by
  have h : p^2 ≤ 6/10^8 := by
    linarith [mul_le_mul_of_nonneg_right ha hd.1,hd.2]
  have u : -3/10000 ≤ p ∧ p ≤ 3/10000 := by constructor <;> nlinarith
  have v : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  unfold q
  constructor <;> linarith [mul_le_mul_of_nonneg_left u.1 ht.1,
    mul_le_mul_of_nonneg_left u.2 ht.1,mul_le_mul_of_nonneg_right v hd.1,
    mul_nonneg (sq_nonneg t) hd.1,ht.2,hd.2]

theorem shortH {a p d t : ℝ} (hq : q a p d t ∈ Set.Icc (99/100:ℝ) (101/100))
    (hd : d ∈ Set.Icc (0:ℝ) (2/10^8)) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    28*p^2 - 3/5*d ≤ hess a p d t := by
  let x := q a p d t
  have lo : 99/100 ≤ x := hq.1
  have hi : x ≤ 101/100 := hq.2
  have hx : 0 < x := by linarith
  have h : 14 ≤ 42/x^8-24/x^5 := by
    field_simp
    linarith [pow_le_pow_left₀ hx.le hi 8,pow_le_pow_left₀ hx.le hi 3]
  have u : -1/4 ≤ g x := by
    unfold g
    field_simp
    linarith [pow_le_pow_left₀ (by norm_num) lo 7,pow_le_pow_left₀ (by norm_num) lo 3]
  have j : (t*d)^2 ≤ 2/10^8*d := by
    have hh : t*d ≤ d := mul_le_of_le_one_left hd.1 ht.2
    nlinarith only [mul_nonneg ht.1 hd.1,hh,hd.1,hd.2,
      mul_le_mul_of_nonneg_right hh (mul_nonneg ht.1 hd.1),
      mul_le_mul_of_nonneg_left (hh.trans hd.2) hd.1]
  unfold hess
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (2*(p+t*d))),
    mul_le_mul_of_nonneg_right u hd.1,sq_nonneg (p+2*t*d),j,hd.1]

theorem longH {a p d t : ℝ} (hq : q a p d t ∈ Set.Icc (295/100:ℝ) 3)
    (hp : (p+t*d)^2 ≤ q a p d t*d) (hd : 0 ≤ d) :
    -2*d ≤ hess a p d t := by
  let x := q a p d t
  have lo : 295/100 ≤ x := hq.1
  have hx : 0 < x := by linarith
  have h : -1/8 ≤ 42/x^8-24/x^5 := by
    have u : 24/x^5 ≤ 1/8 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [pow_le_pow_left₀ (by norm_num) lo 5]
    linarith [show 0 ≤ 42/x^8 by positivity]
  have u : 0 ≤ g x := by
    unfold g
    field_simp
    linarith [pow_le_pow_left₀ (by norm_num) lo 3]
  unfold hess
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (2*(p+t*d))),
    mul_nonneg u hd, hp, mul_le_mul_of_nonneg_right hq.2 hd,hd]
end
end MorseAnd2DLJ.Slice
