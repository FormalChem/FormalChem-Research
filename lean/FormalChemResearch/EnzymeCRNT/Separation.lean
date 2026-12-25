module

public import FormalChemResearch.EnzymeCRNT.Branch

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual

theorem cross_swap (x y : ℂ) : cross x y = -cross y x := by unfold cross; ring

theorem cross_of_opposite_im {x y d e : ℂ} (hx : 0 < x.im) (hy : y.im ≤ 0)
    (hd : 0 < d.re) (he : 0 < e.re)
    (hxe : 0 < (x*e).re) (hyd : 0 < (y*d).re)
    (hxd : 0 < (x*(d*e)).re) (hye : 0 < (y*(d*e)).re) : 0 < cross y x := by
  have hprod : 0 < (d*e).re * cross y x := by
    have eq : (d*e).re * cross y x = x.im*(y*(d*e)).re - y.im*(x*(d*e)).re := by
      simp only [cross,Complex.mul_re]
      ring
    rw [eq]
    exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hy hxd.le) (mul_pos hx hye))
  have hr : 0 ≤ (d*e).re := by
    by_contra! h
    have hp : 0 < d.im*e.im := (mul_pos hd he).trans (sub_neg.mp (by rwa [Complex.mul_re] at h))
    rcases mul_pos_iff.mp hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · have xre := pos_of_mul_pos_left ((mul_pos hx h₂).trans (sub_pos.mp
        (show 0 < x.re*e.re-x.im*e.im by rwa [Complex.mul_re] at hxe))) he.le
      have di : 0 < (d*e).im := by rw [Complex.mul_im]; positivity
      rw [Complex.mul_re] at hxd
      exact (sub_neg.mpr ((mul_neg_of_pos_of_neg xre h).trans (mul_pos hx di))).not_ge hxd.le
    · have yre := pos_of_mul_pos_left ((mul_nonneg_of_nonpos_of_nonpos hy h₁.le).trans_lt
        (sub_pos.mp (show 0 < y.re*d.re-y.im*d.im by rwa [Complex.mul_re] at hyd))) hd.le
      have di : (d*e).im < 0 := by
        rw [Complex.mul_im]
        exact add_neg (mul_neg_of_pos_of_neg hd h₂) (mul_neg_of_neg_of_pos h₁ he)
      rw [Complex.mul_re] at hye
      exact (sub_neg.mpr ((mul_neg_of_pos_of_neg yre h).trans_le
        (mul_nonneg_of_nonpos_of_nonpos hy di.le))).not_ge hye.le
  exact pos_of_mul_pos_right hprod hr

structure Separated (r s x y d e : ℂ) : Prop where
  rd : 0 < d.re
  re : 0 < e.re
  rx : 0 < (x*e).re
  ry : 0 < (y*d).re
  xd : 0 < (x*(d*e)).re
  yd : 0 < (y*(d*e)).re
  ir : r.im < 0
  is : s.im < 0
  cr : 0 < dot r (x*e)
  cs : 0 < dot s (y*d)
  pr : 0 < (r*d).re
  ps : 0 < (s*e).re

namespace Separated
variable {r s x y d e : ℂ}

theorem swap (h : Separated r s x y d e) : Separated s r y x e d := by
  exact ⟨h.re,h.rd,h.ry,h.rx,by rw [mul_comm e]; exact h.yd,
    by rw [mul_comm e]; exact h.xd,h.is,h.ir,h.cs,h.cr,h.ps,h.pr⟩

theorem upper (h : Separated r s x y d e) (hx : 0 < x.im) :
    0 < cross r x ∧ 0 < cross s x := by
  have hd : 0 < dot x (x*e) := by
    have eq : dot x (x*e) = (x.re^2+x.im^2)*e.re := by
      simp only [dot,Complex.mul_re,Complex.mul_im]
      ring
    rw [eq]
    exact mul_pos (by positivity) h.re
  constructor
  · apply pos_of_mul_pos_right _ h.rx.le
    have eq : (x*e).re * cross r x = dot r (x*e)*x.im - r.im*dot x (x*e) := by
      unfold cross dot
      ring
    rw [eq]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos h.ir hd).trans (mul_pos h.cr hx))
  · apply pos_of_mul_pos_right _ h.re.le
    have eq : e.re * cross s x = (s*e).re*x.im - s.im*(x*e).re := by
      simp only [cross,Complex.mul_re]
      ring
    rw [eq]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos h.is h.rx).trans (mul_pos h.ps hx))

theorem nonzero {a b c f : ℝ} (h : Separated r s x y d e)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hf : 0 ≤ f)
    (hp : 0 < a ∨ 0 < b) :
    1 + (a : ℂ)*r + b*s + c*x + f*y ≠ 0 := by
  intro he
  have cr (z : ℂ) : z.im + a*cross r z + b*cross s z + c*cross x z + f*cross y z = 0 := by
    have hh := congrArg (fun w => cross w z) he
    simp [cross] at hh ⊢
    linarith
  have h₁ (hx : 0 < x.im) (hy : 0 ≤ cross y x) : False := by
    obtain ⟨hr,hs⟩ := h.upper hx
    have he' := cr x
    have hz : cross x x = 0 := by unfold cross; ring
    rw [hz] at he'
    linarith [mul_nonneg ha hr.le,mul_nonneg hb hs.le,mul_nonneg hf hy]
  have h₂ (hy : 0 < y.im) (hx : 0 ≤ cross x y) : False := by
    obtain ⟨hs,hr⟩ := h.swap.upper hy
    have he' := cr y
    have hz : cross y y = 0 := by unfold cross; ring
    rw [hz] at he'
    linarith [mul_nonneg ha hr.le,mul_nonneg hb hs.le,mul_nonneg hc hx]
  rcases le_or_gt x.im 0 with hx | hx
  · rcases le_or_gt y.im 0 with hy | hy
    · have hi := congrArg Complex.im he
      simp at hi
      have hr : a*r.im + b*s.im < 0 := by
        rcases hp with h' | h'
        · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h' h.ir)
            (mul_nonpos_of_nonneg_of_nonpos hb h.is.le)
        · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha h.ir.le)
            (mul_neg_of_pos_of_neg h' h.is)
      linarith [mul_nonpos_of_nonneg_of_nonpos hc hx,mul_nonpos_of_nonneg_of_nonpos hf hy]
    · exact h₂ hy (cross_of_opposite_im hy hx h.re h.rd h.ry h.rx h.swap.xd h.swap.yd).le
  · rcases le_or_gt y.im 0 with hy | hy
    · exact h₁ hx (cross_of_opposite_im hx hy h.rd h.re h.rx h.ry h.xd h.yd).le
    rcases le_or_gt 0 (cross y x) with h' | h'
    · exact h₁ hx h'
    · exact h₂ hy (by rw [cross_swap]; linarith)
