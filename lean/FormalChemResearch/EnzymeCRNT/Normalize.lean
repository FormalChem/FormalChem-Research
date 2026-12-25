module

public import FormalChemResearch.EnzymeCRNT.Separation

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual

theorem dot_ne_left {z w : ℂ} (h : 0 < dot z w) : z ≠ 0 := by
  rintro rfl
  simp [dot] at h

theorem dot_ne_right {z w : ℂ} (h : 0 < dot z w) : w ≠ 0 := by
  rintro rfl
  simp [dot] at h

theorem dot_ratio {z w : ℂ} (h : w ≠ 0) : 0 < (z/w).re ↔ 0 < dot z w := by
  have he (a : ℂ) : dot (a*w) w = a.re * Complex.normSq w := by
    simp only [dot,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
    ring
  specialize he (z/w)
  rw [div_mul_cancel₀ _ h] at he
  rw [he,mul_pos_iff_of_pos_right (Complex.normSq_pos.mpr h)]

theorem cross_ratio {z w : ℂ} (h : 0 < cross z w) : (z/w).im < 0 := by
  have hn : w ≠ 0 := by rintro rfl; simp [cross] at h
  have he (a : ℂ) : cross (a*w) w = -a.im * Complex.normSq w := by
    simp only [cross,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
    ring
  specialize he (z/w)
  rw [div_mul_cancel₀ _ hn] at he
  rwa [he,mul_pos_iff_of_pos_right (Complex.normSq_pos.mpr hn),neg_pos] at h

namespace Branch

def D (A : Branch) (z : ℂ) := A.h z / A.p z
def T (A : Branch) (z : ℂ) := A.t z / A.h z
def R (A : Branch) (z : ℂ) := A.k z / A.h z

variable {A B : Branch} {z : ℂ}

theorem Signs.h_ne (a : A.Signs z) : A.h z ≠ 0 := dot_ne_left a.hp
theorem Signs.p_ne (a : A.Signs z) : A.p z ≠ 0 := dot_ne_right a.hp
theorem Signs.d_ne (a : A.Signs z) : A.D z ≠ 0 := div_ne_zero a.h_ne a.p_ne

theorem Signs.dot_ratio_pos (a : A.Signs z) : 0 < dot (A.R z) (A.T z) := by
  have hn : A.R z ≠ 0 := div_ne_zero (dot_ne_left a.kp) a.h_ne
  have he : A.T z / A.R z = A.t z / A.k z := by
    unfold T R
    rw [div_div_div_cancel_right₀ a.h_ne]
  have hp := (dot_ratio (dot_ne_right a.tk)).mpr a.tk
  rw [← he,dot_ratio hn] at hp
  unfold dot at hp ⊢
  linarith

theorem Signs.normalized (a : A.Signs z) (b : B.Signs z) :
    Separated (A.R z) (B.R z) (A.T z / B.D z) (B.T z / A.D z) (A.D z) (B.D z) := by
  have ax := div_mul_cancel₀ (A.T z) b.d_ne
  have by' := div_mul_cancel₀ (B.T z) a.d_ne
  refine ⟨(dot_ratio a.p_ne).mpr a.hp,(dot_ratio b.p_ne).mpr b.hp,?_,?_,?_,?_,
    cross_ratio a.kh,cross_ratio b.kh,?_,?_,?_,?_⟩
  · rw [ax]; exact (dot_ratio a.h_ne).mpr a.th
  · rw [by']; exact (dot_ratio b.h_ne).mpr b.th
  · rw [mul_comm (A.D z),← mul_assoc,ax,T,D,div_mul_div_cancel₀ a.h_ne]
    exact (dot_ratio a.p_ne).mpr a.tp
  · rw [← mul_assoc,by',T,D,div_mul_div_cancel₀ b.h_ne]
    exact (dot_ratio b.p_ne).mpr b.tp
  · rw [ax]; exact a.dot_ratio_pos
  · rw [by']; exact b.dot_ratio_pos
  · rw [R,D,div_mul_div_cancel₀ a.h_ne]; exact (dot_ratio a.p_ne).mpr a.kp
  · rw [R,D,div_mul_div_cancel₀ b.h_ne]; exact (dot_ratio b.p_ne).mpr b.kp
