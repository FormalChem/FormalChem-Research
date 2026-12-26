module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ2DRefl.Projection

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness
namespace MorseAnd2DLJ.Replay
noncomputable section
set_option maxHeartbeats 1000000

-- Bounds on the two coordinates are kept separate to avoid square-root rounding.
-- The local horizontal coordinate points towards the other anchor.
-- y is twice the signed area determinant, scaled as in project.
structure Site where
  near : ℝ
  far : ℝ
  y : ℝ

def Site.d (p : Site) := p.far - p.near
def Site.realized (p : Site) (q : ℝ) := p.y^2 = 4*q*p.near-(q-p.d)^2
def Site.strip (p : Site) (l h u v : ℝ) :=
  l ≤ p.d ∧ p.d ≤ h ∧ u ≤ |p.y| ∧ |p.y| ≤ v

def Within (q : ℝ) (p r : Site) :=
  4*q*(4/5) ≤ (p.d-r.d)^2+(p.y-r.y)^2

def Across (q : ℝ) (p r : Site) (s : ℝ) :=
  4*q*s = (p.d+r.d)^2+(p.y-r.y)^2

theorem spread {q s U h l : ℝ} {p r : Site} (h0 : 0 ≤ q) (hq : q ≤ U)
    (ha : Across q p r s) (hs : s ≤ 2692/1000) (hr : l ≤ r.d)
    (pos : 0 ≤ h+l) (width : 4*U*(2692/1000) ≤ (h+l)^2) : p.d ≤ h := by
  unfold Across at ha
  by_contra! hn
  have t := pow_lt_pow_left₀ (show h+l < p.d+r.d by linarith) pos (by decide : (2:ℕ) ≠ 0)
  linarith [mul_le_mul_of_nonneg_left hs h0, sq_nonneg (p.y-r.y)]

theorem Across.flip {q s : ℝ} {p r : Site} (a : Across q p r s) : Across q r p s := by
  unfold Across at *; linarith only [a]

theorem parabola {L U q a c y : ℝ} (lo : L ≤ q) (hi : q ≤ U)
    (left : y^2 ≤ 4*L*a-(L-c)^2) (right : y^2 ≤ 4*U*a-(U-c)^2) :
    y^2 ≤ 4*q*a-(q-c)^2 := by
  rcases le_total q (2*a+c) with e|e
  · nlinarith only [left, mul_nonneg (sub_nonneg.mpr lo)
      (show 0 ≤ 4*a+2*c-q-L by linarith)]
  · nlinarith only [right, mul_nonneg (sub_nonneg.mpr hi)
      (show 0 ≤ U+q-4*a-2*c by linarith)]

theorem bottom {p : Site} {q a h u : ℝ}
    (hp : p.realized q) (pos : 0 ≤ q) (small : p.near ≤ q+269/100) (ha : a ≤ p.near)
    (hf : 269/100 ≤ p.far) (dh : p.d ≤ h)
    (edge : u^2 ≤ 4*q*a-(q-(269/100-a))^2)
    (back : u^2 ≤ 4*q*a-(q-h)^2) : u ≤ |p.y| := by
  unfold Site.realized at hp
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs,hp]
  rcases le_total p.d q with hd|hd
  · have t : q-p.d ≤ q+p.near-269/100 := by unfold Site.d; linarith
    have z := pow_le_pow_left₀ (sub_nonneg.mpr hd) t 2
    have m := mul_nonneg (sub_nonneg.mpr ha)
      (show 0 ≤ 2*q+2*(269/100)-p.near-a by
        linarith)
    nlinarith only [edge,z,m]
  · have z := pow_le_pow_left₀ (sub_nonneg.mpr hd) (sub_le_sub_right dh q) 2
    nlinarith only [back,z,mul_le_mul_of_nonneg_left ha pos]

theorem top {p : Site} {q L b F v : ℝ}
    (hp : p.realized q) (lo : L ≤ q) (hb : p.near ≤ b) (hf : p.far ≤ F)
    (pos : 0 ≤ p.near) (l : b+F ≤ L) (f : 0 ≤ F)
    (v0 : 0 ≤ v) (bound : 4*L*b-(L+b-F)^2 ≤ v^2) : |p.y| ≤ v := by
  unfold Site.realized Site.d at hp
  apply le_of_sq_le_sq _ v0
  rw [sq_abs, hp]
  have t := pow_le_pow_left₀ (show 0 ≤ q+p.near-F by linarith)
    (show q+p.near-F ≤ q-(p.far-p.near) by linarith) 2
  have m := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 2*q+2*F-b-p.near by linarith)
  have n := mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ q+L-2*b-2*F by linarith)
  nlinarith only [t,m,n,bound]

theorem sameSignGap {x y u v : ℝ} (hx : u ≤ |x|) (hx' : |x| ≤ v)
    (hy : u ≤ |y|) (hy' : |y| ≤ v) (hs : 0 ≤ x*y) :
    (x-y)^2 ≤ (v-u)^2 := by
  have t : (x-y)^2 = (|x|-|y|)^2 := by
    rw [sub_sq, sub_sq, sq_abs, sq_abs, mul_assoc (2:ℝ) |x|, ← abs_mul,abs_of_nonneg hs]
    ring
  rw [t]; apply sq_le_sq' <;> linarith

theorem different {p r : Site} {q L l h u v : ℝ}
    (a : p.strip l h u v) (b : r.strip l h u v) (w : Within q p r)
    (lo : L ≤ q) (gap : (h-l)^2+(v-u)^2 < 4*L*(4/5)) : p.y*r.y < 0 := by
  obtain ⟨a1,b1,c,d⟩ := a
  obtain ⟨e,f,g,i⟩ := b
  unfold Within at w
  by_contra! hn
  have t : (p.d-r.d)^2 ≤ (h-l)^2 := by apply sq_le_sq' <;> linarith
  linarith [sameSignGap c d g i hn]

theorem farAcross {p r : Site} {q U s l h u v k : ℝ}
    (a : p.strip l h u v) (b : r.strip l h u v) (w : Across q p r s)
    (pos : 0 < q) (hi : q ≤ U) (l0 : 0 ≤ l) (u0 : 0 ≤ u)
    (k0 : 0 ≤ k) (gap : U*k ≤ l^2+u^2) (hs : p.y*r.y < 0) : k ≤ s := by
  obtain ⟨a1,_,a2,_⟩ := a
  obtain ⟨b1,_,b2,_⟩ := b
  have z : (p.y-r.y)^2 = (|p.y|+|r.y|)^2 := by
    rw [sub_sq,add_sq,sq_abs,sq_abs,mul_assoc (2:ℝ) |p.y|,← abs_mul,abs_of_neg hs]
    ring
  unfold Across at w
  rw [z] at w
  apply le_of_mul_le_mul_left _ pos
  linarith [pow_le_pow_left₀ (by linarith : 0 ≤ 2*l)
    (show 2*l ≤ p.d+r.d by linarith) 2, pow_le_pow_left₀ (by linarith : 0 ≤ 2*u)
    (show 2*u ≤ |p.y|+|r.y| by linarith) 2,mul_le_mul_of_nonneg_right hi k0]

theorem closeAcross {p r : Site} {q L s l h u v j : ℝ}
    (a : p.strip l h u v) (b : r.strip l h u v) (w : Across q p r s)
    (lo : L ≤ q) (l0 : 0 ≤ l) (hs : 4/5 ≤ s) (pos : 0 ≤ q)
    (cut : p.d ≤ j) (gap : (j+h)^2+(v-u)^2 < 4*L*(4/5)) : p.y*r.y < 0 := by
  obtain ⟨a1,_,a2,a3⟩ := a
  obtain ⟨b1,b2,b3,b4⟩ := b
  by_contra! hn
  unfold Across at w
  linarith [sameSignGap a2 a3 b3 b4 hn,mul_le_mul_of_nonneg_left hs pos,
    pow_le_pow_left₀ (show 0 ≤ p.d+r.d by linarith) (add_le_add cut b2) 2]

end
end MorseAnd2DLJ.Replay
