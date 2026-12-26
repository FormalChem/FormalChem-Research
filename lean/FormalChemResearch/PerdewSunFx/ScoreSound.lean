module

public import FormalChemResearch.PerdewSunFx.ScoreForm

public import FormalChemResearch.PerdewSunFx.SplitSound

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 300000

namespace Replay
open Blocks Partition

theorem hom_scale (p : ℕ) (a d t : ℝ) :
    Profile.homogeneous p (t*a) (t*d) = t^5*Profile.homogeneous p a d := by
  have h (v : Minorant.Coeff) (x y : ℝ) :
      Minorant.value v (t*x) (t*y) = t^5*Minorant.value v x y := by
    unfold Minorant.value
    ring
  unfold Profile.homogeneous
  dsimp only
  rw [← h]
  congr 1 <;> ring

theorem clear_scale (p q : ℕ) (a b d t : ℝ) :
    Profile.cleared p q (t*a) (t*b) (t*d) = t^8*Profile.cleared p q a b d := by
  rw [Profile.cleared,Profile.cleared,hom_scale,hom_scale]
  ring

theorem compare_eq (p q : ℕ) (v : Bool) (r u z : ℝ) :
    (unitScale:ℝ)*comparison p q r (if v then u else 1) (if v then 1 else u) z =
      2^760*Profile.comparison p q v r u (unitScale*z) := by
  let s := if v then u else 1
  let d := if v then 1 else u
  have he (a : ℝ) : 2^40*a*(2^40*s)=2^80*(a*s) := by ring
  have hf : 2^40*(2^40*d)=2^80*d := by ring
  rw [comparison,he,he,hf,clear_scale]
  unfold Profile.comparison scaleGrid unitScale
  dsimp only [s,d]
  push_cast
  ring

theorem grid_lower {w : ℕ} {g : Table} (h : Below w g) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    (unitScale:ℝ)*blendGrid 62 61 (at64 w) x y ≤ blendGrid 62 61 g x y := by
  have mul (n : ℕ) (t : ℝ) (f : ℕ → ℝ) :
      (unitScale:ℝ)*blendRow n t f = blendRow n t (fun i => (unitScale:ℝ)*f i) := by
    simpa using (blend_affine n t unitScale 0 f).symm
  rw [blendGrid,mul]
  apply blend_mono 62 hx
  intro i hi
  rw [mul]
  apply blend_mono 61 hy
  intro j hj
  exact_mod_cast h i hi j hj

theorem score_sound {c : Cell} {v : Bool} {w p q : ℕ} {g : Table}
    (hr : c.r ≤ c.t) (ht : c.t ≤ 2^40) (hu : c.u ≤ c.v) (hv : c.v ≤ 2^40)
    (hw : Bounded w) (hg : Below w g) (hc : Profile.Certified c.asBox v p q)
    (ok : clearSign (score c v w p q) = true) : signAt v c.asBox g := by
  have hb : c.asBox.x₀ ≤ c.asBox.x₁ ∧ c.asBox.y₀ ≤ c.asBox.y₁ := by
    simp only [Cell.asBox,root]
    exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity),
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hu) (by positivity)⟩
  intro x hx y hy r u h₁ h₂ h₃
  have h := (score_form hr ht hu hv hw v p q x y).nonneg (by decide) ok hx hy
  have hd := mul_nonneg (Nat.cast_nonneg (α:=ℝ) unitScale) h
  rw [compare_eq] at hd
  have he := Profile.comparison_sound hc.1 hc.2.1 h₁ h₂.1
    (hc.2.2 r u (Profile.in_box hb hx hy) h₁ h₂.1 h₃)
    (nonneg_of_mul_nonneg_right hd (by positivity))
  exact he.trans (add_le_add (grid_lower hg hx hy) le_rfl)

end Replay

end FormalChemResearch.PerdewSunFx.D128
