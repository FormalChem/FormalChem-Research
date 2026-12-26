module

public import FormalChemResearch.PerdewSunFx.QuinticForm

public import FormalChemResearch.PerdewSunFx.FormSign

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 300000

namespace Replay
open Blocks Partition

noncomputable section
set_option maxHeartbeats 6000000

@[expose] def comparison (p q : ℕ) (r s d z : ℝ) :=
  2*Profile.factor p*Profile.factor q*2^440*(2^40*d)^8*z +
    2^44*(2^40*s)*(2^40*(1+r))*(2^40*(1-r))*
    Profile.cleared p q (2^40*(1+r)*(2^40*s)) (2^40*(1-r)*(2^40*s)) (2^40*(2^40*d))

theorem score_form {c : Cell} (hr : c.r ≤ c.t) (ht : c.t ≤ 2^40)
    (hu : c.u ≤ c.v) (hv : c.v ≤ 2^40) {w : ℕ} (hw : Bounded w)
    (inv : Bool) (p q : ℕ) (x y : ℝ) :
    let r := place c.asBox.x₀ c.asBox.x₁ x
    let u := place c.asBox.y₀ c.asBox.y₁ y
    Form x y 62 69 1727 (score c inv w p q)
      (comparison p q r (if inv then u else 1) (if inv then 1 else u)
        (blendGrid 62 61 (at64 w) x y)) := by
  intro r u
  let A := (2^40+(c.r:ℤ))+(2^40+(c.t:ℤ))*X
  let B := (2^40-(c.r:ℤ))+(2^40-(c.t:ℤ))*X
  let U := (c.u:ℤ)+c.v*Y
  let S := if inv then U else 2^40*(1+Y)
  let D := if inv then 2^40*(1+Y) else U
  let s := if inv then u else 1
  let d := if inv then 1 else u
  have ha : Form x y 1 0 42 A (2^40*(1+r)) := by
    have f := radial_form (s:=2^40+(c.r:ℤ)) (t:=2^40+(c.t:ℤ)) (a:=41)
      (by rw [abs_le];omega) (by rw [abs_le];omega) x y
    push_cast at f
    dsimp only [r,Cell.asBox,root,place]
    convert f using 1 <;> ring
  have hb : Form x y 1 0 42 B (2^40*(1-r)) := by
    have f := radial_form (s:=2^40-(c.r:ℤ)) (t:=2^40-(c.t:ℤ)) (a:=41)
      (by rw [abs_le];omega) (by rw [abs_le];omega) x y
    push_cast at f
    dsimp only [r,Cell.asBox,root,place]
    convert f using 1 <;> ring
  have hu' : Form x y 0 1 41 U (2^40*u) := by
    have f := angular_form (s:=c.u) (t:=c.v) (a:=40)
      (by rw [abs_le];omega) (by rw [abs_le];omega) x y
    push_cast at f
    dsimp only [u,Cell.asBox,root,place]
    convert f using 1; ring
  have hq : Form x y 0 1 41 (2^40*(1+Y)) (2^40*1) := (numeral x y 40).mul (f_form x y)
  have hs : Form x y 0 1 41 S (2^40*s) := by
    unfold S s; split; exact hu'; exact hq
  have hd : Form x y 0 1 41 D (2^40*d) := by
    unfold D d; split; exact hq; exact hu'
  have hm := charge_form p q (ha.mul hs) (hb.mul hs)
    (((numeral x y 40).mul (e_form x y)).mul hd)
  rw [mul_one] at hm
  have h₂ := (((((((numeral x y 44).mul hs).mul ha).mul hb).mul hm).mul
    ((e_form x y).pow 52)).mul ((f_form x y).pow 60))
  rw [one_pow,one_pow,mul_one,mul_one] at h₂
  have h₁ := (((((numeral x y 1).mul (stretch_form p x y)).mul
    (stretch_form q x y)).mul (numeral x y 440)).mul (hd.pow 8)).mul (area_form hw x y)
  rw [pow_one,pow_one] at h₁
  exact h₁.add h₂

end

end Replay

end FormalChemResearch.PerdewSunFx.D128
