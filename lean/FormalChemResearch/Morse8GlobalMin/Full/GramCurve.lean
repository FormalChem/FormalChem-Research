module

public import FormalChemResearch.Morse8GlobalMin.Full.SeparationBounds
public import FormalChemResearch.Morse8GlobalMin.Full.Curve

@[expose] public section


/-! Supports in squared radius for a sum of integer Gram multipliers.
The multiplier unit is 1/40 and the energy unit is 1/100000. -/

namespace Morse8
open MorseSeparationAndTransition
set_option maxHeartbeats 1000000

def knots : List (ℤ × ℤ) :=
  [(-20,-152150),(-19,-147600),(-14,-135250),(-8,-121040),(0,-102860),
   (8,-85380),(16,-68450),(24,-51990),(32,-35950)]

def gramBox : Region := ⟨⟨797400000000,1604000000000⟩,⟨0,0⟩,⟨0,0⟩⟩
def GramTilt (r : Fixed) :=
  let z := r.u-oneZ
  z*(z-sigmaZ*r*r.u)-oneZ

def gramCheck (b : Region) : Bool :=
  let v := (GramTilt b.r).lo
  let q := b.r*b.r
  b.r.good && decide (∀ k ∈ knots,
    k.2*400000000 ≤ 40*v + min (k.1*q.lo) (k.1*q.hi))

theorem gram_tilt_has {r : Fixed} {s : ℝ} (h : r.has s) (hg : r.good = true) :
    (GramTilt r).has (tilted (3/10) s) := by
  have h₁ : oneZ.has 1 := by norm_num [oneZ,Fixed.has,fp,fixed,unitZ]
  have h₂ : sigmaZ.has (3/10) := by norm_num [sigmaZ,Fixed.has,fp,fixed,unitZ]
  have h₃ := h.u hg
  rw [show tilted (3/10) s =
        (morseU 3 s-1)*((morseU 3 s-1) - 3/10*s*morseU 3 s)-1 by
      unfold tilted morsePair; ring]
  exact ((h₃.sub h₁).mul ((h₃.sub h₁).sub ((h₂.mul h).mul h₃))).sub h₁

theorem knot_curve (cover : gramBox.covered gramCheck) {s : ℝ}
    (hl : 3987/5000 ≤ s) (hu : s ≤ (strongMax:ℝ))
    (k : ℤ × ℤ) (hk : k ∈ knots) :
    (k.2:ℝ)/100000 ≤ tilted (3/10) s + (k.1:ℝ)/40*s^2 := by
  obtain ⟨b,ok,h,_,_⟩ := cover s 0 0 (by
    norm_num [strongMax,gramBox,Region.has,Fixed.has,fp,unitZ] at hu ⊢
    exact ⟨hl,hu⟩)
  obtain ⟨hg,hc⟩ := Bool.and_eq_true_iff.mp ok
  have h₄ := gram_tilt_has h hg
  have h₅ := (Int.cast_le (R := ℝ)).mpr (of_decide_eq_true hc k hk)
  push_cast at h₅
  have hv := h₄.1
  have hq := h.mul h
  unfold fp at hv
  unfold Fixed.has fp at hq
  norm_num [unitZ] at hv hq
  rcases le_total (0:ℝ) k.1 with hp|hp
  · linarith only [hv,h₅,mul_le_mul_of_nonneg_left hq.1 hp,
      min_le_left ((k.1:ℝ)*(b.r*b.r).lo) ((k.1:ℝ)*(b.r*b.r).hi)]
  · linarith only [hv,h₅,mul_le_mul_of_nonpos_left hq.2 hp,
      min_le_right ((k.1:ℝ)*(b.r*b.r).lo) ((k.1:ℝ)*(b.r*b.r).hi)]

end Morse8
