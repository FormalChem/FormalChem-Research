module

public import FormalChemResearch.PerdewSunFx.RadialDefect

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Axis
open Real
noncomputable section

@[expose] def delta (r t : ℝ) (xs : List ℤ) (n : ℕ) :=
  2^79*cos (n*arccos r) - val xs t

private theorem initial (e : PanelEdge) {r t : ℝ} (hr : r ∈ Set.Icc (-1:ℝ) 1)
    (he : 32768*r = center e + radius e*t) :
    delta r t (states e 0).current 0 = 0 ∧ delta r t (states e 0).after 1 = 0 := by
  have hz (i : ℕ) : read (List.replicate 59 0) i = 0 := by
    rw [read,List.getElem?_replicate]; split <;> rfl
  have hv (a b : ℤ) : val (a::b::List.replicate 59 0) t = a + (b:ℝ)*t := by
    rw [val,sum_range_succ' _ 60,sum_range_succ' _ 59]
    have h (i : ℕ) : read (a::b::List.replicate 59 0) (i+1+1) = 0 := hz i
    simp only [h,Int.cast_zero,zero_mul,sum_const_zero,zero_add,pow_zero,mul_one,pow_one]
    change (b:ℝ)*t+a = _
    ring
  change 2^79*cos (↑(0:ℕ)*arccos r)-val (2^79::0::List.replicate 59 0) t = 0 ∧
    2^79*cos (↑(1:ℕ)*arccos r) -
      val (2^64*center e::2^64*radius e::List.replicate 59 0) t = 0
  rw [hv,hv]
  simp only [Nat.cast_zero,zero_mul,cos_zero,mul_one,Int.cast_pow,Int.cast_ofNat,
    Int.cast_zero,add_zero,sub_self,Nat.cast_one,one_mul,cos_arccos hr.1 hr.2,
    Int.cast_mul,Int.cast_natCast,true_and]
  linarith

theorem radial_estimate (e : PanelEdge) {r t : ℝ} (hr : r ∈ Set.Icc (-1:ℝ) 1)
    (ht : |t| ≤ 1) (he : 32768*r = center e + radius e*t) (n : ℕ) :
    let s := states e n
    energy r (delta r t s.current n) (delta r t s.after (n+1)) ≤ (s.speed:ℝ)^2 ∧
      |delta r t s.after (n+1)| ≤ s.error := by
  induction n with
  | zero =>
    obtain ⟨h₀,h₁⟩ := initial e hr he
    dsimp only
    rw [h₀,h₁]
    simp [energy,states]
  | succ n ih =>
    let s := states e n
    let d := 2*r*val s.after t - val s.current t - val (next e 0 s.current s.after) t
    have hd : |d| ≤ cost e s.after :=
      defect e _ _ (state_length e n).1 (state_length e n).2 ht he
    have hx := spread (abs_le.mpr hr) (Nat.cast_nonneg (α:=ℝ) s.speed) ih.1 ih.2 hd
    have h : delta r t (next e 0 s.current s.after) (n+2) =
        2*r*delta r t s.after (n+1) - delta r t s.current n + d := by
      unfold delta d
      rw [cosine_step r hr]
      ring
    rw [← h] at hx
    simpa only [states,advance,Nat.cast_add] using hx

theorem error_mono (e : PanelEdge) : Monotone fun i => (states e i).error := by
  apply monotone_nat_of_le_succ
  intro i
  simp [states,advance]

@[expose] def coefficients (e : PanelEdge) (j : ℕ) :=
  (states e (2*j)).current

theorem radial_power (e : PanelEdge) (ok : boundedRadial e = true)
    {r t : ℝ} (hr : r ∈ Set.Icc (-1:ℝ) 1) (ht : |t| ≤ 1)
    (he : 32768*r = center e + radius e*t) {j : ℕ} (hj : j < 130) :
    |cos (2*j*arccos r) - val (coefficients e j) t / 2^79| ≤ 2101268/2^79 := by
  have h : |delta r t (coefficients e j) (2*j)| ≤ 2101268 := by
    unfold coefficients
    generalize hx : 2*j = n
    cases n with
    | zero => rw [(initial e hr he).1];norm_num
    | succ n =>
      have hh := (radial_estimate e hr ht he n).2
      simp only [boundedRadial,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact hh.trans (by exact_mod_cast (error_mono e (show n ≤ 257 by omega)).trans ok.2)
  unfold delta at h
  push_cast at h
  rw [← mul_div_cancel_right₀ (cos _) (by positivity : (2:ℝ)^79 ≠ 0),
    ← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^79),mul_comm (cos _)]
  exact div_le_div_of_nonneg_right h (by positivity)

end
end Axis

end FormalChemResearch.PerdewSunFx.D128
