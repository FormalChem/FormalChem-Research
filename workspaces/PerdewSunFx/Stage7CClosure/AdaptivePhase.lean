import Stage7CClosure.AdaptiveYData
import Stage7CClosure.AdaptiveYukawa
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace Stage7C.Adaptive
open Signed Factored Full PerdewSunSchurPSD PerdewSunSchurPSD6
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {a b x k : ℕ} {t u : ℝ}

def projectedY (t : ℝ) (i j : ℕ) :=
  ∑ l : Fin blocksY.length,
    let B := block blocksY l.val
    let θ := (B.freq:ℝ)/8*Real.log t
    Real.cos θ * ((gramY false B i j:ℝ)/2^104) - Real.sin θ * ((gramY true B i j:ℝ)/2^104)

theorem proj_zero (t : ℝ) (j : YI) :
    projectedY t 0 j.val = ∑ i : Option YI, General.yf t i j := by
  unfold General.yf field Full.matrix
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_option]
  simp only [gramY,beq_self_eq_true,↓reduceIte,bandY.sumY',isum_fin,entry,Dyad.slot,
    Int.cast_add,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_div]
  ring

theorem proj_succ (t : ℝ) (i j : YI) :
    projectedY t (i.val+1) j.val = General.yf t (some i) j := by
  simp [projectedY,gramY,General.yf,field,Full.matrix,Dyad.slot,entry]

theorem entryY_has (h : phaseOK (center a b) a b = true)
    (ht : val a < t) (ht' : t ≤ val b) (i j : ℕ) (hi : i < 15) (hj : j < 14) :
    Has (entryY screening a b i j) (projectedY t i j) := by
  let m := center a b
  let r := (delta m a b).radius
  obtain ⟨hd,hm,_⟩ := delta_has h ht ht'
  have hz (l : Fin blocksY.length) :
      let B := block blocksY l.val
      let θ := (B.freq:ℝ)/8*Real.log t
      Has (rotated (screening l.val) m r l.val i j)
        (Real.cos θ * (gramY false B i j:ℝ) - Real.sin θ * (gramY true B i j:ℝ)) := by
    let B := block blocksY l.val
    let θ := (B.freq:ℝ)/8*Real.log t
    have hk : B.freq ≤ 89 := of_decide_eq_true (each_lt (f := fun b =>
      decide ((block blocksY b).freq ≤ 89)) (by decide +kernel : each (fun b =>
        decide ((block blocksY b).freq ≤ 89)) blocksY.length = true) l.isLt)
    have hv : |(-θ) - val m*B.freq| ≤ val (↑(r*B.freq:ℕ)) := by
      rw [show -θ-val m*B.freq = displacement m t*B.freq by unfold θ displacement; ring]
      exact (hd.scale B.freq).radius.trans (by
        simp only [Range.scale,Range.radius,Int.natAbs_mul,Int.natAbs_natCast,
          r,m]; exact div_le_div_of_nonneg_right (by exact_mod_cast
            (max_le (Nat.mul_le_mul_right _ (le_max_left _ _)) (Nat.mul_le_mul_right _ (le_max_right _ _)))) upos.le)
    obtain ⟨hc,hs⟩ := trig hm hk
    have he := hc.inflate ((Real.abs_cos_sub_cos_le _ _).trans hv)
    have hf := hs.inflate ((Real.abs_sin_sub_sin_le _ _).trans hv)
    rw [Real.cos_neg] at he
    rw [Real.sin_neg] at hf
    have H := each_lt (each_lt (each_lt screening_ok l.isLt) hi) hj
    simp only [Bool.and_eq_true,beq_iff_eq] at H
    simp only [rotated,H.1,H.2]
    simpa only [neg_mul,sub_eq_add_neg] using
      (weighted_has he (gramY false B i j)).add (weighted_has hf (gramY true B i j))
  have hh := (has_sum (F := fun l => rotated (screening l) m r l i j) hz).down
    (by decide : 0 < 2^104)
  simp only [Finset.sum_div,sub_div,mul_div_assoc,Nat.cast_pow,Nat.cast_ofNat] at hh
  exact hh

theorem ri_upper (i j : YI) (hu : 0 < u) (ht : 0 < t) (ht' : t ≤ val b) :
    Has (ratio b i.val j.val)
      (rateY j*t/(rateY i+rateY j*t)*General.quotient (rateY i) (rateY j*t) u) := by
  have ha : 0 < rateY i := certificate.y_pos i
  have hb : 0 < rateY j := certificate.y_pos j
  have hs : 0 < min (rateY i) (rateY j*t) := lt_min ha (by positivity)
  have hφ : 0 ≤ General.quotient (rateY i) (rateY j*t) u :=
    mul_nonneg (Real.exp_pos _).le (yukawaPhi_pos _).le
  have hφ' : General.quotient (rateY i) (rateY j*t) u ≤ 1 :=
    (mul_le_of_le_one_left (yukawaPhi_pos _).le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) hu.le))).trans
      (yukawaPhi_le_one (by positivity))
  have hv := ht.trans_le ht'
  refine ⟨by simp only [ratio,val,Int.cast_zero,zero_div]; positivity,?_⟩
  refine (mul_le_of_le_one_right (by positivity) hφ').trans ?_
  refine le_trans (b := rateY j*val b/(rateY i+rateY j*val b)) ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ht' (show 0 ≤ rateY i*rateY j by positivity)]
  have hy : 0 < (yN i.val:ℝ) := by unfold rateY at ha; exact (div_pos_iff_of_pos_right (by positivity)).mp ha
  have hd := upos
  have hc := Dyad.up_spec (yN j.val*b*unit) (yN i.val*unit+yN j.val*b) (by push_cast; positivity)
  change _ ≤ val (↑(Dyad.up (yN j.val*b*unit) (yN i.val*unit+yN j.val*b)))
  conv_rhs => rw [val]
  rw [div_le_div_iff₀ (by positivity) hd]
  generalize Dyad.up _ _ = m at hc ⊢
  simp only [rateY,val,Int.cast_natCast,Nat.cast_mul,Nat.cast_add] at hc ⊢
  field_simp
  linarith only [hc]

end Stage7C.Adaptive
