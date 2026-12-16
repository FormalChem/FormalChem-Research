import Stage7CClosure.AdaptiveGrid
import Stage7CClosure.AdaptiveControl

noncomputable section
namespace Stage7C.Adaptive
open Signed Factored PerdewSunSchurPSD6 General
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

variable {w : Table} {s : Adaptive.Window w} {a b c d : ℕ} {t u : ℝ}

theorem wave_bound (x y : ℤ) (ha : y*10^12 ≤ x*(if x < 0 then 12566370614360 else 12566370614359)) :
    val y ≤ val x * (4*Real.pi) := by
  rw [val,val,div_mul_eq_mul_div,div_le_div_iff_of_pos_right upos]
  split at ha
  · rename_i hx
    have hp : (x:ℝ) ≤ 0 := Int.cast_nonpos.mpr hx.le
    have hh := (Int.cast_le (R := ℝ)).mpr ha
    push_cast at hh
    linarith only [hh,mul_le_mul_of_nonpos_left (show Real.pi ≤ 12566370614360/(4*10^12) by
      linarith only [Real.pi_lt_d20]) hp]
  · rename_i hx
    have hp : 0 ≤ (x:ℝ) := by exact_mod_cast (not_lt.mp hx)
    have hh := (Int.cast_le (R := ℝ)).mpr ha
    push_cast at hh
    linarith only [hh,mul_le_mul_of_nonneg_left (show 12566370614359/(4*10^12) ≤ Real.pi by
      linarith only [Real.pi_gt_d20]) hp]

theorem amplitude_le (hw : w.ok = true) (ht : val s.a < t) (ht' : t ≤ val s.b) (i : Fin 15) :
    Full.cumulative t i.val / (4*Real.pi) ≤ val (amp s.word i.val) := by
  have h := s.checked
  rw [Adaptive.checkWave,Bool.and_eq_true] at h
  have hh := (((wave_has hw h.1 ht.le ht' (f := Full.high) yukawa_freq i.val).scale (2^64)).add
    (wave_has hw h.1 ht.le ht' (f := Full.low) yukawa_freq i.val)).down (by decide : 0 < 2^58)
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hh
  have hy : Full.cumulative t i.val ≤ val (waveY w s.a s.b i.val).hi := hh.2
  have ha := of_decide_eq_true (each_lt h.2 i.isLt)
  rw [div_le_iff₀ (by positivity)]
  refine hy.trans ?_
  exact wave_bound _ _ ha

theorem negative_unit : Has (point (-(unit:ℤ))) (-1) := by
  simpa only [point,Range.neg] using unit_has.neg

theorem edge_model {U : Jet} {v : ℝ} (h : Models (u-v) U v u) (hv : 0 ≤ v)
    (hu : 0 ≤ u) (i : ℕ) :
    Models (u-v) (endEdge U i) (Full.edge v i) (Full.edge u i) := by
  cases i with
  | zero => exact constant zero_has
  | succ i =>
    by_cases hi : i < 14
    · let j : Full.YI := ⟨i,hi⟩
      have hy : Has (yVal i) (rateY j) := by
        unfold yVal; refine Eq.mp (congrArg (Has _) ?_) (point_has _)
        norm_num [j,rateY,val,unit]; ring
      have hr : 0 < rateY j := certificate.y_pos j
      have hh := (h.times hy).decay (by positivity) (by positivity)
      have H := (constant (δ := u-v) unit_has).add (hh.times negative_unit)
      simp only [endEdge,Full.edge,dite_eq_left hi,ite_eq_left hi,Full.shape]
      simpa only [mul_neg_one,← sub_eq_add_neg,mul_comm v (rateY j),mul_comm u (rateY j),
        neg_mul,j,one] using H
    · simp only [endEdge,Full.edge,hi,↓reduceIte]
      exact constant unit_has

theorem upper_has (word : ℕ) (hu : 0 < u) (hc : Dyad.pos c < u) (hd : u ≤ Dyad.pos d) :
    Has (upperY c d word) (General.envelope word u) := by
  rw [upperY]
  split
  · have h := argU_has hc hd true
    let U := argU c d true
    let v := Dyad.pos d
    have hh (i : ℕ) : Models (u-v) (endEdge U i) (Full.edge v i) (Full.edge u i) :=
      edge_model h.1 h.2 hu.le i
    have hm := sum_models (n := 15) (F := fun i => ((endEdge U (i+1)).add
      ((endEdge U i).times (point (-(unit:Int))))).times (point (General.amp word i)))
      (fun i : Fin 15 => ((hh (i.val+1)).add ((hh i.val).times negative_unit)).times
        (point_has (amp word i.val)))
    simpa only [mul_neg_one,← sub_eq_add_neg,General.envelope] using hm.value (h.1.full.sub h.1.base)
  · exact General.y_has word hu hc.le hd

end Stage7C.Adaptive
