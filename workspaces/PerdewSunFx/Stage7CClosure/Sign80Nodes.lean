import Stage7CClosure.Sign80Charts
import Stage7CClosure.Sign80Smooth
import Stage7CClosure.PhaseLeaf
import Stage7CClosure.PhaseRestore
import Stage7CClosure.SignCover

noncomputable section
namespace Stage7C.Sign80.Packed
open Phase PerdewSunSchurPSD6
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 4096

def error (d : Data) := real80 (allowance d)

theorem fee_has {a U : Box} {t u : ℝ} (ht : Has a t) (hu : Has U u) (d : Data) :
    Has (fee a d.panel.prices U) (d.sample.hat t u) := by
  have h6 := ht.pow 6
  have e := ((ofRat_has d.yd).add (h6.mul (ofRat_has d.ys))).add
    (((ofRat_has d.sd).add ((ht.mul h6).mul (ofRat_has d.ss))).mul hu)
  have eq : d.sample.hat t u = ((d.yd:ℝ)+t^6*d.ys)+((d.sd:ℝ)+t*t^6*d.ss)*u := by
    unfold Sample.hat Data.sample
    dsimp only
    ring
  rw [eq]
  exact e

theorem nodes {a b : ℕ} {ds : List Data} {d : Data} (i j : Fin 17)
    (hd : d ∈ ds) (hv : ValidRow a b ds i.val)
    (hu : (radius d.lo:ℝ) < radius d.cell.hi) :
    let t := physNode (scale a) (scale b) i
    let u := physNode (radius d.lo) (radius d.cell.hi) j
    |complexScaledSmoothResidual certificate spec.alpha t u -
      d.sample.hat t u - grid d.sample.net i j| ≤ error d := by
  obtain ⟨p,w,hm,ha,hf,hb⟩ := hv
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at ha
  have ht : Time (argT a b i.val) (physNode (scale a) (scale b) i) := ⟨time_has a b i,ha⟩
  rw [Vector.restore_eq ht hm] at hf
  have hw : w.t = argT a b i.val := congrArg Row.t (verified_eq hf).1
  obtain ⟨hs,hc⟩ := Bool.and_eq_true_iff.mp (each_lt (List.all_eq_true.mp hb d hd) j.isLt)
  have h0 := le_trans (show (0:ℝ) ≤ radius d.lo by unfold radius; positivity)
    (physNode_mem_Icc hu j).1
  have hr := radial_has d.panel j
  have he := smooth_has ht (narrow_has hr) h0 hf hs
  have he' := fee_has (hw.symm ▸ ht.1 : Has w.t _) hr d
  have h := ((he.sub (narrow_has he')).add (narrow_has (collocate_has d.panel i j))).radius
  dsimp only
  rw [sub_eq_add_neg _ (grid _ _ _)]
  refine h.trans ?_
  rw [val80,error,real80,Int.cast_natCast]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.ble_eq.mp hc)) pos80.le

theorem noise (d : Data) :
    2 * Real.sqrt (∑ _ : Fin 17, ∑ _ : Fin 17, (error d)^2) = 34 * error d := by
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show ((17:ℕ):ℝ) * (((17:ℕ):ℝ) * (error d)^2) = (17*error d)^2 by push_cast; ring,
    Real.sqrt_sq (show 0 ≤ 17 * error d from mul_nonneg (by norm_num) (nn _))]
  ring

theorem allowance_le (d : Data) (h : d.cell.err ≤ d.cell.negTop) :
    34 * error d + (d.cell.err:ℝ)/2^100 ≤ (d.cell.negTop:ℝ)/2^100 := by
  have hp : (allowance d:ℝ) * (34*2^20) ≤ (d.cell.negTop:ℝ)-d.cell.err := by
    have hh := Nat.div_mul_le_self (d.cell.negTop-d.cell.err) (34*2^20)
    rw [← Nat.cast_sub h]
    exact_mod_cast hh
  unfold error real80 unit80
  push_cast
  linarith only [hp]

theorem side_mem {a b : ℕ} {ds : List Data} {is : List (ℕ × ℕ)} {d : Data}
    (hd : d ∈ ds) (hc : side a b ds is = true) :
    ∃ j k, prices a b d j k = true ∧ onNet d.panel = true ∧ d.cell.err ≤ d.cell.negTop := by
  induction ds generalizing is with
  | nil => simp at hd
  | cons x xs ih =>
    cases is with
    | nil => simp [side] at hc
    | cons i is =>
      rcases i with ⟨j,k⟩
      simp only [side,Bool.and_eq_true,Nat.ble_eq] at hc
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨j,k,hc.1.1.1,hc.1.1.2,hc.1.2⟩
      · exact ih hd hc.2

theorem price_le {a b m z : ℚ} {u : ℝ} {i : ℕ}
    (h : Factored.line a b m z (segments.drop i) = true)
    (hl : (a:ℝ) < u) (hr : u ≤ b) (hu : 0 < u) : (m:ℝ)*u + z ≤ profile u := by
  rw [profile,ite_eq_right hu.ne']
  exact (Factored.line_sound h hl hr).trans (Dyad.price_drop _ _ _)

end Stage7C.Sign80.Packed
