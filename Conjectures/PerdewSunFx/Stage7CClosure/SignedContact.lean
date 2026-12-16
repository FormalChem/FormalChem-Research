import Stage7CClosure.SignedGram
import Stage7CClosure.SignedDecay

noncomputable section
namespace Stage7C.Signed
open PerdewSunSchurPSD6
set_option maxHeartbeats 180000

theorem has_horner (F : ℕ → Range) (f : ℕ → ℝ) {x : ℝ} {z : Range}
    (hx : Has z x) (h : ∀ j, Has (F j) (f j)) (a n : ℕ) :
    Has (horner z F a n) (∑ j : Fin n, f (a + j.val) * x^j.val) := by
  induction n generalizing a with
  | zero => simpa [horner] using zero_has
  | succ n ih =>
    rw [Fin.sum_univ_succ,horner,Fin.val_zero, Nat.add_zero,pow_zero,mul_one]
    have e := (h a).add (hx.mul (ih (a+1)))
    rw [Finset.mul_sum] at e
    refine Eq.mp (congrArg (Has _) ?_) e
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ,pow_succ,show a + 1 + j.val = a + (j.val+1) by omega]
    ring

theorem gaussian_freq : ratesOK gaussian = true := by decide +kernel
theorem yukawa_freq : ratesOK yukawa = true := by decide +kernel

open PerdewSunSchurPSD.MellinInterval in
theorem pref_has (i : Fin 8) : Has (pPref i.val) (s6Pi32 (rateE i)) := by
  have hp : NHas (rat (pN i.val) (2^35)) (rateE i) := by
    simpa only [rateE,Nat.cast_pow,Nat.cast_ofNat] using
      rat_has (pN i.val) (show 0 < 2^35 by decide)
  have hw := hp.div (show NHas phasePi Real.pi from Reflect.pi_bound) (by decide +kernel)
  have h0 := div_nonneg (certificate.p_pos i).le Real.pi_pos.le
  change 0 ≤ rateE i / Real.pi at h0
  rw [s6Pi32,show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add_of_nonneg h0
    (by norm_num) (by norm_num),Real.rpow_one,← Real.sqrt_eq_rpow]
  exact fromN_has (hw.mul hw.sqrt)

open PerdewSunSchurPSD.MellinInterval in
theorem yuk_pref_has (i : Fin 14) : Has (yPref i.val) ((rateY i)^2/(4*Real.pi)) := by
  have hp : NHas (rat (yN i.val) (2^35)) (rateY i) := by
    simpa only [rateY,Nat.cast_pow,Nat.cast_ofNat] using
      rat_has (yN i.val) (show 0 < 2^35 by decide)
  have hw := (show NHas phasePi Real.pi from Reflect.pi_bound).scale 4
  rw [Nat.cast_ofNat] at hw
  exact fromN_has ((hp.pow 2).div hw (by decide +kernel))

variable {s : Span} {t u : ℝ} {U : Range}

theorem herm_le (h : s.check = true) (hl : val s.a < t) (hr : t ≤ val s.b) (hu : Has U u)
    (i : Fin 8) : radial t u i ≤ val (herm s U i.val).hi := by
  simp only [Span.check,Bool.and_eq_true] at h
  have hc (j : Fin 7) : combined gaussian (7*i.val+j.val) t ≤ val (s.top (7*i.val+j.val)) :=
    (coefficient_has gaussian_freq _ h.1.1 hl hr).2.trans
      (div_le_div_of_nonneg_right (Int.cast_le.mpr (of_decide_eq_true
        (each_lt h.1.2 (show 7*i.val+j.val < 56 by omega)))) upos.le)
  have hp : Has (pVal i.val) (rateE i) := by
    unfold pVal; refine Eq.mp (congrArg (Has _) ?_) (point_has _)
    norm_num [rateE,val,unit]
    ring
  have hx := hp.mul (hu.mul hu)
  rw [← sq] at hx
  let x := rateE i*u^2
  have hn : 0 ≤ x := mul_nonneg (certificate.p_pos i).le (sq_nonneg _)
  have hv := has_horner (fun j => point (s.top (7*i.val+j)))
    (fun j => val (s.top (7*i.val+j))) hx (fun _ => point_has _) 0 7
  simp only [Nat.zero_add] at hv
  have hd := hx.down (by decide : 0 < 4)
  rw [Nat.cast_ofNat] at hd
  have he := hd.decay (div_nonneg hn (by norm_num))
  have hs := (((((hv.mul (pref_has i)).mul he).mul he).mul he).mul he).2
  simp only [mul_assoc,← Real.exp_add] at hs
  change _ * (s6Pi32 _ * Real.exp (-(x/4) + -(x/4) + -(x/4) + -(x/4))) ≤ _ at hs
  rw [show -(x/4) + -(x/4) + -(x/4) + -(x/4) = -x by ring] at hs
  unfold radial; rw [mul_assoc]
  refine le_trans ?_ hs
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hc j) (pow_nonneg hn j.val))
    (mul_nonneg (s6Pi32_nonneg (certificate.p_pos i).le) (Real.exp_pos _).le)

theorem yuk_le (h : s.check = true) (hl : val s.a < t) (hr : t ≤ val s.b) (hu : Has U u)
    (hu0 : 0 ≤ u) (i : Fin 14) : screened t u i ≤ val (yuk s U i.val).hi := by
  simp only [Span.check,Bool.and_eq_true] at h
  have hc : combined yukawa i.val t ≤ val (s.top (56+i.val)) :=
    (coefficient_has yukawa_freq _ h.1.1 hl hr).2.trans
      (div_le_div_of_nonneg_right (Int.cast_le.mpr (of_decide_eq_true
        (each_lt h.2 i.isLt))) upos.le)
  have hy : Has (yVal i.val) (rateY i) := by
    unfold yVal; refine Eq.mp (congrArg (Has _) ?_) (point_has _)
    norm_num [rateY,val,unit]
    ring
  have he := (hy.mul hu).decay (mul_nonneg (certificate.y_pos i).le hu0)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (div_nonneg (sq_nonneg _) (by positivity : 0 ≤ 4*Real.pi))) (Real.exp_pos _).le).trans
    (((point_has _).mul (yuk_pref_has i)).mul he).2

theorem sum_hi (F : ℕ → Range) (n : ℕ) :
    val (sum F n).hi = ∑ i : Fin n, val (F i.val).hi := by
  induction n with
  | zero => simp [sum,val,point]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,sum]
    simp only [Fin.val_castSucc,← ih]
    simp only [Range.add,val,Int.cast_add,add_div,Fin.val_last]

theorem direct_le (h : s.check = true) (hl : val s.a < t) (hr : t ≤ val s.b) (hu : Has U u)
    (ht : 0 < t) (hu0 : 0 < u) :
    t*u*complexDirectCol certificate t u ≤ val (direct s U).hi := by
  rw [scaled_direct ht hu0]
  have e := point_has (sum (herm s U) 8).hi
  have y := point_has (sum (yuk s U) 14).hi
  have he : (∑ i, radial t u i) ≤ val (sum (herm s U) 8).hi := by
    rw [sum_hi]
    exact Finset.sum_le_sum fun i _ => herm_le h hl hr hu i
  have hy : (∑ i, screened t u i) ≤ val (sum (yuk s U) 14).hi := by
    rw [sum_hi]
    exact Finset.sum_le_sum fun i _ => yuk_le h hl hr hu hu0.le i
  exact (add_le_add (mul_le_mul_of_nonneg_left he hu0.le) hy).trans ((hu.mul e).add y).2

end Stage7C.Signed
