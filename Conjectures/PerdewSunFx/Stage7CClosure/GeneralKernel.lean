import Stage7CClosure.GeneralGrid
import Stage7CClosure.GeneralHermite
import Stage7CClosure.GeneralYukawa
import Stage7CClosure.FullSignedSeparable
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace Stage7C.General
open Signed Factored PerdewSunSchurPSD6
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {w : Table} {s : Window w} {a b c d h g idx : ℕ} {t u : ℝ}

theorem wave_has (hw : w.ok = true) (hs : safe w a b = true)
    (ht : val a ≤ t) (ht' : t ≤ val b) {f : Family} (hf : ratesOK f = true) (i : ℕ) :
    Has (waveRange w a b f i) (combined f i t) := by
  obtain ⟨hx,hd⟩ := safe_delta hs ht ht'
  obtain ⟨v,hv,e⟩ := approximation hw hd hf i
  have hp := (eval_models (f := v) (F := term f w.m w.r w.rows.length i)
    (constant (δ := 0) hx) 0 w.rows.length (fun j _ hj => hv j (by simpa using hj))).base
  have eq (l n : ℕ) : (evalJ (constJ (delta w.m a b))
      (term f w.m w.r w.rows.length i) l n).base =
      horner (delta w.m a b) (term f w.m w.r w.rows.length i) l n := by
    induction n generalizing l with
    | zero => rfl
    | succ n ih => simp only [evalJ,Jet.add,Jet.mul,ih,horner]; rfl
  rw [e]
  simpa only [waveRange,series,eq,Nat.zero_add] using hp

theorem wave_bound (x y : ℤ) (ha : y*1000 ≤ x*(if x < 0 then 12568 else 12564)) :
    val y ≤ val x * (4*Real.pi) := by
  rw [val,val,div_mul_eq_mul_div,div_le_div_iff_of_pos_right upos]
  split at ha
  · rename_i hx
    have hp : (x:ℝ) ≤ 0 := Int.cast_nonpos.mpr hx.le
    have hh := (Int.cast_le (R := ℝ)).mpr ha
    push_cast at hh
    linarith only [hh,mul_le_mul_of_nonpos_left (show Real.pi ≤ 3142/1000 by
      linarith only [Real.pi_lt_d4]) hp]
  · rename_i hx
    have hp : 0 ≤ (x:ℝ) := by exact_mod_cast (not_lt.mp hx)
    have hh := (Int.cast_le (R := ℝ)).mpr ha
    push_cast at hh
    linarith only [hh,mul_le_mul_of_nonneg_left (show 3141/1000 ≤ Real.pi by
      linarith only [Real.pi_gt_d4]) hp]

theorem amplitude_le (hw : w.ok = true) (ht : val s.a < t) (ht' : t ≤ val s.b) (i : Fin 15) :
    Full.cumulative t i.val / (4*Real.pi) ≤ val (amp s.word i.val) := by
  have h := s.checked
  rw [checkWave,Bool.and_eq_true] at h
  have hh := (((wave_has hw h.1 ht.le ht' (f := Full.high) yukawa_freq i.val).scale (2^64)).add
    (wave_has hw h.1 ht.le ht' (f := Full.low) yukawa_freq i.val)).down (by decide : 0 < 2^58)
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hh
  have hy : Full.cumulative t i.val ≤ val (waveY w s.a s.b i.val).hi := hh.2
  have ha := of_decide_eq_true (each_lt h.2 i.isLt)
  rw [div_le_iff₀ (by positivity)]
  refine hy.trans ?_
  exact wave_bound _ _ ha

def envelope (word : ℕ) (u : ℝ) :=
  ∑ i : Fin 15, (Full.edge u (i.val+1)-Full.edge u i.val)*val (amp word i.val)

theorem y_has (word : ℕ) (hu : 0 < u) (hc : Dyad.pos c ≤ u) (hd : u ≤ Dyad.pos d) :
    Has (yPrice c d word) (envelope word u) := by
  have hh := has_sum (n := 15) (F := fun i =>
      Signed.weighted ((Full.yEdge c d (i+1)).sub (Full.yEdge c d i)) (amp word i))
    (fun i => weighted_has ((Full.edge_has hc hd hu.le (i.val+1)).sub (Full.edge_has hc hd hu.le i.val))
      (amp word i.val))
  have hs := hh.down (Nat.cast_pos.mp upos)
  refine Eq.mp (congrArg (Has _) ?_) hs
  rw [Finset.sum_div]
  simp only [envelope,val,mul_div_assoc]

theorem lift_le (hg : (liftE b).hi ≤ (↑(g*unit:ℕ):ℤ)) (ht : 0 < t) (ht' : t ≤ val b) :
    79600 + 541000000*t + loss t ≤ g := by
  have hb := point_has (↑b)
  have hs := (hb.mul hb).scale 20000
  have he := (((point_has (↑(79600*unit:ℕ))).add (hb.scale 541000000)).add
    (hs.scale 400000000)).add ((hs.mul hs).scale 24000000000)
  have hh : val (liftE b).hi ≤ g := by
    refine (div_le_div_of_nonneg_right (Int.cast_le.mpr hg) upos.le).trans_eq ?_
    rw [Int.cast_natCast,Nat.cast_mul,mul_div_cancel_right₀ _ upos.ne']
  have h0 : val (↑(79600*unit:ℕ)) = 79600 := by
    rw [val,Int.cast_natCast,Nat.cast_mul,mul_div_cancel_right₀ _ upos.ne',Nat.cast_ofNat]
  have hh' := he.2.trans hh
  rw [h0] at hh'
  simp only [Nat.cast_ofNat] at hh'
  have h₁ : shift t ≤ shift (val b) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le ht' 2) (by norm_num)
  have hs0 : 0 ≤ shift t := by unfold shift; positivity
  have h₂ := pow_le_pow_left₀ hs0 h₁ 2
  unfold loss
  unfold shift at h₁ h₂ ⊢
  linarith only [hh',ht',h₁,h₂]

theorem scaled_le (hs : scaledPrice a b c d h idx = true) (ht : val a < t) (ht' : t ≤ val b)
    (hc : Dyad.pos c < u) (hd : u ≤ Dyad.pos d) : (h:ℝ)/2^96 ≤ profile (t*u) := by
  simp only [scaledPrice,Bool.or_eq_true,beq_iff_eq] at hs
  rcases hs with rfl|hs
  · simpa only [Nat.cast_zero,zero_div] using profile_nonneg (t*u)
  have hn (x : ℕ) : 0 ≤ val x := div_nonneg (by positivity) upos.le
  have hu := lt_of_le_of_lt (by unfold Dyad.pos; positivity : 0 ≤ Dyad.pos c) hc
  have ht0 := (hn a).trans_lt ht
  have e (x y : ℕ) : (((x:ℚ)*y/2^145:ℚ):ℝ) = val x * Dyad.pos y := by
    norm_num [val,unit,Dyad.pos]; ring
  have hl := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ht hc.le (hn a) hu
  have hr := mul_le_mul ht' hd hu.le (ht0.le.trans ht')
  have h1 := Factored.line_sound (u := t*u) hs (by rw [e]; exact hl) (by rw [e]; exact hr)
  rw [profile,ite_eq_right (mul_pos ht0 hu).ne']
  refine le_trans ?_ (h1.trans (Dyad.price_drop _ _ _))
  simp

theorem fee_le (hw : w.ok = true) (hg : (liftE s.b).hi ≤ (↑(g*unit:ℕ):ℤ))
    (ht : val s.a < t) (ht' : t ≤ val s.b)
    (hc : Dyad.pos c < u) (hd : u ≤ Dyad.pos d) (hp : (h:ℝ)/2^96 ≤ profile (t*u)) :
    t*u*complexNonDirectKernel certificate t u - t^4*profile (t*u)/2 ≤
      val (fee s.a s.b c d h s.word g) := by
  have ht0 : 0 < t := lt_of_le_of_lt (div_nonneg (by positivity) upos.le) ht
  have hu := lt_of_le_of_lt (by unfold Dyad.pos; positivity : 0 ≤ Dyad.pos c) hc
  have hm : (∑ i : Option Full.YI, Full.shape u i * (Full.yCoeff t i / (4*Real.pi))) ≤
      envelope s.word u := by
    rw [Full.abel]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (amplitude_le hw ht ht' i)
        (sub_nonneg.mpr (Full.edge_mono hu.le i))
  have hT : Has ⟨s.a,s.b⟩ t := ⟨ht.le,ht'⟩
  have hD : Has (point (↑(d*2^111:ℕ) : ℤ)) (Dyad.pos d) := by rw [radius_val]; exact point_has _
  have hh : Has (point (↑(h*2^31:ℕ) : ℤ)) ((h:ℝ)/2^96/2) := by
    refine Eq.mp (congrArg (Has _) ?_) (point_has _)
    norm_num [val,unit]; ring
  have hj := hT.mul hT
  refine le_trans ?_ (hj.mul (((y_has s.word hu hc.le hd).add ((hT.mul hD).scale g)).sub
    (hj.mul hh))).2
  rw [complexNonDirectKernel,mul_comm t u,mul_assoc u t,mul_add t,mul_add u]
  rw [mul_comm t u] at hp
  refine (sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left (e_le_all ht0 u) hu.le)
    (y_le_all ht0 hu)) (le_refl _)).trans ?_
  linarith only [
    mul_le_mul_of_nonneg_right hm (sq_nonneg t),
    mul_le_mul_of_nonneg_right (lift_le hg ht0 ht') (show 0 ≤ u*t^3 by positivity),
    mul_le_mul_of_nonneg_right hd (show 0 ≤ (g:ℝ)*t^3 by positivity),
    mul_le_mul_of_nonneg_left hp (show 0 ≤ t^4 by positivity)]

end Stage7C.General
