import Stage7CClosure.PhaseBounds

noncomputable section
namespace Stage7C.Phase
open PerdewSunSchurPSD6
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

theorem circle_has : Has circle Real.pi := by
  have h := Reflect.pi_bound
  norm_num [PerdewSunSchurPSD.MellinInterval.NHas,PerdewSunSchurPSD.MellinInterval.R,PerdewSunSchurPSD.MellinInterval.Q,
    Dyad.piLo,Reflect.upperPi] at h
  norm_num [Has,val,circle,unit]
  exact h

theorem rat_has (a : ℤ) {b : ℕ} (h : 0 < b) : Has (rat a b) ((a:ℝ)/b) := by
  have e : val (a*unit) = a := by simp [val,mul_div_cancel_right₀ _ upos.ne']
  exact e ▸ (point_has (a*unit)).down h

theorem gaussian_has (i : Fin 8) : Has (gaussianRate i.val) (rateE i) := by
  refine Eq.mp (congrArg (Has _) ?_) (point_has _)
  norm_num [val,unit,rateE]; ring

theorem screen_has (i : Fin 14) : Has (screenRate i.val) (rateY i) := by
  refine Eq.mp (congrArg (Has _) ?_) (point_has _)
  norm_num [val,unit,rateY]; ring

theorem root_eq (n : ℕ) : root n = n.sqrt := by
  unfold root
  dsimp only
  split
  · exact Nat.eq_sqrt.mpr (by assumption)
  · rfl

theorem val_nn (n : ℕ) : 0 ≤ val n := div_nonneg (by positivity) upos.le

theorem Has.toNat {a : Box} {x : ℝ} (h : Has a x) (hx : 0 ≤ x) :
    val a.lo.toNat ≤ x ∧ x ≤ val a.hi.toNat := by
  constructor
  · rcases le_total 0 a.lo with hl|hl
    · rw [Int.toNat_of_nonneg hl]; exact h.1
    · rw [Int.toNat_of_nonpos hl,Nat.cast_zero,val,Int.cast_zero,zero_div]; exact hx
  · exact h.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast Int.self_le_toNat _) upos.le)

theorem Has.sqrt {a : Box} {x : ℝ} (h : Has a x) (hx : 0 ≤ x) :
    Has (Phase.sqrt a) (Real.sqrt x) := by
  have hq := upos
  have he (n k : ℕ) : val k ^ 2 ≤ val n ↔ (k:ℝ)^2 ≤ (n:ℝ) * unit := by
    simp only [val,Int.cast_natCast]
    rw [div_pow,sq (unit:ℝ),div_le_div_iff₀ (mul_pos hq hq) hq,← mul_assoc (n:ℝ)]
    exact mul_le_mul_iff_of_pos_right hq
  have he' (n k : ℕ) : val n ≤ val k ^ 2 ↔ (n:ℝ) * unit ≤ (k:ℝ)^2 := by
    simp only [val,Int.cast_natCast]
    rw [div_pow,sq (unit:ℝ),div_le_div_iff₀ hq (mul_pos hq hq),← mul_assoc (n:ℝ)]
    exact mul_le_mul_iff_of_pos_right hq
  obtain ⟨hl,hr⟩ := h.toNat hx
  simp only [Has,Phase.sqrt,root_eq,← Int.natCast_succ]
  refine ⟨(Real.le_sqrt (val_nn _) hx).mpr (le_trans ?_ hl),
    Real.sqrt_le_iff.mpr ⟨val_nn _,hr.trans ?_⟩⟩
  · rw [he]; exact_mod_cast Nat.sqrt_le' (a.lo.toNat*unit)
  · rw [he']; exact_mod_cast (Nat.lt_succ_sqrt' (a.hi.toNat*unit)).le

theorem pref_has {a : Box} {x : ℝ} (h : Has a x) (hx : 0 ≤ x) :
    Has (pref a) (s6Pi32 x) := by
  have g := h.div circle_has (by decide +kernel)
  have hp := div_nonneg hx Real.pi_pos.le
  rw [s6Pi32,show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add_of_nonneg hp
    (by norm_num) (by norm_num),Real.rpow_one,← Real.sqrt_eq_rpow]
  exact g.mul (g.sqrt hp)

theorem log_unit {r : Box} {x : ℝ} (h : Has r x) (hl : 1 ≤ x) (hr : x ≤ 2)
    (hd : 0 < (r.add one).lo) : Has (logUnit r) (Real.log x) := by
  let z := (x-1)/(x+1)
  have hx : 0 < x+1 := by linarith
  have hz : 0 ≤ z := div_nonneg (by linarith) hx.le
  have hz' : z ≤ 1/3 := (div_le_iff₀ hx).mpr (by linarith)
  have h1 : z < 1 := by linarith
  let q := div (r.sub one) (r.add one)
  have hv : Has q z := (h.sub one_has).div (h.add one_has) hd
  have hs : Has (oddSum q) (∑ i ∈ Finset.range 44, z^(2*i+1)/(2*i+1:ℝ)) := by
    rw [Finset.sum_range]
    apply sum_has
    intro i
    simpa only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
      (hv.pow (2*i.val+1)).down (Nat.succ_pos (2*i.val))
  have hu : (1+z)/(1-z) = x := by
    rw [div_eq_iff (by linarith : 1-z ≠ 0)]; unfold z; field_simp; ring
  have hlb := Real.sum_range_le_log_div hz h1 44
  have hub := Real.log_div_le_sum_range_add hz h1 44
  rw [hu] at hlb hub
  have hden : 1/2 ≤ 1-z^2 := by nlinarith
  have htail : z^89/(1-z^2) ≤ 2*z^89 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-z^2)]
    linarith only [mul_le_mul_of_nonneg_right hden (pow_nonneg hz 89)]
  have hsub : Has ⟨(oddSum q).lo,(oddSum q).hi+2*(powers q 89).hi⟩ (1/2*Real.log x) := by
    refine ⟨hs.1.trans hlb,hub.trans ?_⟩
    have hh := add_le_add hs.2 (htail.trans (mul_le_mul_of_nonneg_left (hv.pow 89).2 (by norm_num)))
    simpa only [val,Int.cast_add,Int.cast_mul,Int.cast_ofNat,add_div,mul_div_assoc] using hh
  simpa only [logUnit,q,Nat.cast_ofNat,show (1:ℝ)/2*Real.log x*2 = Real.log x by ring] using hsub.scale 2

theorem nlog_has {k : ℕ} (hk : 0 < k) (hu : k ≤ unit) :
    Has (nlog k) (-Real.log (val k)) := by
  let n := k.log2
  have hlo : 2^n ≤ k := Nat.log2_self_le hk.ne'
  have hhi : k < 2^(n+1) := Nat.lt_log2_self
  have hn : n ≤ 256 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hlo.trans hu)
  have hp : (0:ℝ) < ↑(2^n:ℕ) := by positivity
  have h₁ : (1:ℝ) ≤ k / (↑(2^n:ℕ):ℝ) := by
    rw [le_div_iff₀ hp,one_mul]; exact_mod_cast hlo
  have h₂ : (k:ℝ) / (↑(2^n:ℕ):ℝ) ≤ 2 := by
    rw [div_le_iff₀ hp]
    rw [pow_succ,mul_comm] at hhi
    exact_mod_cast hhi.le
  have hr := rat_has k (by positivity : 0 < 2^n)
  rw [Int.cast_natCast] at hr
  have h := log_unit hr h₁ h₂ (by
    simp only [rat,point,Signed.point,Signed.Range.down,Signed.Range.add,one]
    have h0 : (0:ℤ) < unit := by decide
    exact add_pos_of_nonneg_of_pos (Int.ediv_nonneg (by positivity) (by positivity)) h0)
  have two : Has (point (2*unit)) 2 := by
    simpa [val,mul_div_cancel_right₀ _ upos.ne'] using point_has (2*unit)
  have e := ((log_unit two (by norm_num) le_rfl (by decide +kernel)).scale (256-n)).sub h
  have eq : Real.log 2 * ((256-n:ℕ):ℝ) - Real.log (k / (↑(2^n:ℕ):ℝ)) = -Real.log (val k) := by
    rw [val,unit_eq,Int.cast_natCast,Nat.cast_sub hn,Nat.cast_pow,Nat.cast_ofNat,
      Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
      Real.log_pow,Real.log_pow]
    push_cast
    ring
  rw [eq] at e
  exact e

theorem log_has {a : Box} {x : ℝ} (h : Has a x) (hl : 0 < a.lo) (hr : a.hi ≤ unit) :
    Has (logBox a) (-Real.log x) := by
  have hp : 0 < val a.lo := div_pos (by exact_mod_cast hl) upos
  have hq := hp.trans_le h.1
  have hle : a.lo ≤ a.hi := by
    have hle := h.1.trans h.2
    rw [val,val,div_le_div_iff_of_pos_right upos] at hle
    exact_mod_cast hle
  have hc := nlog_has (k := a.hi.toNat) (by omega) (by omega)
  have hd := nlog_has (k := a.lo.toNat) (by omega) (by omega)
  rw [Int.toNat_of_nonneg (hl.le.trans hle)] at hc
  rw [Int.toNat_of_nonneg hl.le] at hd
  exact ⟨hc.1.trans (neg_le_neg (Real.log_le_log hq h.2)),
    (neg_le_neg (Real.log_le_log hp h.1)).trans hd.2⟩

end Stage7C.Phase
