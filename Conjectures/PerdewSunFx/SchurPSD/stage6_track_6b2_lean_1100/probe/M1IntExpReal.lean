import PerdewSunSchurPSD6Cert.M1IntExp
import PerdewSunSchurPSD6Cert.M1IntWitness
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PerdewSunSchurPSD6Cert.M1IntExp

theorem scale_pos : (0:ℝ) < scale := by norm_num [scale]
theorem factor_pos : (0:ℝ) < factor := by norm_num [factor]

theorem down_le (a b : ℕ) (hb : 0 < b) : ((a/b : ℕ):ℝ) ≤ a/(b:ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb : (0:ℝ)<b)]
  exact_mod_cast Nat.div_mul_le_self a b

theorem le_up (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ up a b := by
  rw [div_le_iff₀ (by exact_mod_cast hb : (0:ℝ)<b),mul_comm]
  have h : a ≤ b*up a b := by
    unfold up
    have := Nat.div_add_mod (a+b-1) b
    have := Nat.mod_lt (a+b-1) hb
    omega
  exact_mod_cast h

def readQ (a : ℕ) : ℝ := a/(scale:ℝ)

theorem read_mono {a b : ℕ} (h : a ≤ b) : readQ a ≤ readQ b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le

theorem lower_pow (a n : ℕ) : readQ (sqLo a n) ≤ (readQ a)^(2^n) := by
  induction n with
  | zero => simp [sqLo]
  | succ n ih =>
    rw [sqLo,pow_succ 2,pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) scale_pos.le) ih 2)
    unfold readQ
    refine (div_le_div_of_nonneg_right (down_le _ scale (by decide)) scale_pos.le).trans_eq ?_
    rw [Nat.cast_mul]
    ring

theorem upper_pow (a n : ℕ) : (readQ a)^(2^n) ≤ readQ (sqHi a n) := by
  induction n with
  | zero => simp [sqHi]
  | succ n ih =>
    rw [sqHi,pow_succ 2,pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg (div_nonneg (Nat.cast_nonneg _) scale_pos.le) _) ih 2).trans ?_
    unfold readQ
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_up _ scale (by decide)) scale_pos.le)
    rw [Nat.cast_mul]
    exact le_of_eq (by ring)

theorem initial_bounds (k : ℕ) (hk : k ≤ factor*scale) :
    readQ (scale-up k factor) ≤ Real.exp (-(readQ k/factor)) ∧
    Real.exp (-(readQ k/factor)) ≤ readQ (scale-k/factor+up (k*k) (scale*factor*factor)) := by
  have hs := scale_pos
  have hf := factor_pos
  have hn := div_nonneg (div_nonneg (Nat.cast_nonneg k) hs.le) hf.le
  have h := HermiteTaylor.exp_step hn
  have h₁ : up k factor ≤ scale := by
    unfold up
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < factor),Nat.succ_mul, Nat.mul_comm scale]
    have : 0 < factor := by decide
    omega
  have h₂ : k/factor ≤ scale := Nat.div_le_of_le_mul hk
  constructor
  · refine le_trans ?_ h.1
    unfold readQ
    rw [Nat.cast_sub h₁]
    have ha := le_up k factor (by decide)
    field_simp at ha ⊢
    linarith
  · refine h.2.trans ?_
    have ha := down_le k factor (by decide)
    have hb := le_up (k*k) (scale*factor*factor) (by decide)
    unfold readQ
    rw [Nat.cast_add,Nat.cast_sub h₂]
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at hb
    field_simp at ha hb ⊢
    linarith only [hb,mul_le_mul_of_nonneg_right ha (mul_nonneg hs.le hf.le)]

theorem exp_bounds (k : ℕ) (hk : k ≤ factor*scale) :
    readQ (lower k) ≤ Real.exp (-readQ k) ∧ Real.exp (-readQ k) ≤ readQ (upper k) := by
  obtain ⟨hl,hh⟩ := initial_bounds k hk
  have he : Real.exp (-(readQ k/factor))^(2^steps) = Real.exp (-readQ k) := by
    rw [← Real.exp_nat_mul,show (2:ℕ)^steps=factor from rfl]
    congr 1
    have := factor_pos
    field_simp
  rw [← he]
  exact ⟨(lower_pow _ _).trans (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _)
    scale_pos.le) hl _), (pow_le_pow_left₀ (Real.exp_pos _).le hh _).trans (upper_pow _ _)⟩

theorem anchor_sound (a : Anchor) (h : a.check = true) :
    readQ a.lo ≤ Real.exp (-(a.num/(a.den:ℝ))) ∧
    Real.exp (-(a.num/(a.den:ℝ))) ≤ readQ a.hi := by
  simp only [Anchor.check,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at h
  obtain ⟨⟨⟨hden,hcap⟩,hl⟩,hh⟩ := h
  have hs := scale_pos
  have hd : (0:ℝ)<a.den := by exact_mod_cast hden
  have hb : readQ (scale*a.num/a.den) ≤ a.num/(a.den:ℝ) := by
    unfold readQ
    refine (div_le_div_of_nonneg_right (down_le _ _ hden) hs.le).trans_eq ?_
    rw [Nat.cast_mul]
    field_simp
  have ht : a.num/(a.den:ℝ) ≤ readQ (up (scale*a.num) a.den) := by
    unfold readQ
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_up _ _ hden) hs.le)
    rw [Nat.cast_mul]
    exact le_of_eq (by field_simp)
  have hle : scale*a.num/a.den ≤ up (scale*a.num) a.den := by
    exact_mod_cast (down_le (scale*a.num) _ hden).trans (le_up _ _ hden)
  exact ⟨(read_mono hl).trans ((exp_bounds _ hcap).1.trans
      (Real.exp_le_exp.mpr (neg_le_neg ht))),
    (Real.exp_le_exp.mpr (neg_le_neg hb)).trans
      ((exp_bounds _ (hle.trans hcap)).2.trans (read_mono hh))⟩

end PerdewSunSchurPSD6Cert.M1IntExp
