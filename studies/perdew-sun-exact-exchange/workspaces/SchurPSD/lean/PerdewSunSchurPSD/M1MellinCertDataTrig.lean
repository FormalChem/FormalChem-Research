import PerdewSunSchurPSD.M1MellinCertDataExp

set_option autoImplicit false
namespace PerdewSunSchurPSD.MellinInterval
open Finset

variable {a : NBox} {x : ℝ}

def oddSum (a : NBox) : ℕ → NBox
  | 0 => point 0
  | n+1 => (oddSum a n).add ((a.pow (2*n+1)).divNat (2*n+1))

theorem NHas.oddSum (h : NHas a x) (n : ℕ) :
    NHas (oddSum a n) (∑ i ∈ range n, x^(2*i+1) / (2*i+1 : ℝ)) := by
  induction n with
  | zero => rw [sum_range_zero]; exact zero_has
  | succ n ih =>
    rw [sum_range_succ, MellinInterval.oddSum]
    apply ih.add
    simpa only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
      (h.pow (2*n+1)).divNat (Nat.succ_pos (2*n))

def logUnit (a : NBox) (n : ℕ) : NBox :=
  let z := (a.sub (whole 1)).div (a.add (whole 1))
  let s := oddSum z n
  let e := (z.pow (2*n+1)).scale 2
  (NBox.mk s.lo (s.hi+e.hi)).scale 2

theorem NHas.logUnit (h : NHas a x) (hl : 1 ≤ x) (hr : x ≤ 2) (n : ℕ) :
    NHas (logUnit a n) (Real.log x) := by
  let z := (x-1)/(x+1)
  have hx : 0 < x+1 := by linarith
  have hz : 0 ≤ z := div_nonneg (by linarith) hx.le
  have hz' : z ≤ 1/3 := (div_le_iff₀ hx).mpr (by linarith)
  have h1 : z < 1 := by linarith
  have hd : 0 < (a.add (whole 1)).lo := by
    simp only [NBox.add,whole,point,one_mul]
    exact Nat.add_pos_right _ Qpos
  have hv := ((h.sub_of_le one_has hl).div (h.add one_has) hd)
  have hs := hv.oddSum n
  have he := (hv.pow (2*n+1)).scale 2
  have hu : (1+z)/(1-z) = x := by
    rw [div_eq_iff (by linarith : 1-z ≠ 0)]
    dsimp [z]; field_simp; ring
  have hlb := Real.sum_range_le_log_div hz h1 n
  have hub := Real.log_div_le_sum_range_add hz h1 n
  rw [hu] at hlb hub
  have hden : 1/2 ≤ 1-z^2 := by nlinarith
  have htail : z^(2*n+1)/(1-z^2) ≤ 2*z^(2*n+1) := by
    rw [div_le_iff₀ (by linarith : 0 < 1-z^2)]
    nlinarith [mul_le_mul_of_nonneg_right hden (pow_nonneg hz (2*n+1))]
  let v := (a.sub (whole 1)).div (a.add (whole 1))
  let s := MellinInterval.oddSum v n
  let e := (v.pow (2*n+1)).scale 2
  have hd' : NHas ⟨s.lo,s.hi+e.hi⟩ (1/2*Real.log x) := by
    refine ⟨hs.1.trans hlb, ?_⟩
    rw [R_add]
    apply hub.trans
    exact add_le_add hs.2 (htail.trans (by norm_num at he; exact he.2))
  have := hd'.scale 2
  rw [Nat.cast_ofNat,show 2*(1/2*Real.log x) = Real.log x by ring] at this
  exact this

def negLogPoint (k : ℕ) : NBox :=
  let n := k.log2
  ((logUnit (whole 2) 44).scale (160-n)).sub (logUnit (rat k (2^n)) 44)

theorem negLogPoint_has (k : ℕ) (hk : 0 < k) (hQ : k ≤ Q) :
    NHas (negLogPoint k) (-Real.log (R k)) := by
  let n := k.log2
  have hlo : 2^n ≤ k := Nat.log2_self_le hk.ne'
  have hhi : k < 2^(n+1) := Nat.lt_log2_self
  have hn : n ≤ 160 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact hlo.trans hQ
  have hp : (0:ℝ) < ↑(2^n:ℕ) := by positivity
  have h₁ : (1:ℝ) ≤ k / (↑(2^n:ℕ):ℝ) := by
    rw [le_div_iff₀ hp,one_mul]; exact_mod_cast hlo
  have h₂ : (k:ℝ) / (↑(2^n:ℕ):ℝ) ≤ 2 := by
    rw [div_le_iff₀ hp]
    rw [pow_succ,mul_comm] at hhi
    exact_mod_cast hhi.le
  have h := (rat_has k (show 0 < 2^n by positivity)).logUnit h₁ h₂ 44
  have two : NHas (whole 2) 2 := by simpa using whole_has 2
  have hsub := ((two.logUnit (by norm_num) le_rfl 44).scale (160-n)).sub h
  have eq : ((160-n:ℕ):ℝ)*Real.log 2 - Real.log (k / (↑(2^n:ℕ):ℝ)) = -Real.log (R k) := by
    unfold R Q
    rw [Nat.cast_sub hn, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    norm_num; ring
  have hle : R k ≤ 1 := by simpa [R, QRpos.ne'] using R_le hQ
  rw [eq,max_eq_left (neg_nonneg.mpr (Real.log_nonpos (R_nonneg k) hle))] at hsub
  exact hsub

def NBox.negLog (a : NBox) : NBox := ⟨(negLogPoint a.hi).lo, (negLogPoint a.lo).hi⟩

theorem NHas.negLog (h : NHas a x) (ha : 0 < a.lo) (hb : a.hi ≤ Q) :
    NHas a.negLog (-Real.log x) := by
  have hl : a.lo ≤ a.hi := by
    have he := h.1.trans h.2
    unfold R at he
    exact_mod_cast (div_le_div_iff_of_pos_right QRpos).mp he
  exact ⟨(negLogPoint_has _ (ha.trans_le hl) hb).1.trans
    (neg_le_neg (Real.log_le_log (h.pos ha) h.2)),
    (neg_le_neg (Real.log_le_log (R_pos ha) h.1)).trans (negLogPoint_has _ ha (hl.trans hb)).2⟩

def doubleCos (a : SBox) : ℕ → SBox
  | 0 => a
  | n+1 =>
    let v := doubleCos a n
    (((v.mul v).mulN (whole 2)).sub (whole 1).signed).norm

theorem doubleCos_has {b : SBox} (h : SHas b (Real.cos x)) (n : ℕ) :
    SHas (doubleCos b n) (Real.cos (2^n*x)) := by
  induction n with
  | zero => rw [pow_zero,one_mul]; exact h
  | succ n ih =>
    rw [pow_succ',mul_assoc,Real.cos_two_mul,sq,mul_comm (2:ℝ)]
    have two : NHas (whole 2) 2 := by simpa using whole_has 2
    exact (((ih.mul ih).mulN two).sub one_has.signed).norm

def NBox.cos (a : NBox) : SBox :=
  let v := a.divNat (2^40)
  let s := (whole 1).signed.sub ((v.pow 2).divNat 2).signed
  let e := (v.pow 4).mul (rat 5 96)
  doubleCos (s.inflate e).norm 40

theorem NHas.cos (h : NHas a x) (hx : x ≤ 2^40) : SHas a.cos (Real.cos x) := by
  have hv := h.divNat (show 0 < 2^40 by decide)
  have hw : x / (↑(2^40:ℕ):ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity),one_mul]; exact_mod_cast hx
  have hc := Real.cos_bound (x := x / (↑(2^40:ℕ):ℝ)) (by rwa [abs_of_nonneg hv.nonneg])
  rw [abs_of_nonneg hv.nonneg] at hc
  have hs := one_has.signed.sub ((hv.pow 2).divNat (show 0 < 2 by decide)).signed
  have he := (hv.pow 4).mul (rat_has 5 (show 0 < 96 by decide))
  have hh := doubleCos_has ((hs.inflate he hc).norm) 40
  rw [Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel₀ _ (by positivity : (2:ℝ)^40 ≠ 0)] at hh
  exact hh

end PerdewSunSchurPSD.MellinInterval
