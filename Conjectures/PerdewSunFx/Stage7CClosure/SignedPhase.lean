import Stage7CClosure.SignedEval
import Stage7CClosure.SignedBounds
import Stage7CClosure.Trig

noncomputable section
namespace Stage7C.Signed
open PerdewSunSchurPSD.MellinInterval
set_option maxHeartbeats 1000000

theorem fromS_has {s : SBox} {x : ℝ} (h : SHas s x) : Has (fromS s) x := by
  have hv (i j : ℕ) : val ((i:ℤ)-j) = (R i - R j) * 2^32 := by
    norm_num [val,unit,R,Q]; ring
  have hg : Has ⟨(s.p.lo:Int)-s.n.hi,(s.p.hi:Int)-s.n.lo⟩ (x * 2^32) := by
    simp only [Has,hv]
    exact ⟨mul_le_mul_of_nonneg_right h.1 (by positivity),
      mul_le_mul_of_nonneg_right h.2 (by positivity)⟩
  have hx := hg.down (by decide : 0 < 2^32)
  norm_num at hx
  exact hx

theorem fromN_has {s : NBox} {x : ℝ} (h : NHas s x) : Has (fromN s) x :=
  fromS_has h.signed

theorem arg_eq (m k : ℕ) : NHas (arg m k) (val m*k) := by
  have hv : R (m*k*2^32) = val m*k := by norm_num [R,Q,val,unit]; ring
  exact ⟨hv.le,hv.ge⟩

theorem trig {m k : ℕ} (hm : m ≤ 3*unit) (hk : k ≤ 89) :
    Has (cosine m k) (Real.cos (val m*k)) ∧ Has (sine m k) (Real.sin (val m*k)) := by
  have ha : val m ≤ 3 := by
    rw [val,div_le_iff₀ upos,Int.cast_natCast]
    exact_mod_cast hm
  have hb : (k : ℝ) ≤ 89 := by exact_mod_cast hk
  have hc := mul_le_mul ha hb (Nat.cast_nonneg _) (by norm_num)
  refine ⟨fromS_has ((arg_eq m k).cos (by linarith)), ?_⟩
  have hp : NHas phasePi Real.pi := Reflect.pi_bound
  have hh := (arg_eq m k).add (hp.divNat (show 0 < 2 by decide))
  rw [Nat.cast_ofNat] at hh
  have he := (fromS_has (hh.cos (by linarith [Real.pi_lt_four]))).neg
  rw [Real.cos_add_pi_div_two,neg_neg] at he
  exact he

theorem weighted_has {a : Range} {x : ℝ} (h : Has a x) (c : ℤ) :
    Has (weighted a c) (x*c) := by
  unfold weighted
  split
  · rename_i hc
    have h0 : (c:ℝ) ≤ 0 := Int.cast_nonpos.mpr hc.le
    simpa only [Has,val,Int.cast_mul,div_mul_eq_mul_div] using
      And.intro (mul_le_mul_of_nonpos_right h.2 h0) (mul_le_mul_of_nonpos_right h.1 h0)
  · rename_i hc
    have h0 : (0:ℝ) ≤ c := by exact_mod_cast (not_lt.mp hc)
    simpa only [Has,val,Int.cast_mul,div_mul_eq_mul_div] using
      And.intro (mul_le_mul_of_nonneg_right h.1 h0) (mul_le_mul_of_nonneg_right h.2 h0)

theorem log_has {a : ℕ} (ha : 0 < a) (hu : a ≤ unit) :
    Has (logPos a) (-Real.log (val a) / 8) := by
  have hh := negLogPoint_has (a*2^32) (by positivity) (by
    norm_num [Q,unit] at hu ⊢; omega)
  have he : R (a*2^32) = val a := by norm_num [R,Q,val,unit]; ring
  rw [he] at hh
  simpa only [logPos, Nat.cast_ofNat] using
    fromN_has (hh.divNat (show 0 < 8 by decide))

def displacement (m : ℕ) (t : ℝ) := -Real.log t / 8 - val m

theorem delta_has {m a b : ℕ} {t : ℝ} (h : phaseOK m a b = true)
    (hl : val a < t) (hr : t ≤ val b) :
    Has (delta m a b) (displacement m t) ∧ m ≤ 3*unit ∧
    val (delta m a b).radius * 89 ≤ 1 := by
  simp only [phaseOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha,hab⟩,hb⟩,hm⟩,hd⟩ := h
  have hp : 0 < val a := by unfold val; exact div_pos (by positivity) upos
  have hg : Has ⟨(logPos b).lo,(logPos a).hi⟩ (-Real.log t / 8) :=
    ⟨(log_has (ha.trans_le hab) hb).1.trans (div_le_div_of_nonneg_right
      (neg_le_neg (Real.log_le_log (hp.trans hl) hr)) (by norm_num)),
      (div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hp hl.le))
        (by norm_num)).trans (log_has ha (hab.trans hb)).2⟩
  refine ⟨hg.sub (point_has _),hm,?_⟩
  rw [val,div_mul_eq_mul_div,div_le_iff₀ upos,one_mul,Int.cast_natCast]
  exact_mod_cast hd

end Stage7C.Signed
