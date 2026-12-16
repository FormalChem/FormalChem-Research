import Stage7CClosure.PhaseElementary
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace Stage7C.Phase
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def realDesc (x z : ℝ) : ℕ → ℝ
  | 0 => z
  | n+1 => realDesc x (1-z*x/(n+1)) n

def realUnit (n : ℕ) : ℝ := n / (unit:ℝ)
theorem realUnit_val (n : ℕ) : realUnit n = val n := by simp [realUnit,val]
theorem realUnit_nn (n : ℕ) : 0 ≤ realUnit n := div_nonneg (by positivity) upos.le
theorem realUnit_le {n : ℕ} (h : n ≤ unit) : realUnit n ≤ 1 :=
  (div_le_iff₀ upos).mpr (by rw [one_mul]; exact_mod_cast h)
theorem ru : realUnit unit = 1 := div_self upos.ne'

theorem rounding (a d : ℕ) (hd : 0 < d) :
    |realUnit (a/d) - (a:ℝ)/d/unit| ≤ 1/(unit:ℝ) := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have h := (le_div_iff₀ hp).mpr (Dyad.down_spec a d)
  have g := (div_le_iff₀ hp).mpr (Dyad.up_spec a d hp)
  rw [Dyad.up,Nat.cast_add,Nat.cast_one] at g
  rw [realUnit,← sub_div,abs_div,abs_of_pos upos]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) upos.le

theorem descend_error {x : ℕ} (hx : realUnit x/2^24 ≤ 1)
    (n z : ℕ) (hz : z ≤ unit) (r : ℝ) :
    |realUnit (descend x z n) - realDesc (realUnit x/2^24) r n| ≤
      |realUnit z-r| + n/(unit:ℝ) := by
  induction n generalizing z r with
  | zero => simp [descend,realDesc]
  | succ n ih =>
    let d := (n+1)*2^280
    let v := z*x/d
    have hd : 0 < d := by unfold d; positivity
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    have q : (0:ℝ) ≤ realUnit x/2^24 := div_nonneg (realUnit_nn _) (by positivity)
    have hl := mul_nonneg (realUnit_nn z) q
    have m : realUnit z * (realUnit x/2^24) ≤ 1 :=
      (mul_le_mul (realUnit_le hz) hx q (by norm_num)).trans_eq (one_mul _)
    have u : realUnit z * (realUnit x/2^24) / (n+1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have eq : ((z*x:ℕ):ℝ)/d/unit = realUnit z * (realUnit x/2^24) / (n+1) := by
      simp only [d,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,realUnit,unit_eq]
      field_simp
    have h0 : realUnit v ≤ ((z*x:ℕ):ℝ)/d/unit :=
      div_le_div_of_nonneg_right ((le_div_iff₀ hd').mpr (Dyad.down_spec _ _)) upos.le
    have h1 := h0.trans (eq.le.trans u)
    have hv : v ≤ unit := by
      rw [realUnit,div_le_iff₀ upos,one_mul] at h1
      exact_mod_cast h1
    have h2 : realUnit (unit-v) = 1-realUnit v := by
      simp only [realUnit,Nat.cast_sub hv,sub_div,div_self upos.ne']
    have he := rounding (z*x) d hd
    rw [eq] at he
    have he' : |(realUnit z-r)*(realUnit x/2^24)/(n+1)| ≤ |realUnit z-r| := by
      rw [abs_div,abs_mul,abs_of_nonneg q,abs_of_pos (by positivity : (0:ℝ)<n+1)]
      exact (div_le_self (by positivity) (by simp)).trans (mul_le_of_le_one_right (abs_nonneg _) hx)
    change |realUnit (descend x (unit-v) n) - realDesc (realUnit x/2^24) (1-r*(realUnit x/2^24)/(n+1)) n| ≤ _
    refine (ih _ (Nat.sub_le _ _) _).trans ?_
    rw [h2,Nat.cast_succ,add_div]
    have heq : 1-realUnit v-(1-r*(realUnit x/2^24)/(n+1)) =
        -((realUnit v-realUnit z*(realUnit x/2^24)/(n+1))+
          (realUnit z-r)*(realUnit x/2^24)/(n+1)) := by ring
    rw [heq,abs_neg]
    exact (add_le_add (le_trans (abs_add_le _ _) (add_le_add he he')) le_rfl).trans_eq (by ring)

theorem taylor_eq (x : ℝ) :
    realDesc x 1 15 = ∑ i ∈ Finset.range 16, (-x)^i / (i.factorial:ℝ) := by
  norm_num [realDesc,Finset.sum_range_succ,Nat.factorial]
  ring

theorem squares_error (z : ℕ) (hz : z ≤ unit) (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1)
    (n : ℕ) :
    |realUnit (squares z n) - x^(2^n)| ≤
      2^n*(|realUnit z-x|+1/(unit:ℝ))-1/(unit:ℝ) := by
  induction n generalizing z x with
  | zero => simp [squares]
  | succ n ih =>
    have hz' : z*z/unit ≤ unit := Nat.div_le_of_le_mul (Nat.mul_le_mul hz hz)
    have hx' := mul_nonneg hx hx
    have hu' : x*x ≤ 1 := (mul_le_of_le_one_left hx hu).trans hu
    have hs : Nat.shiftRight (Nat.mul z z) 256 = z*z/unit :=
      Nat.shiftRight_eq_div_pow _ _
    rw [squares,hs,show (2:ℕ)^(n+1) = 2*2^n from pow_succ' _ _,pow_mul x]
    have ht := ih _ hz' _ hx' hu'
    rw [← sq x] at ht
    have h := rounding (z*z) unit (by decide)
    rw [Nat.cast_mul,show (z:ℝ)*z/unit/unit = realUnit z * realUnit z by unfold realUnit; ring] at h
    have h' : |realUnit z * realUnit z - x*x| ≤ 2*|realUnit z-x| := by
      rw [show realUnit z*realUnit z-x*x = (realUnit z+x)*(realUnit z-x) by ring,
        abs_mul,abs_of_nonneg (add_nonneg (realUnit_nn _) hx)]
      exact mul_le_mul_of_nonneg_right (by linarith [realUnit_le hz]) (abs_nonneg _)
    have e := (abs_sub_le _ _ _).trans (add_le_add h h')
    rw [← sq x] at e
    refine ht.trans ?_
    rw [pow_succ (2:ℝ) n]
    linarith only [mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ 2^n by positivity)]

theorem descend_le (x : ℕ) (n z : ℕ) (hz : z ≤ unit) : descend x z n ≤ unit := by
  induction n generalizing z with
  | zero => exact hz
  | succ n ih => exact ih _ (Nat.sub_le _ _)

theorem centre_error {a : ℕ} (ha : a < 256*unit) :
    |realUnit (centre a) - Real.exp (-realUnit a)| ≤ realUnit (2^30) := by
  let y := realUnit a / 2^24
  have h0 : 0 ≤ y := div_nonneg (realUnit_nn _) (by positivity)
  have hy : y ≤ 1/2^16 := by
    have he : realUnit a ≤ 256 := (div_le_iff₀ upos).mpr (by exact_mod_cast ha.le)
    unfold y; linarith only [he]
  have hy' : y ≤ 1 := by linarith
  have hb := Real.exp_bound (x := -y) (by rwa [abs_neg,abs_of_nonneg h0]) (by decide : 0 < 16)
  rw [abs_neg,abs_of_nonneg h0,← taylor_eq] at hb
  have ht : |Real.exp (-y) - realDesc y 1 15| ≤ 1/(unit:ℝ) := by
    refine hb.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hy 16) (by positivity)).trans ?_)
    norm_num [unit,Nat.factorial]
  have hd := descend_error hy' 15 unit le_rfl 1
  rw [ru,sub_self,abs_zero,zero_add] at hd
  have hd' := (abs_sub_le _ _ _).trans (add_le_add hd ((abs_sub_comm _ _).le.trans ht))
  have hs := squares_error _ (descend_le a 15 unit le_rfl) (Real.exp (-y)) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h0)) 24
  rw [← Real.exp_nat_mul,show ((2^24:ℕ):ℝ)* -y = -realUnit a by unfold y; push_cast; ring] at hs
  refine hs.trans ?_
  unfold realUnit at hd' ⊢
  norm_num [unit] at hd' ⊢
  linarith only [hd']

theorem exp_tail {x : ℝ} (hx : 256 ≤ x) : Real.exp (-x) ≤ realUnit 1 := by
  have ht : Real.exp (-1) ≤ (1/2:ℝ) := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]
    linarith [Real.add_one_le_exp 1]
  have he := pow_le_pow_left₀ (Real.exp_pos _).le ht 256
  rw [← Real.exp_nat_mul] at he
  norm_num [realUnit,unit] at he ⊢
  exact (Real.exp_le_exp.mpr (neg_le_neg hx)).trans he

theorem exp_interval {a b : ℕ} {x : ℝ} (ha : realUnit a ≤ x) (hb : x ≤ realUnit b)
    (hc : a < 256 * unit) :
    let z := centre a
    let hi := z+2^30
    realUnit (z-(2^30+hi*(b-a)/unit+1)) ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ realUnit hi := by
  intro z hi
  have hab : a ≤ b := by
    have h := ha.trans hb
    rw [realUnit,realUnit,div_le_div_iff_of_pos_right upos] at h
    exact_mod_cast h
  have eu (m n : ℕ) : realUnit (m+n) = realUnit m + realUnit n := by
    simp [realUnit,add_div]
  have hle := abs_le.mp (centre_error hc)
  have hhi : Real.exp (-realUnit a) ≤ realUnit hi := by
    rw [eu]
    unfold z
    linarith only [hle.1]
  refine ⟨?_,(Real.exp_le_exp.mpr (neg_le_neg ha)).trans hhi⟩
  have hδ : x-realUnit a ≤ realUnit (b-a) := by
    rw [realUnit,realUnit,Nat.cast_sub hab,sub_div]
    exact sub_le_sub hb le_rfl
  have hv : Real.exp (-realUnit a) * (x-realUnit a) ≤ realUnit (hi*(b-a)/unit+1) := by
    refine (mul_le_mul hhi hδ (sub_nonneg.mpr ha) (realUnit_nn _)).trans ?_
    have h := Dyad.up_spec (hi*(b-a)) unit upos
    rw [Nat.cast_mul] at h
    rw [realUnit,realUnit,realUnit,div_mul_div_comm,← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ upos).mpr h) upos.le
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (realUnit a - x))
    (Real.exp_pos (-realUnit a)).le
  rw [← Real.exp_add,show -realUnit a + (realUnit a-x) = -x by ring] at ht
  by_cases g : 2^30+hi*(b-a)/unit+1 ≤ z
  · rw [realUnit,Nat.cast_sub g,sub_div,← realUnit,← realUnit,Nat.add_assoc,eu]
    unfold z
    linear_combination hle.2 + hv + ht
  · rw [Nat.sub_eq_zero_of_le (not_le.mp g).le,realUnit,Nat.cast_zero,zero_div]
    exact (Real.exp_pos _).le

theorem exp_has {a : Box} {x : ℝ} (h : Has a x) (hx : 0 ≤ x) :
    Has (expBall a) (Real.exp (-x)) := by
  obtain ⟨hl,hu⟩ := h.toNat hx
  rw [← realUnit_val] at hl hu
  unfold expBall
  dsimp only
  split
  · rename_i hh
    have hp : 256 ≤ x := le_trans ((le_div_iff₀ upos).mpr (by exact_mod_cast hh)) hl
    exact ⟨by simpa [val] using (Real.exp_pos (-x)).le,
      by simpa [realUnit_val] using exp_tail hp⟩
  · rename_i hh
    have g := exp_interval hl hu (not_le.mp hh)
    simp only [realUnit_val] at g
    exact g

end Stage7C.Phase
