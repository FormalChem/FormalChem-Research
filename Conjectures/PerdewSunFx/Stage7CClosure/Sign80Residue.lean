import Stage7CClosure.Sign80Packed
import Stage7CClosure.Sign80Gaussian
import Stage7CClosure.PhaseGrid

noncomputable section
namespace Stage7C.Sign80.Packed
open Phase
set_option exponentiation.threshold 4096
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

def real80 (n : ℕ) := (n:ℝ) / unit80
theorem nn (n : ℕ) : 0 ≤ real80 n := div_nonneg (by positivity) pos80.le

theorem endpoints {a : Box} {x : ℝ} (ha : Holds a x) (hx : 0 ≤ x) :
    real80 a.lo.toNat ≤ x ∧ x ≤ real80 a.hi.toNat := by
  constructor
  · rcases le_total 0 a.lo with hl|hl
    · have e : real80 a.lo.toNat = val80 a.lo := by rw [real80,val80,← Int.cast_natCast,Int.toNat_of_nonneg hl]
      exact e.le.trans ha.1
    · rw [real80,Int.toNat_of_nonpos hl,Nat.cast_zero,zero_div]; exact hx
  · exact ha.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast Int.self_le_toNat _) pos80.le)

theorem low_le (a b : ℕ) : real80 (low a b) ≤ real80 a * real80 b := by
  have h : low a b = a*b/unit80 := Nat.shiftRight_eq_div_pow _ _
  rw [h,real80,real80,real80,div_mul_div_comm,← div_div,← Nat.cast_mul]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ pos80).mpr (Dyad.down_spec _ _)) pos80.le

theorem le_high (a b : ℕ) : real80 a * real80 b ≤ real80 (high a b) := by
  have h : high a b = (a*b+unit80-1)/unit80 := by
    change (a*b+(unit80-1)) >>> 80 = _
    rw [Nat.shiftRight_eq_div_pow,← Nat.add_sub_assoc (by decide : 1 ≤ unit80)]
    rfl
  rw [h,real80,real80,real80,div_mul_div_comm,← div_div,← Nat.cast_mul]
  exact div_le_div_of_nonneg_right (round_upper _ _ (by decide)) pos80.le

theorem high_bound {a b : ℕ} (ha : a ≤ 2^100) (hb : b ≤ 2^102) : high a b ≤ cap := by
  change (a*b+(2^80-1)) >>> 80 ≤ cap
  rw [Nat.shiftRight_eq_div_pow]
  have h := Nat.mul_le_mul ha hb
  unfold cap
  norm_num at h ⊢
  omega

theorem exp_bounds {a b : ℕ} {x : ℝ} (ha : real80 a ≤ x) (hb : x ≤ real80 b)
    (hc : a < 64*unit80) :
    realUnit (expo a b).1 ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ realUnit (expo a b).2 := by
  have e (k : ℕ) : realUnit (k <<< 176) = real80 k := by
    rw [realUnit,real80,Nat.shiftLeft_eq]
    norm_num [unit,unit80]; ring
  have hlt : a <<< 176 < 256*unit := by
    rw [Nat.shiftLeft_eq]
    norm_num [unit,unit80] at hc ⊢
    omega
  rw [← e] at ha hb
  have h := exp_interval_of ha hb (Radix.estimate_error hlt)
  have hdiv (k : ℕ) :
      k*((b <<< 176)-(a <<< 176))/unit = (k*(b-a)) >>> 80 := by
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,← Nat.sub_mul,← Nat.mul_assoc,Nat.shiftRight_eq_div_pow]
    rw [show unit = 2^80*2^176 by decide]
    exact Nat.mul_div_mul_right _ _ (by decide)
  dsimp only at h
  rw [hdiv,show ∀ n : ℕ, 2^30+n+1 = 2^30+1+n by omega] at h
  exact h

theorem total_nat (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Fin.sum_univ_castSucc]; rfl

theorem residue {g : Gaussian} {x : ℕ} {f : Box → ℕ} (h : fits g = true)
    (hx : x ≤ cap) (hf : ∀ r, f r ≤ r.radius) :
    atArg (poly g f base) x = poly g f x := by
  have hs : poly g Signed.Range.radius cap ≤ base-cap-1 :=
    Nat.ble_eq.mp (Bool.and_eq_true_iff.mp h).2
  have hl : poly g f x ≤ poly g Signed.Range.radius cap := by
    rw [poly,poly,total_nat,total_nat]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (hf _)) (Nat.pow_le_pow_left hx _)
  have hb : cap < base := by decide
  have hp : poly g f x < base-x := by omega
  have he : poly g f base ≡ poly g f x [MOD base-x] := by
    rw [poly,poly,total_nat,total_nat]
    refine Nat.ModEq.sum fun i _ => ?_
    exact ((Nat.modEq_sub (hx.trans hb.le)).pow _).mul_left _
  exact Eq.trans he (Nat.mod_eq_of_lt hp)

def scaled (v : ℕ) := (v:ℝ) / (unit80:ℝ)^13

theorem poly_le {g : Gaussian} {x : ℝ} {a b : ℕ} {f : Box → ℕ}
    (h : fits g = true) (hn : g.degree ≤ 13) (hf : ∀ r, f r ≤ r.radius)
    (ha : real80 a ≤ x) (hb : x ≤ real80 b) (hc : b ≤ cap) :
    scaled (atArg (poly g f base) a) ≤
        ∑ i : Fin g.degree, real80 (f (g.coeff i)) * x^i.val ∧
      (∑ i : Fin g.degree, real80 (f (g.coeff i)) * x^i.val) ≤
        scaled (atArg (poly g f base) b) := by
  have hab : a ≤ b := Nat.cast_le.mp ((div_le_div_iff_of_pos_right pos80).mp (ha.trans hb))
  have eq (k : ℕ) (hk : k ≤ cap) : scaled (atArg (poly g f base) k) =
      ∑ i : Fin g.degree, real80 (f (g.coeff i)) * (real80 k)^i.val := by
    rw [residue h hk hf,scaled,poly,total_fin,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Nat.cast_mul,Nat.cast_pow,real80,div_pow]
    have e : (unit80:ℝ)^13 = (unit80:ℝ)^(12-i.val) * unit80 * (unit80:ℝ)^i.val := by
      rw [← pow_succ,← pow_add,show 12-i.val+1+i.val = 13 by omega]
    rw [e]
    have := pos80
    field_simp
  rw [eq a (hab.trans hc),eq b hc]
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (nn _) ha _) (nn _),Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((nn a).trans ha) hb _) (nn _)⟩

end Stage7C.Sign80.Packed
