import Stage7CClosure.Sign80Residue

noncomputable section
namespace Stage7C.Sign80.Packed
open Phase
set_option exponentiation.threshold 4096
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

def amount (k : ℕ) := (k:ℝ) / (2:ℝ)^1216 / unit80
def Includes (v : Acc) (x : ℝ) : Prop :=
  amount v.l - amount v.m ≤ x ∧ x ≤ amount v.h - amount v.n

theorem amount_prod (k l : ℕ) : amount (k*l) = realUnit k * scaled l := by
  rw [amount,realUnit,scaled,Nat.cast_mul]
  norm_num [unit,unit80]; ring

theorem amount_add (k l : ℕ) : amount (k+l) = amount k + amount l := by
  simp only [amount,Nat.cast_add,add_div]

theorem Includes.plus {a b : Acc} {x y : ℝ} (ha : Includes a x) (hb : Includes b y) :
    Includes (Packed.plus a b) (x+y) := by
  have e (k l : ℕ) : amount (Nat.add k l) = amount k + amount l := amount_add _ _
  simp only [Includes,Packed.plus,e,add_sub_add_comm]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem Includes.unpack {v : Acc} {x : ℝ} (h : Includes v x) :
    Holds (Packed.unpack v) x := by
  let a := Signed.Range.mk ((v.l:ℤ)-v.m) ((v.h:ℤ)-v.n)
  have h0 : Holds a (x*(2:ℝ)^1216) := by
    have eq (k l : ℕ) : val80 ((k:ℤ)-l) = (amount k - amount l)*2^1216 := by
      simp only [amount,val80,Int.cast_sub,Int.cast_natCast]
      ring
    exact ⟨(eq v.l v.m).le.trans (mul_le_mul_of_nonneg_right h.1 (by positivity)),
      (mul_le_mul_of_nonneg_right h.2 (by positivity)).trans_eq (eq v.h v.n).symm⟩
  apply transport80.mpr
  have hh := (transport80.mp h0).down (by decide : 0 < 2^1216)
  refine Eq.mp (congrArg (Signed.Has _) ?_) hh
  rw [Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem signed (k : ℤ) : val80 k = real80 k.toNat - real80 (-k).toNat := by
  rw [real80,real80,← sub_div,val80]
  congr 1
  exact_mod_cast (Int.toNat_sub_toNat_neg k).symm

theorem scaled_nn (n : ℕ) : 0 ≤ scaled n := by unfold scaled; have := pos80; positivity

theorem piece {x : ℝ} {g : Gaussian} {a b : ℕ} (h : fits g = true)
    (hn : g.degree ≤ 13) (ha : real80 a ≤ x) (hb : x ≤ real80 b)
    (hc : b ≤ cap) (ht : a < 64*unit80) {f : Box → ℕ} (hf : ∀ r, f r ≤ r.radius) :
    amount ((expo a b).1 * atArg (poly g f base) a) ≤
        (∑ i : Fin g.degree, real80 (f (g.coeff i)) * x^i.val) * Real.exp (-x) ∧
      (∑ i : Fin g.degree, real80 (f (g.coeff i)) * x^i.val) * Real.exp (-x) ≤
        amount ((expo a b).2 * atArg (poly g f base) b) := by
  have hp := poly_le h hn hf ha hb hc
  have he := exp_bounds ha hb ht
  rw [amount_prod,amount_prod,mul_comm _ (Real.exp _)]
  exact ⟨mul_le_mul he.1 hp.1 (scaled_nn _) (Real.exp_pos _).le,
    mul_le_mul he.2 hp.2 ((scaled_nn _).trans hp.1) (realUnit_nn _)⟩

theorem enclosed {g : Gaussian} {f : ℕ → ℝ} {c d : ℕ} {p v : ℝ}
    (h : fits g = true) (hn : g.degree ≤ 13)
    (hf : ∀ k < g.degree, Holds (g.coeff k) (f k)) (hr : Holds g.rate p)
    (hp : 0 ≤ p) (hc : real80 c ≤ v) (hd : v ≤ real80 d) (hd' : d ≤ 2^102) :
    Includes (evaluate (pack g) c d)
      ((∑ i : Fin g.degree, f i.val*(p*v)^i.val)*Real.exp (-(p*v))) := by
  let a := low g.rate.lo.toNat c
  let b := high g.rate.hi.toNat d
  obtain ⟨hl,hu⟩ := endpoints hr hp
  have ha : real80 a ≤ p*v := (low_le _ _).trans (mul_le_mul hl hc (nn _) hp)
  have hb : p*v ≤ real80 b :=
    (mul_le_mul hu hd ((nn _).trans hc) (nn _)).trans (le_high _ _)
  have hb' : b ≤ cap := high_bound (Nat.ble_eq.mp (Bool.and_eq_true_iff.mp h).1) hd'
  rw [evaluate]
  split
  · rename_i hh
    have hh' : 64*unit80 ≤ a := Nat.ble_eq.mp hh
    have hx : 64 ≤ p*v := le_trans ((le_div_iff₀ pos80).mpr (by exact_mod_cast hh')) ha
    have ht := tail80 hn hf rfl _ hx
    have e (k : ℕ) : amount (k <<< 1216) = real80 k := by
      rw [amount,real80,Nat.shiftLeft_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
        mul_div_cancel_right₀ _ (by positivity)]
    have h0 : amount 0 = 0 := by simp [amount]
    have eq (k : ℕ) : amount (Nat.shiftLeft k 1216) = real80 k := e k
    simpa only [Includes,pack,eq,h0,real80,Holds,val80,Signed.Range.inflate,point,Signed.point,
      Int.cast_sub,Int.cast_zero,Int.cast_add,Int.cast_natCast,sub_zero,zero_add,
      zero_sub,Nat.cast_zero,zero_div,Int.cast_neg,neg_div] using ht
  · rename_i hh
    have ht : a < 64*unit80 := lt_of_not_ge (fun ha => hh (Nat.ble_eq.mpr ha))
    have h₁ := piece (f := lp) h hn ha hb hb' ht (by intro r; unfold lp Signed.Range.radius; omega)
    have h₂ := piece (f := ln) h hn ha hb hb' ht (by intro r; unfold ln Signed.Range.radius; omega)
    have h₃ := piece (f := Packed.hp) h hn ha hb hb' ht (by intro r; unfold Packed.hp Signed.Range.radius; omega)
    have h₄ := piece (f := Packed.hn) h hn ha hb hb' ht
      (by intro r; unfold Packed.hn Signed.Range.radius; omega)
    constructor
    · refine (sub_le_sub h₁.1 h₂.2).trans ?_
      rw [← sub_mul,← Finset.sum_sub_distrib]
      refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (Real.exp_pos _).le
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right ((signed _).symm.le.trans (hf _ i.isLt).1)
        (pow_nonneg ((nn _).trans ha) _)
    · refine le_trans ?_ (sub_le_sub h₃.2 h₄.1)
      rw [← sub_mul,← Finset.sum_sub_distrib]
      refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (Real.exp_pos _).le
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right ((hf _ i.isLt).2.trans_eq (signed _))
        (pow_nonneg ((nn _).trans ha) _)

end Stage7C.Sign80.Packed
