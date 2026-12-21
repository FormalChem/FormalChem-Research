import Stage8Universal.D512.Core.ProfileCheck
namespace Stage8Universal.D512.Candidate

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 3000
def radix : Nat := 2^2048
def flags (n : Nat) := (2^(width-1))*Core.Bisect.many width n

private theorem flags_succ (n : Nat) : flags (n+1) = 2^2047 + radix * flags n := by
  have hx : 0 < radix-1 := by decide +kernel
  have h : ∀ m : Nat, (radix^m - 1) / (radix-1) * (radix-1) = radix^m - 1 := by
    intro m
    apply Nat.div_mul_cancel
    induction m with
    | zero => simp
    | succ m ih =>
      have hm := Nat.pow_pos (n := m) (show 0 < radix by decide +kernel)
      rw [Nat.pow_succ, Nat.mul_comm]
      have eq : radix*radix^m-1 = radix*(radix^m-1)+(radix-1) := by
        rw [Nat.mul_sub, Nat.mul_one]
        have := Nat.mul_le_mul_left radix hm
        omega
      rw [eq]
      exact Nat.dvd_add (Nat.dvd_trans ih (Nat.dvd_mul_left _ _)) (Nat.dvd_refl _)
  have he : (radix^(n+1)-1)/(radix-1) = 1 + radix*((radix^n-1)/(radix-1)) := by
    apply Nat.eq_of_mul_eq_mul_right hx
    rw [h, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, h, Nat.mul_sub, Nat.mul_one,
        Nat.pow_succ, Nat.mul_comm (radix^n)]
    have := Nat.mul_le_mul_left radix (Nat.pow_pos (n := n) (show 0 < radix by decide +kernel))
    omega
  have heq (m : Nat) : flags m = ((radix^m-1)/(radix-1))*2^2047 := by
    rw [flags,Core.Bisect.many,Nat.pow_mul,Nat.mul_comm]
    rfl
  rw [heq,heq,he, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]


private theorem unflag {n b : Nat} (hm : b &&& flags (n+1) = 0) :
    b % radix < 2^2047 ∧ (b/radix &&& flags n) = 0 := by
  have hz := congrArg (fun z : Nat => z.testBit 2047) hm
  have hf : (flags (n+1)).testBit 2047 = true := by
    rw [flags_succ, Nat.testBit_eq_decide_div_mod_eq]
    change decide ((2^2047 + 2^2048 * flags n) / 2^2047 % 2 = 1) = true
    rw [show 2^2048 = 2^2047*2 by decide +kernel, Nat.mul_assoc,
      Nat.add_mul_div_left _ _ (by decide +kernel), Nat.div_self (by decide +kernel)]
    apply decide_eq_true
    omega
  constructor
  · apply Nat.lt_of_not_ge
    intro hh
    have hu' := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hh
      (Nat.mod_lt _ (by decide +kernel : 0 < radix))
    rw [radix, Nat.testBit_mod_two_pow] at hu'
    simp only [Nat.testBit_and, hf, Bool.and_true, Nat.zero_testBit] at hz
    simp [hz] at hu'
  · have eq := congrArg (fun x : Nat => x >>> 2048) hm
    have hf : flags (n+1)/radix = flags n := by
      rw [flags_succ, Nat.add_mul_div_left _ _ (by decide +kernel),
        Nat.div_eq_of_lt (by decide +kernel : 2^2047 < radix), Nat.zero_add]
    change (b &&& flags (n+1)) >>> 2048 = 0 >>> 2048 at eq
    rw [Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at eq
    change (b/radix &&& flags (n+1)/radix) = 0 at eq
    rwa [hf] at eq


theorem peel {q d : Int} {n : Nat} (hd : -((2:Int)^2047) < d ∧ d < 2^2047)
    (h : passes (n+1) (d+X*q) = true) : 0 ≤ d ∧ passes n q = true := by
  simp only [passes,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h ⊢
  obtain ⟨hl,hr⟩ := unflag (n := n) (b := (d+X*q).toNat) h.2
  have hx : X = (2:Int)^2048 := by decide +kernel
  rw [hx,radix] at hl hr
  rw [hx] at h
  have ha : 0 ≤ q ∧ 0 ≤ d ∧ (d+2^2048*q).toNat/2^2048 = q.toNat := by omega
  rw [ha.2.2] at hr
  exact ⟨ha.2.1,ha.1,hr⟩
end Stage8Universal.D512.Candidate
