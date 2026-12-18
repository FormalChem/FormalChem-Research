import Conjectures.CoupledCluster.CCBeH2RHFReference

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace W4_CoupledCluster.CCBeH2RHFBranch.Precise
open CCBeH2Integrals CCBeH2Integrals.Packed CCBeH2Integrals.Sym

noncomputable section

-- A bias of H in every digit turns the packed polynomial into unsigned
-- digits. The two differences give the magnitude without integer division.
def digitMass : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, c =>
    let d := Nat.mod c B
    Nat.add (Nat.add (Nat.sub d H) (Nat.sub H d)) (digitMass n (Nat.div c B))

def compact (p : TM) : TM :=
  ⟨p.n, p.c, digitMass p.n (p.c + ↑(H*spread p.n)).toNat, p.e,
    p.ok && decide (p.m < H)⟩

private theorem digitMass_rep {n : ℕ} {x t : ℝ} {c m : ℤ} (hr : Rep x n c m t)
    (hm : m < H) :
    0 ≤ c + ↑(H*spread n) ∧ Rep x n c (digitMass n (c + ↑(H*spread n)).toNat) t := by
  induction n generalizing c m t with
  | zero => simp [hr.1, hr.2.2, Packed.Rep, digitMass, spread]
  | succ n ih =>
    obtain ⟨a,b,v,rfl,rfl,hb⟩ := hr
    have ha := hb.nonneg
    have := abs_nonneg a
    have := le_abs_self a
    have := neg_le_abs a
    have hh : B = 2*H := by decide
    have hl : 0 ≤ a + (H:ℤ) := by omega
    have hu : (a + (H:ℤ)).toNat < B := by omega
    obtain ⟨hp,ht⟩ := ih hb (by omega)
    have hs : spread (n+1) = 1+B*spread n := by
      have he (k : ℕ) : B^k-1 = (B-1)*spread k :=
        (Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one B k)).symm
      apply Nat.eq_of_mul_eq_mul_left (show 0 < B-1 by decide)
      rw [← he, mul_add, mul_one, mul_left_comm, ← he, pow_succ', Nat.mul_sub, mul_one]
      have := Nat.le_mul_of_pos_right B (show 0 < B^n by unfold B; positivity)
      have : 0 < B := by decide
      omega
    have he : a+B*b + ↑(H*spread (n+1)) = a+H + B*(b+↑(H*spread n)) := by
      rw [hs]; push_cast; ring
    have hc := mul_nonneg (Nat.cast_nonneg (α := ℤ) B) hp
    refine ⟨by rw [he]; exact add_nonneg hl hc, a,b,v,rfl,rfl,?_⟩
    rw [he,Int.toNat_add hl hc,Int.toNat_mul (by positivity) hp,Int.toNat_natCast]
    have hm' : ((a+(H:ℤ)).toNat + B*(b+↑(H*spread n)).toNat)%B = (a+(H:ℤ)).toNat := by
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu]
    have hd : ((a+(H:ℤ)).toNat + B*(b+↑(H*spread n)).toNat)/B = (b+↑(H*spread n)).toNat := by
      rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hu,zero_add]
    rw [digitMass]
    change Rep x n b (↑((_ % B - H + (H - _ % B)) + digitMass n (_ / B)) - |a|) v
    have heq : (((a+(H:ℤ)).toNat - H + (H - (a+(H:ℤ)).toNat) : ℕ) : ℤ) = |a| := by
      rcases le_total 0 a with ha'|ha'
      · rw [abs_of_nonneg ha']; omega
      · rw [abs_of_nonpos ha']; omega
    rw [hm',hd, Nat.cast_add,heq,add_sub_cancel_left]
    exact ht

theorem compact_mem {x y : ℝ} {p : TM} (h : p.Mem x y) : (compact p).Mem x y := by
  intro ho
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ho
  obtain ⟨v,hv,he⟩ := h ha
  exact ⟨v,(digitMass_rep hv (of_decide_eq_true hb)).2,he⟩

end
end W4_CoupledCluster.CCBeH2RHFBranch.Precise
