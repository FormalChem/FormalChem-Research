import Phase4AIntegerExpression
import Mathlib.Tactic
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip

private theorem packed_nonneg {B : Int} (hb : 0<B) (n : Nat) (v : Int) (h : smallDigits B n v=true) : 0≤v := by
  induction n generalizing v with
  | zero => have eq : v=0 := eq_of_beq h; omega
  | succ n ih =>
    have q := ih (v/B) (Bool.and_eq_true_iff.mp h).2
    have := mul_nonneg hb.le q
    have := Int.emod_nonneg v hb.ne'
    have := Int.emod_add_mul_ediv v B
    omega

private theorem smaller_digits {B : Int} (hb : 0<B) (n extra : Nat) (v : Int)
    (h : smallDigits B (n+extra) v=true) (hi : v<B^n) : smallDigits B n v=true := by
  induction n generalizing v with
  | zero =>
    have h0 := packed_nonneg hb _ _ h
    rw [pow_zero] at hi
    simp [show v=0 by omega,smallDigits]
  | succ n ih =>
    rw [Nat.succ_add] at h
    obtain ⟨lo,rest⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨lo,ih (v/B) rest ((Int.ediv_lt_iff_lt_mul hb).mpr (by simpa only [pow_succ] using hi))⟩

private theorem evaluated_bound (p : Expression) (B : Int) (hb : 1≤B) :
    |p.integer B| ≤ (p.bound:Int)*B^p.degree := by
  have nn : 0≤B := by omega
  have extend (a n : Nat) (h : a≤n) : B^a≤B^n := pow_le_pow_right₀ hb h
  induction p with
  | constant c => simp [Expression.integer,Expression.bound,Expression.degree,Int.natCast_natAbs]
  | coord => simp [Expression.integer,Expression.bound,Expression.degree,abs_of_nonneg nn]
  | add a b ha hb' =>
    simp only [Expression.integer,Expression.bound,Expression.degree,Nat.cast_add,add_mul]
    apply (abs_add_le ..).trans
    exact add_le_add (ha.trans (mul_le_mul_of_nonneg_left (extend _ _ (le_max_left ..)) (Int.natCast_nonneg _)))
      (hb'.trans (mul_le_mul_of_nonneg_left (extend _ _ (le_max_right ..)) (Int.natCast_nonneg _)))
  | sub a b ha hb' =>
    simp only [Expression.integer,Expression.bound,Expression.degree,Nat.cast_add,add_mul]
    apply (abs_sub ..).trans
    exact add_le_add (ha.trans (mul_le_mul_of_nonneg_left (extend _ _ (le_max_left ..)) (Int.natCast_nonneg _)))
      (hb'.trans (mul_le_mul_of_nonneg_left (extend _ _ (le_max_right ..)) (Int.natCast_nonneg _)))
  | mul a b ha hb' =>
    simp only [Expression.integer,Expression.bound,Expression.degree,Nat.cast_mul,abs_mul,pow_add]
    have h := mul_le_mul ha hb' (abs_nonneg _) (mul_nonneg (Int.natCast_nonneg _) (pow_nonneg nn _))
    calc
      _ ≤ _ := h
      _ = _ := by ring
  | pow a n ha =>
    simp only [Expression.integer,Expression.bound,Expression.degree,Nat.cast_pow,abs_pow]
    have h := pow_le_pow_left₀ (abs_nonneg _) ha n
    simpa only [mul_pow,← pow_mul,Nat.mul_comm a.degree n] using h

theorem check_of_budget (p : Expression) (B : Int) (D : Nat) (degree : p.degree≤D)
    (room : 2*(p.bound:Int)<B) (digits : smallDigits B (D+1) (p.integer B)=true) : p.check B=true := by
  have hb : 0<B := by have := Int.natCast_nonneg p.bound; omega
  have h := evaluated_bound p B hb
  have lt : p.integer B < B^(p.degree+1) := by
    rw [pow_succ]
    apply (le_abs_self _).trans_lt
    have h' : (p.bound:Int)<B := by have := Int.natCast_nonneg p.bound; omega
    exact h.trans_lt (by simpa only [mul_comm] using mul_lt_mul_of_pos_right h' (pow_pos hb p.degree))
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true room,smaller_digits hb (p.degree+1) (D-p.degree) _ ?_ lt⟩
  rwa [show p.degree+1+(D-p.degree)=D+1 by omega]

end RefinedBMV.AllNCubic.Interior.Phase4AStrip
