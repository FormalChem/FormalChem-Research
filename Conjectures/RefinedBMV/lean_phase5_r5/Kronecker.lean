import IdentityKernel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic

namespace RefinedBMV.Phase5R5
namespace Kronecker
noncomputable section
set_option maxHeartbeats 1200000

/-- A finite signed expansion. The mass is an upper bound on the sum of
the absolute coefficients, including terms that later cancel. -/
inductive Expansion (B : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℕ → ℤ → ℝ → Prop where
  | zero : Expansion B f n 0 0 0
  | mono (a : ℤ) (k : ℕ) (hk : k < n) :
      Expansion B f n a.natAbs (a * B^k) (a * f k)
  | add {h j z w v u} (l : Expansion B f n h z v) (r : Expansion B f n j w u) :
      Expansion B f n (h+j) (z+w) (v+u)
  | bound {h j z v} (l : Expansion B f n h z v) (hle : h ≤ j) : Expansion B f n j z v

variable {B n h : ℕ} {f : ℕ → ℝ} {z : ℤ} {v : ℝ}

theorem Expansion.pop (p : Expansion B f (n+1) h z v) :
    ∃ c q t, c.natAbs ≤ h ∧ z = c + B*q ∧ v = (c : ℝ)*f 0 + t ∧
      Expansion B (fun i => f (i+1)) n h q t := by
  induction p with
  | zero => exact ⟨0,0,0,by simp,by simp,by simp,.zero⟩
  | mono a k hk =>
    cases k with
    | zero => exact ⟨a,0,0,le_rfl,by simp,by simp,.bound .zero (Nat.zero_le _)⟩
    | succ k =>
      refine ⟨0, a * (B:ℤ)^k, a * f (k+1), by simp, by ring, by simp, ?_⟩
      exact .mono a k (by omega)
  | add l r ih jh =>
    obtain ⟨c,q,t,hc,rfl,rfl,ht⟩ := ih
    obtain ⟨d,s,u,hd,rfl,rfl,hu⟩ := jh
    exact ⟨c+d,q+s,t+u,(Int.natAbs_add_le c d).trans (Nat.add_le_add hc hd),
      by ring, by push_cast; ring, .add ht hu⟩
  | bound _ he ih =>
    obtain ⟨c,q,t,hc,rfl,rfl,ht⟩ := ih
    exact ⟨c,q,t,hc.trans he,rfl,rfl,.bound ht he⟩

theorem Expansion.empty (p : Expansion B f 0 h z v) : v = 0 := by
  induction p with
  | zero => rfl
  | mono _ _ hk => omega
  | add _ _ ih jh => rw [ih,jh,add_zero]
  | bound _ _ ih => exact ih

theorem Expansion.unique (p : Expansion B f n h z v) (hb : h < B) (hz : z = 0) : v = 0 := by
  induction n generalizing z v f with
  | zero => exact p.empty
  | succ n ih =>
    obtain ⟨c,q,t,hc,he,hv,ht⟩ := p.pop
    have hq : q = 0 := by
      by_contra hq
      have ec : c = -((B:ℤ)*q) := by omega
      rw [ec,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] at hc
      have := Nat.le_mul_of_pos_right B (Int.natAbs_pos.mpr hq)
      omega
    have c0 : c = 0 := by simpa [hq,hz] using he.symm
    simpa [c0,ih ht hq] using hv

structure Point where
  m : ℝ
  p : ℝ
  a : ℝ
  q : ℝ
  b : ℝ

def mon (r : Point) (u : Exponents) : ℝ :=
  r.m^u.m * r.p^u.p * r.a^u.a * r.q^u.q * r.b^u.b

def unkey (i : ℕ) : Exponents :=
  ⟨i%13, i/13%19, i/247%19, i/4693%19, i/89167⟩

theorem unkey_key (u : Exponents) (h : Within u ⟨12,18,18,18,18⟩) :
    unkey u.key = u := by
  cases u
  simp only [Within] at h
  unfold unkey Exponents.key
  congr 1 <;> dsimp <;> omega

inductive Sound (B : ℕ) (r : Point) : Exponents → ℕ → ℤ → ℝ → Prop where
  | mono (u : Exponents) (a : ℤ) : Sound B r u a.natAbs (a * B^u.key) (a * mon r u)
  | add {d h j z w v u} (l : Sound B r d h z v) (s : Sound B r d j w u) :
      Sound B r d (h+j) (z+w) (v+u)
  | weaken {d e h j z v} (l : Sound B r d h z v) (hd : Within d e) (hh : h ≤ j) :
      Sound B r e j z v

variable {r : Point} {d e : Exponents} {j : ℕ} {w : ℤ} {u : ℝ}

theorem Sound.mul (l : Sound B r d h z v) (s : Sound B r e j w u) :
    Sound B r (d.plus e) (h*j) (z*w) (v*u) := by
  induction l with
  | mono a c =>
    induction s with
    | mono b t =>
      have he := Sound.mono (B:=B) (r:=r) (a.plus b) (c*t)
      rw [Int.natAbs_mul, show (a.plus b).key = a.key+b.key by
        simp only [Exponents.plus, Exponents.key]; omega, pow_add,
        show mon r (a.plus b) = mon r a * mon r b by
          simp only [mon,Exponents.plus,pow_add]; ring, Int.cast_mul] at he
      convert he using 1 <;> ring
    | add l s ih jh =>
      rw [mul_add,mul_add,mul_add]
      exact .add ih jh
    | weaken _ hd hh ih =>
      exact .weaken ih (by simp only [Within,Exponents.plus] at *; omega) (Nat.mul_le_mul_left _ hh)
  | add _ _ ih jh =>
    rw [add_mul,add_mul,add_mul]
    exact .add ih jh
  | weaken _ hd hh ih =>
    exact .weaken ih (by simp only [Within,Exponents.plus] at *; omega) (Nat.mul_le_mul_right _ hh)

theorem Sound.neg (l : Sound B r d h z v) : Sound B r d h (-z) (-v) := by
  induction l with
  | mono a c =>
    simpa only [Int.natAbs_neg, neg_mul, Int.cast_neg] using
      (Sound.mono (B:=B) (r:=r) a (-c))
  | add _ _ ih jh => simpa only [neg_add] using Sound.add ih jh
  | weaken _ hd hh ih => exact .weaken ih hd hh

theorem Sound.sum (l : Sound B r d h z v) (s : Sound B r e j w u) :
    Sound B r (d.maxima e) (h+j) (z+w) (v+u) :=
  .add (.weaken l (by simp [Within,Exponents.maxima]) le_rfl)
    (.weaken s (by simp [Within,Exponents.maxima]) le_rfl)

theorem Sound.to_expansion (p : Sound B r d h z v) (hd : Within d ⟨12,18,18,18,18⟩) :
    Expansion B (fun k => mon r (unkey k)) (89167*19) h z v := by
  induction p with
  | mono x a =>
    have := Expansion.mono (B:=B) (n:=89167*19) (f:=fun k => mon r (unkey k)) a x.key
      (by simp only [Within,Exponents.key] at *; omega)
    simpa only [unkey_key x hd] using this
  | add _ _ ih jh => exact .add (ih hd) (jh hd)
  | weaken _ hw hh ih =>
    exact .bound (ih (by simp only [Within] at *; omega)) hh

theorem Sound.equal (l : Sound B r d h z v) (s : Sound B r e j w u)
    (hd : Within (d.maxima e) ⟨12,18,18,18,18⟩) (hb : h+j < B) (he : z = w) :
    v = u :=
  sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact
    ((l.sum s.neg).to_expansion hd).unique hb (by rw [he,add_neg_cancel]))

end
end Kronecker
end RefinedBMV.Phase5R5
