import RadixCore
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace RefinedBMV.Phase7H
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

structure Coord where
  x : ℝ
  y : ℝ

def Coord.Valid (t : Coord) : Prop := 0 ≤ t.x ∧ 0 ≤ t.y

def Within (d e : Exponents) := d.x ≤ e.x ∧ d.y ≤ e.y
def mon (r : Coord) (u : Exponents) := r.x^u.x * r.y^u.y
def unkey (s i : ℕ) : Exponents := ⟨i % s,i/s⟩
theorem unkey_key {u : Exponents} {s : Nat} (hs : u.x < s) : unkey s (u.key s) = u := by
  simp [unkey, Exponents.key, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs,
    Nat.add_mul_div_left _ _ (show 0 < s by omega), Nat.div_eq_of_lt hs]

inductive Sound (stride B : ℕ) (r : Coord) : Exponents → ℕ → ℤ → ℝ → Prop where
  | mono (u : Exponents) (a : ℤ) : Sound stride B r u a.natAbs (a * B^(u.key stride)) (a * mon r u)
  | add {d h j z w v u} (l : Sound stride B r d h z v) (s : Sound stride B r d j w u) :
      Sound stride B r d (h+j) (z+w) (v+u)
  | weaken {d e h j z v} (l : Sound stride B r d h z v) (hd : Within d e) (hh : h ≤ j) :
      Sound stride B r e j z v

variable {stride : ℕ} {r : Coord} {d e : Exponents} {j : ℕ} {w : ℤ} {u : ℝ}

theorem Sound.mul (l : Sound stride B r d h z v) (s : Sound stride B r e j w u) :
    Sound stride B r (d.plus e) (h*j) (z*w) (v*u) := by
  induction l with
  | mono a c =>
    induction s with
    | mono b t =>
      have he := Sound.mono (stride:=stride) (B:=B) (r:=r) (a.plus b) (c*t)
      rw [Int.natAbs_mul, show (a.plus b).key stride = a.key stride+b.key stride by
        simp only [Exponents.plus, Exponents.key]; ring, pow_add,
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

theorem Sound.neg (l : Sound stride B r d h z v) : Sound stride B r d h (-z) (-v) := by
  induction l with
  | mono a c =>
    simpa only [Int.natAbs_neg, neg_mul, Int.cast_neg] using
      (Sound.mono (stride:=stride) (B:=B) (r:=r) a (-c))
  | add _ _ ih jh => simpa only [neg_add] using Sound.add ih jh
  | weaken _ hd hh ih => exact .weaken ih hd hh

theorem Sound.sum (l : Sound stride B r d h z v) (s : Sound stride B r e j w u) :
    Sound stride B r (d.maxima e) (h+j) (z+w) (v+u) :=
  .add (.weaken l (by simp [Within,Exponents.maxima]) le_rfl)
    (.weaken s (by simp [Within,Exponents.maxima]) le_rfl)

theorem Sound.to_expansion (p : Sound stride B r d h z v)
    (hd : d.x < stride) (he : d.y < j) :
    Expansion B (fun k => mon r (unkey stride k)) (stride*j) h z v := by
  induction p with
  | mono x a =>
    have hk : x.key stride < stride * j := by
      rw [Exponents.key, add_comm]
      calc
        _ < stride * x.y + stride := Nat.add_lt_add_left hd _
        _ = stride * (x.y+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left stride he
    simpa only [unkey_key hd] using
      (Expansion.mono (B:=B) (n:=stride*j) (f:=fun k => mon r (unkey stride k)) a (x.key stride) hk)
  | add _ _ ih jh => exact .add (ih hd he) (jh hd he)
  | weaken _ hw hh ih => exact .bound (ih (hw.1.trans_lt hd) (hw.2.trans_lt he)) hh

end
end RefinedBMV.Phase7H
