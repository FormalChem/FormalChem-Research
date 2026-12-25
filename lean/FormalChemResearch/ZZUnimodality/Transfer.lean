module

public import FormalChemResearch.ZZUnimodality.BlockGraph
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Algebra.Polynomial.Monic

@[expose] public section
noncomputable section
namespace FormalChemResearch.ZZ.Comb
open Polynomial

structure Top (p : ℕ[X]) (d a : ℕ) : Prop where
  bound : p.natDegree ≤ d
  coeff : p.coeff d = a

variable {p q : ℕ[X]} {d e a b : ℕ}

theorem Top.mul (hp : Top p d a) (hq : Top q e b) : Top (p*q) (d+e) (a*b) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add hp.bound hq.bound),
    by rw [coeff_mul_add_eq_of_natDegree_le hp.bound hq.bound, hp.coeff, hq.coeff]⟩

theorem Top.add (hp : Top p d a) (hq : Top q d b) : Top (p+q) d (a+b) :=
  ⟨(natDegree_add_le _ _).trans (max_le hp.bound hq.bound),
    by rw [coeff_add, hp.coeff, hq.coeff]⟩

theorem Top.cube (hp : Top p d a) : Top (p^3) (3*d) (a^3) := by
  rw [show 3*d = d+d+d by omega, pow_succ, pow_two, pow_succ, pow_two]
  exact (hp.mul hp).mul hp

structure Peak (p : ℕ[X]) (d s : ℕ) : Prop where
  monic : p.Monic
  deg : p.natDegree = d+1
  second : p.nextCoeff = s

theorem Peak.top (hp : Peak p d a) : Top p (d+1) 1 :=
  ⟨hp.deg.le, by rw [← hp.deg, coeff_natDegree, hp.monic.leadingCoeff]⟩

theorem Peak.low (hp : Peak p d a) (hq : Top q d b) : Peak (p+q) d (a+b) := by
  have less : q.natDegree < p.natDegree := by rw [hp.deg]; exact Nat.lt_succ_of_le hq.bound
  have deg := (natDegree_add_eq_left_of_natDegree_lt less).trans hp.deg
  refine ⟨hp.monic.add_of_left (by
    rw [degree_eq_natDegree hp.monic.ne_zero]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr less)), deg, ?_⟩
  have hs := hp.second
  rw [nextCoeff_of_natDegree_pos (by omega), hp.deg, Nat.add_sub_cancel] at hs
  rw [nextCoeff_of_natDegree_pos (by omega), deg, Nat.add_sub_cancel, coeff_add, hs, hq.coeff]

def w : ℕ[X] := X^3 + C 9*X^2 + C 20*X + C 13
def v : ℕ[X] := C 3*X^3 + C 13*X^2 + C 18*X + C 8
def r : ℕ[X] := C 4*X^2 + C 12*X + C 9
def z : ℕ[X] := C 2*X^3 + C 9*X^2 + C 13*X + C 6

theorem weights : Peak w 2 9 ∧ Top v 3 3 ∧ Top r 2 4 ∧ Top z 3 2 := by
  have hw : w.natDegree = 3 := by unfold w; compute_degree!
  refine ⟨⟨?_, hw, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [Monic, leadingCoeff, hw]
    norm_num [w, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C, coeff_X]
  · rw [nextCoeff_of_natDegree_pos (by omega), hw]
    norm_num [w, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C, coeff_X]
  · unfold v; compute_degree!
  · norm_num [v, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_X]
  · unfold r; compute_degree!
  · norm_num [r, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_X]
  · unfold z; compute_degree!
  · norm_num [z, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_X]

def transfer : ℕ → ℕ[X] × ℕ[X]
  | 0 => (X+C 2,1)
  | k+1 => let (f,u) := transfer k
           (f*w + u*v, f*r + u*z)

def model (k : ℕ) := (transfer k).1 ^ 3 + (X+1) * (transfer k).2 ^ 3

theorem leading (k : ℕ) : ∃ s u, Peak (transfer k).1 (3*k) s ∧
    Top (transfer k).2 (3*k) u ∧ s+3*k+13 = 15*2^k ∧ u+4 = 5*2^k := by
  induction k with
  | zero =>
    exact ⟨2,1,⟨monic_X_add_C _, natDegree_X_add_C _, nextCoeff_X_add_C _⟩,
      ⟨by simp [transfer], by simp [transfer]⟩, rfl,rfl⟩
  | succ k ih =>
    obtain ⟨s,u,hf,hu,hs,he⟩ := ih
    obtain ⟨hw,hv,hr,hz⟩ := weights
    have hfw : Peak ((transfer k).1*w) (3*k+3) (s+9) :=
      ⟨hf.monic.mul hw.monic,
        by rw [natDegree_mul hf.monic.ne_zero hw.monic.ne_zero, hf.deg, hw.deg],
        by rw [hf.monic.nextCoeff_mul hw.monic, hf.second, hw.second]⟩
    refine ⟨s+9+u*3,1*4+u*2,?_,?_,?_,?_⟩
    · rw [Nat.mul_succ]
      exact hfw.low (hu.mul hv)
    · rw [Nat.mul_succ]
      exact (hf.top.mul hr).add (hu.mul hz)
    · rw [pow_succ]; omega
    · rw [pow_succ]; omega

theorem tail (k : ℕ) :
    (model k).natDegree = 9*k+3 ∧ (model k).coeff (9*k+3) = 1 ∧
    (model k).coeff (9*k+2)+9*k+39 = 45*2^k ∧
    (5*2^k-4)^3 ≤ (model k).coeff (9*k+1) := by
  obtain ⟨s,u,hf,hu,hs,he⟩ := leading k
  have hp : Peak ((transfer k).1^3) (9*k+2) (3*s) :=
    ⟨hf.monic.pow _, by rw [natDegree_pow, hf.deg]; omega,
      by rw [hf.monic.nextCoeff_pow, hf.second, smul_eq_mul]⟩
  have hx : Top (X+1) 1 1 := ⟨by simp, by rw [coeff_add,coeff_X,coeff_one]; decide⟩
  have hq := hx.mul hu.cube
  rw [show 1+3*(3*k) = 9*k+1 by omega, one_mul] at hq
  have hq' : Top ((X+1)*(transfer k).2^3) (9*k+2) 0 :=
    ⟨by have := hq.bound; omega, coeff_eq_zero_of_natDegree_lt (by have := hq.bound; omega)⟩
  have hm : Peak (model k) (9*k+2) (3*s+0) := hp.low hq'
  refine ⟨hm.deg, hm.top.coeff, ?_, ?_⟩
  · have h := hm.second
    rw [nextCoeff_of_natDegree_pos (by have := hm.deg; omega), hm.deg, Nat.add_sub_cancel] at h
    omega
  · rw [model, coeff_add, hq.coeff, show 5*2^k-4 = u by omega]
    exact Nat.le_add_left _ _

theorem defect (k : ℕ) :
    2^k * (model k).coeff (9*k+2)^2 ≤
      2025 * ((model k).coeff (9*k+1) * (model k).coeff (9*k+3)) := by
  obtain ⟨_,ht,hs,hl⟩ := tail k
  rw [ht, mul_one]
  have ha : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ 2^k * (45*2^k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 2025 * (2^k)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) 3).trans hl)

theorem unbounded (M : ℕ) :
    ∃ k i, M * (model k).coeff (i+1)^2 <
      (model k).coeff i * (model k).coeff (i+2) := by
  let k := 2025*M
  refine ⟨k,9*k+1,?_⟩
  obtain ⟨_,ht,_,hl⟩ := tail k
  have h : 2025*M < 2^k := Nat.lt_two_pow_self
  have pos : 0 < (model k).coeff (9*k+1) :=
    lt_of_lt_of_le (Nat.pow_pos (by omega)) hl
  by_cases hz : (model k).coeff (9*k+2) = 0
  · change M * (model k).coeff (9*k+2)^2 < _ * (model k).coeff (9*k+3)
    simp [hz, ht, pos]
  · apply Nat.lt_of_mul_lt_mul_left (a := 2025)
    rw [← mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (Nat.pos_of_ne_zero hz))).trans_le (defect k)

end FormalChemResearch.ZZ.Comb
