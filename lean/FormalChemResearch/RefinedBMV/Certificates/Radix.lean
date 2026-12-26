module

public import Mathlib

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Radix
open Finset

def base (w : ℕ) := 2^(w+1)

def mask (w n : ℕ) := (2^w-1)*((base w ^ n - 1)/(base w - 1))

theorem base_pos (w : ℕ) : 0 < base w := by unfold base; positivity

theorem mask_step (w n : ℕ) : mask w (n+1) = 2^w-1 + base w * mask w n := by
  have b : 1 < base w := by unfold base; exact one_lt_pow₀ (by decide) (by omega)
  have e (k : ℕ) : (base w ^ k - 1)/(base w - 1) = ∑ i ∈ range k, base w ^ i := by
    rw [← geom_sum_mul_of_one_le b.le,Nat.mul_div_cancel _ (by omega)]
  unfold mask
  rw [e,e,Finset.sum_range_succ',pow_zero]
  simp_rw [pow_succ', ← Finset.mul_sum]
  ring

theorem unpack {w n x : ℕ} (h : x &&& mask w (n+1) = x) :
    x % base w < 2^w ∧ (x / base w) &&& mask w n = x / base w := by
  have h0 : 2^w-1 < base w := by unfold base; rw [pow_succ]; have := Nat.two_pow_pos w; omega
  rw [mask_step] at h
  have r := congrArg (· % base w) h
  have q := congrArg (· / base w) h
  unfold base at h0
  rw [show base w = 2^(w+1) from rfl,Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt h0,Nat.and_two_pow_sub_one_eq_mod] at r
  rw [show base w = 2^(w+1) from rfl,Nat.and_div_two_pow,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt h0,zero_add] at q
  exact ⟨by rw [show base w = 2^(w+1) from rfl,← r]; exact Nat.mod_lt _ (Nat.two_pow_pos _),q⟩

private theorem split_digit {w n x : ℕ} {c q : ℤ} (hc : |c| < (2:ℤ)^w)
    (he : (x:ℤ) = c + (base w:ℤ)*q) (hx : x &&& mask w (n+1) = x) :
    0 ≤ c ∧ ((x/base w:ℕ):ℤ) = q := by
  have h := (unpack hx).1
  have hq : (x:ℤ) = (x%base w:ℕ) + (base w:ℤ) * (x/base w:ℕ) := by
    exact_mod_cast (Nat.mod_add_div x (base w)).symm
  have hb : (base w:ℤ) = 2^w * 2 := by unfold base; push_cast; ring
  have e : (x%base w:ℕ) - c = (base w:ℤ)*(q - (x/base w:ℕ)) := by
    linear_combination he - hq
  have hr : ((x%base w:ℕ):ℤ) < 2^w := by exact_mod_cast h
  obtain ⟨hc1,hc2⟩ := abs_lt.mp hc
  have eq : q - (x/base w:ℕ) = (0:ℤ) := by
    have hn : (0:ℤ) ≤ base w := by positivity
    rcases lt_trichotomy (q - (x/base w:ℕ)) (0:ℤ) with l|l|l
    · have := mul_le_mul_of_nonneg_left (show q - (x/base w:ℕ) ≤ (-1:ℤ) by omega) hn
      omega
    · exact l
    · have := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ q - (x/base w:ℕ) by omega) hn
      omega
  rw [eq,mul_zero] at e
  omega

theorem sign {ι : Type} {s : Finset ι} {w n x : ℕ} {d : ι → ℕ} {c : ι → ℤ}
    (hd : ∀ i ∈ s, d i < n) (hm : ∑ i ∈ s, |c i| < (2:ℤ)^w)
    (he : (x:ℤ) = ∑ i ∈ s, c i * (base w:ℤ)^(d i))
    (hx : x &&& mask w n = x) (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j) :
    0 ≤ ∑ i ∈ s, (c i:ℝ)*v (d i) := by
  classical
  induction n generalizing s x d v with
  | zero =>
    have e : s = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => (Nat.not_lt_zero _ (hd i hi))
    simp [e]
  | succ n ih =>
    let l := s.filter fun i => d i = 0
    let r := s.filter fun i => d i ≠ 0
    have split {R : Type} [AddCommMonoid R] (f : ι → R) :
        ∑ i ∈ s, f i = ∑ i ∈ l, f i + ∑ i ∈ r, f i :=
      (sum_filter_add_sum_filter_not s (fun i => d i = 0) f).symm
    have mass (u : Finset ι) (hu : u ⊆ s) : ∑ i ∈ u, |c i| < (2:ℤ)^w :=
      (sum_le_sum_of_subset_of_nonneg hu fun _ _ _ => abs_nonneg _).trans_lt hm
    have hc := (abs_sum_le_sum_abs c l).trans_lt (mass l (filter_subset _ _))
    have e : (x:ℤ) = ∑ i ∈ l, c i + (base w:ℤ)*(∑ i ∈ r, c i*(base w:ℤ)^(d i-1)) := by
      rw [he,split,mul_sum]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        rw [(mem_filter.mp hi).2,pow_zero,mul_one]
      · refine sum_congr rfl fun i hi => ?_
        have hi' := (mem_filter.mp hi).2
        rw [mul_left_comm,← pow_succ',Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi')]
    obtain ⟨h0,hq⟩ := split_digit hc e hx
    rw [split]
    apply add_nonneg
    · have h0' : (0:ℝ) ≤ ∑ i ∈ l, (c i:ℝ) := by exact_mod_cast h0
      convert mul_nonneg h0' (hv 0) using 1
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    · have h' : ∀ i ∈ r, d i - 1 < n := by
        intro i hi
        obtain ⟨hi,hne⟩ := mem_filter.mp hi
        have := hd i hi
        omega
      refine (ih h' (mass r (filter_subset _ _)) hq (unpack hx).2 (fun j => v (j+1))
        (fun j => hv _)).trans_eq ?_
      exact sum_congr rfl fun i hi => by rw [Nat.sub_add_cancel
        (Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hi).2)]

end FormalChemResearch.RefinedBMV.Radix
