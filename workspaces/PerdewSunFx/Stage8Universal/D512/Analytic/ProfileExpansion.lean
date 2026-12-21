import Stage8Universal.D512.Analytic.ProfileForm
noncomputable section
namespace Stage8Universal.D512.Candidate
open Finset Stage8Universal.Bernstein
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 3000

def weight (n i : ℕ) : ℝ := n.choose i
def blend (m n : ℕ) (a : ℕ → ℕ → ℝ) (x y : ℝ) :=
  value x (fun i => value y (a i) n 0) m 0

theorem expand (f : ℕ → ℝ) (x : ℝ) (n k : ℕ) :
    value x f n k = ∑ i ∈ range (n+1), weight n i * f (k+i) * φ n i x := by
  induction n generalizing k with
  | zero => simp [value,φ,weight]
  | succ n ih =>
    rw [value,mix,ih,ih,mul_sum,mul_sum]
    let g (i : ℕ) := (1-x) * (weight n i * f (k+i) * φ n i x)
    let h (i : ℕ) := x * (weight n i * f (k+1+i) * φ n i x)
    change (∑ i ∈ range (n+1),g i)+(∑ i ∈ range (n+1), h i) = _
    rw [sum_range_succ' g,sum_range_succ h,
      sum_range_succ (n := n+1) (f := fun i => weight (n+1) i * f (k+i) * φ (n+1) i x),
      sum_range_succ' (fun i => weight (n+1) i * f (k+i) * φ (n+1) i x)]
    rw [add_add_add_comm,← sum_add_distrib,add_assoc]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      unfold g h weight φ
      rw [Nat.choose,Nat.cast_add, Nat.succ_sub_succ,
        show n-i = n-(i+1)+1 by omega, show k+1+i=k+(i+1) by omega]
      ring_nf
    · simp [g,h,weight,φ, pow_succ]
      ring_nf

def rect (m n : ℕ) := range (m+1) ×ˢ range (n+1)
def readCoeff (m n : ℕ) (a : ℕ → ℕ → ℤ) (i j : ℕ) :=
  (a i j:ℝ)/(weight m i*weight n j)

theorem of_expansion {m n : ℕ} {a : ℕ → ℕ → ℤ} (x y : ℝ) :
    blend m n (readCoeff m n a) x y =
      ∑ p ∈ rect m n, (a p.1 p.2:ℝ) * φ m p.1 x * φ n p.2 y := by
  rw [blend,expand,rect,sum_product]
  refine sum_congr rfl fun i hi => ?_
  have wi : weight m i ≠ 0 := by
    unfold weight
    exact_mod_cast (Nat.choose_pos (show i ≤ m from Nat.le_of_lt_succ (mem_range.mp hi))).ne'
  rw [expand,Nat.zero_add,mul_sum,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have wj : weight n j ≠ 0 := by
    unfold weight
    exact_mod_cast (Nat.choose_pos (show j ≤ n from Nat.le_of_lt_succ (mem_range.mp hj))).ne'
  rw [Nat.zero_add,readCoeff]
  field_simp

theorem decompose {m n : ℕ} {z C : ℤ} {f : ℝ → ℝ → ℝ} (h : Represents m n z C f) :
    ∃ a : ℕ → ℕ → ℤ, (∀ i j, |a i j| ≤ C) ∧
      z = ∑ j ∈ range (n+1), (∑ i ∈ range (m+1), a i j*X^i)*Y^j ∧
      f = blend m n (readCoeff m n a) := by
  obtain ⟨ι,s,i,j,w,hij,hw,hz,hf⟩ := h
  let a := fun u v => ∑ t ∈ s, if (i t,j t) = (u,v) then w t else 0
  refine ⟨a,?_,?_,?_⟩
  · intro u v
    unfold a
    refine le_trans (abs_sum_le_sum_abs _ _) (le_trans (sum_le_sum ?_) hw)
    intro t _
    split <;> simp
  · have hh : z = ∑ p ∈ rect m n, a p.1 p.2 * X^p.1*Y^p.2 := by
      rw [hz]
      simp only [a,sum_mul]
      rw [sum_comm (s := rect m n)]
      refine sum_congr rfl fun t ht => ?_
      have hmem : (i t,j t) ∈ rect m n := mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (hij t ht).1),mem_range.mpr (Nat.lt_succ_of_le (hij t ht).2)⟩
      rw [sum_eq_single_of_mem _ hmem]
      · simp
      · intro p _ hne
        simp [Ne.symm hne]
    rw [hh,rect,sum_product,sum_comm (s := range (m+1))]
    simp only [sum_mul]
  · funext x y
    rw [hf,of_expansion]
    simp only [a,Int.cast_sum,sum_mul]
    rw [sum_comm (s := rect m n)]
    refine sum_congr rfl fun t ht => ?_
    have hh : (i t,j t) ∈ rect m n := mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (hij t ht).1),mem_range.mpr (Nat.lt_succ_of_le (hij t ht).2)⟩
    rw [sum_eq_single_of_mem _ hh]
    · simp
    · intro p _ hne
      simp [Ne.symm hne]

end Stage8Universal.D512.Candidate
