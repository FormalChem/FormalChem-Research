module

public import FormalChemResearch.PerdewSunFx.PackedScore


public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 300000

namespace Replay
open Blocks Partition

noncomputable section

@[expose] def mono (x y : ℝ) (m n i j : ℕ) :=
  x^i * (1-x)^(m-i) * y^j * (1-y)^(n-j)

/-- A finite sum represented both at the integer evaluation point and
at the physical point. The exponent bounds the sum of absolute coefficients. -/
@[expose] def Form (x y : ℝ) (m n b : ℕ) (z : ℤ) (v : ℝ) :=
  ∃ (ι : Type) (s : Finset ι) (i j : ι → ℕ) (c : ι → ℤ),
    (∀ k ∈ s, i k ≤ m ∧ j k ≤ n) ∧
    (∑ k ∈ s, |c k|) ≤ 2^b ∧
    z = ∑ k ∈ s, c k * X^(i k) * Y^(j k) ∧
    v = ∑ k ∈ s, (c k:ℝ)*mono x y m n (i k) (j k)

namespace Form
variable {x y v u : ℝ} {m n a b d e : ℕ} {z w : ℤ}

theorem term {i j : ℕ} (hi : i ≤ m) (hj : j ≤ n) (hz : |z| ≤ 2^a) :
    Form x y m n a (z*X^i*Y^j) ((z:ℝ)*mono x y m n i j) := by
  refine ⟨Unit,{()},fun _ => i,fun _ => j,fun _ => z,?_⟩
  simp [hi,hj,hz]

theorem const (hz : |z| ≤ 2^a) : Form x y 0 0 a z z := by
  simpa [mono] using term (x:=x) (y:=y) (Nat.le_refl 0) (Nat.le_refl 0) hz

theorem relax (h : Form x y m n a z v) (le : a ≤ b) : Form x y m n b z v := by
  obtain ⟨ι,s,i,j,c,hi,hc,hz,hv⟩ := h
  exact ⟨ι,s,i,j,c,hi,hc.trans (pow_le_pow_right₀ (by norm_num) le),hz,hv⟩

theorem add (h : Form x y m n a z v) (g : Form x y m n b w u) :
    Form x y m n (max a b+1) (z+w) (v+u) := by
  obtain ⟨ι,s,i,j,c,hi,hc,hz,hv⟩ := h
  obtain ⟨κ,t,k,l,f,hk,hf,hw,hu⟩ := g
  refine ⟨ι ⊕ κ,s.disjSum t,Sum.elim i k,Sum.elim j l,Sum.elim c f,?_,?_,?_,?_⟩
  · intro p hp
    rcases mem_disjSum.mp hp with ⟨r,hr,rfl⟩|⟨r,hr,rfl⟩
    · exact hi r hr
    · exact hk r hr
  · rw [sum_disjSum,pow_succ,mul_two]
    exact add_le_add (hc.trans (pow_le_pow_right₀ (by norm_num) (le_max_left _ _)))
      (hf.trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _)))
  · rw [sum_disjSum,hz,hw];rfl
  · rw [sum_disjSum,hv,hu];rfl

theorem neg (h : Form x y m n a z v) : Form x y m n a (-z) (-v) := by
  obtain ⟨ι,s,i,j,c,hi,hc,hz,hv⟩ := h
  exact ⟨ι,s,i,j,fun k => -c k,hi,by simpa using hc,by simp [hz],by simp [hv]⟩

theorem sub (h : Form x y m n a z v) (g : Form x y m n b w u) :
    Form x y m n (max a b+1) (z-w) (v-u) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem mul (h : Form x y m n a z v) (g : Form x y d e b w u) :
    Form x y (m+d) (n+e) (a+b) (z*w) (v*u) := by
  obtain ⟨ι,s,i,j,c,hi,hc,hz,hv⟩ := h
  obtain ⟨κ,t,k,l,f,hk,hf,hw,hu⟩ := g
  refine ⟨ι × κ,s ×ˢ t,fun p => i p.1+k p.2,fun p => j p.1+l p.2,
    fun p => c p.1*f p.2,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hs,ht⟩ := mem_product.mp hp
    exact ⟨Nat.add_le_add (hi _ hs).1 (hk _ ht).1,Nat.add_le_add (hi _ hs).2 (hk _ ht).2⟩
  · rw [sum_product,pow_add]
    simp only [abs_mul,← mul_sum,← sum_mul]
    exact mul_le_mul hc hf (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  · rw [sum_product,hz,hw,sum_mul_sum]
    refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
    simp only [pow_add]; ring
  · rw [sum_product,hv,hu,sum_mul_sum]
    refine sum_congr rfl fun r hr => sum_congr rfl fun t ht => ?_
    obtain ⟨hi₁,hi₂⟩ := hi r hr
    obtain ⟨hk₁,hk₂⟩ := hk t ht
    simp only [mono,show m+d-(i r+k t)=m-i r+(d-k t) by omega,
      show n+e-(j r+l t)=n-j r+(e-l t) by omega,pow_add,Int.cast_mul]
    ring

theorem pow (h : Form x y m n a z v) (k : ℕ) :
    Form x y (m*k) (n*k) (a*k) (z^k) (v^k) := by
  induction k with
  | zero => simpa using (const (x:=x) (y:=y) (z:=1) (a:=0) (by norm_num))
  | succ k ih => simp only [Nat.mul_succ,pow_succ]; exact ih.mul h

end Form
end

end Replay

end FormalChemResearch.PerdewSunFx.D128
