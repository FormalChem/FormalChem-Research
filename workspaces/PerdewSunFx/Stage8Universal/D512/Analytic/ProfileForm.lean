import Stage8Universal.D512.Core.ProfileSign
import Stage8Universal.D512.Analytic.BasicTree

noncomputable section
namespace Stage8Universal.D512.Candidate
open Finset Stage8Universal.Bernstein
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 3000

def φ (n i : ℕ) (x : ℝ) := (1-x)^(n-i)*x^i

/-- A finite expansion with integral coefficients in the homogeneous
    Bernstein basis. The same terms give the packed value z and the
    real function f. C bounds their total absolute mass. -/
def Represents (m n : ℕ) (z : ℤ) (C : ℤ) (f : ℝ → ℝ → ℝ) :=
  ∃ (ι : Type) (s : Finset ι) (i j : ι → ℕ) (a : ι → ℤ),
    (∀ k ∈ s, i k ≤ m ∧ j k ≤ n) ∧ (∑ k ∈ s, |a k|) ≤ C ∧
    z = (∑ k ∈ s, a k * X^(i k)*Y^(j k)) ∧
    ∀ x y, f x y = ∑ k ∈ s, (a k:ℝ)*φ m (i k) x*φ n (j k) y

variable {m n p q : ℕ} {z w A B : ℤ} {f g : ℝ → ℝ → ℝ}

theorem Represents.relax (h : Represents m n z A f) (e : A ≤ B) :
    Represents m n z B f := by
  obtain ⟨ι,s,i,j,a,hi,ha,hz,hf⟩ := h
  exact ⟨ι,s,i,j,a,hi,ha.trans e,hz,hf⟩

theorem Represents.add (h : Represents m n z A f) (h' : Represents m n w B g) :
    Represents m n (z+w) (A+B) (fun x y => f x y + g x y) := by
  obtain ⟨ι,s,i,j,a,hi,ha,hz,hf⟩ := h
  obtain ⟨κ,t,k,l,b,hk,hb,hw,hg⟩ := h'
  refine ⟨ι ⊕ κ,s.disjSum t,Sum.elim i k,Sum.elim j l,Sum.elim a b,?_,?_,?_,?_⟩
  · rintro (v|v) hv
    · exact hi _ (by simpa using hv)
    · exact hk _ (by simpa using hv)
  · rw [sum_disjSum]
    exact add_le_add ha hb
  · rw [sum_disjSum,hz,hw]
    rfl
  · intro x y
    dsimp only
    rw [sum_disjSum,hf,hg]
    rfl

theorem Represents.neg (h : Represents m n z A f) :
    Represents m n (-z) A (fun x y => -f x y) := by
  obtain ⟨ι,s,i,j,a,hi,ha,hz,hf⟩ := h
  refine ⟨ι,s,i,j,fun k => -a k,hi,by simpa only [abs_neg] using ha,?_,?_⟩
  · simp only [neg_mul,sum_neg_distrib,hz]
  · intro x y
    simp only [Int.cast_neg,neg_mul,sum_neg_distrib,hf]

theorem Represents.sub (h : Represents m n z A f) (h' : Represents m n w B g) :
    Represents m n (z-w) (A+B) (fun x y => f x y - g x y) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem φ_mul {i j m n : ℕ} (hi : i ≤ m) (hj : j ≤ n) (x : ℝ) :
    φ (m+n) (i+j) x = φ m i x * φ n j x := by
  simp only [φ, show m+n-(i+j) = m-i+(n-j) by omega,pow_add]
  ring

theorem Represents.mul (h : Represents m n z A f) (h' : Represents p q w B g) :
    Represents (m+p) (n+q) (z*w) (A*B) (fun x y => f x y * g x y) := by
  obtain ⟨ι,s,i,j,a,hi,ha,hz,hf⟩ := h
  obtain ⟨κ,t,k,l,b,hk,hb,hw,hg⟩ := h'
  refine ⟨ι × κ,s ×ˢ t,fun v => i v.1 + k v.2,fun v => j v.1+l v.2,
    fun v => a v.1 * b v.2,?_,?_,?_,?_⟩
  · rintro ⟨u,v⟩ huv
    obtain ⟨hs,ht⟩ := mem_product.mp huv
    exact ⟨Nat.add_le_add (hi u hs).1 (hk v ht).1,Nat.add_le_add (hi u hs).2 (hk v ht).2⟩
  · rw [sum_product]
    simp only [abs_mul,← mul_sum,← sum_mul]
    exact mul_le_mul ha hb (by positivity) ((by positivity : 0 ≤ ∑ k ∈ s, |a k|).trans ha)
  · rw [hz,hw,sum_product,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    simp only [pow_add]
    ring
  · intro x y
    dsimp only
    rw [hf,hg,sum_product,sum_mul]
    refine sum_congr rfl fun u hu => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v hv => ?_
    simp only [Int.cast_mul,φ_mul (hi u hu).1 (hk v hv).1,φ_mul (hi u hu).2 (hk v hv).2]
    ring

theorem constant (c : ℤ) : Represents 0 0 c |c| (fun _ _ => (c:ℝ)) := by
  refine ⟨Unit,{()},fun _ => 0,fun _ => 0,fun _ => c,?_⟩
  simp [φ]

theorem Represents.pow (h : Represents m n z A f) (k : ℕ) :
    Represents (m*k) (n*k) (z^k) (A^k) (fun x y => f x y ^ k) := by
  induction k with
  | zero => simpa using constant 1
  | succ k ih => simpa only [Nat.mul_succ,pow_succ] using ih.mul h

theorem mono (i j : ℕ) (hi : i ≤ m) (hj : j ≤ n) (c : ℤ) :
    Represents m n (c*X^i*Y^j) |c| (fun x y => (c:ℝ)*φ m i x*φ n j y) := by
  refine ⟨Unit,{()},fun _ => i,fun _ => j,fun _ => c,?_⟩
  simp [hi,hj]

end Stage8Universal.D512.Candidate
