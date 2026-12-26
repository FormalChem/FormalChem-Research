module

public import FormalChemResearch.RefinedBMV.Certificates.Radix

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Stream
open Radix Finset

/-- Linear images of an integer word, with a bound on the sum of absolute coefficients. -/
structure Code where
  word : ℤ
  mass : ℕ

def radix : ℤ := base 79

def unitCode : Code := ⟨1,1⟩
def shift (k : ℕ) (p : Code) : Code := ⟨p.word * radix^k,p.mass⟩
def scale (a : ℤ) (p : Code) : Code := ⟨a*p.word,a.natAbs*p.mass⟩
def add (p q : Code) : Code := ⟨p.word+q.word,p.mass+q.mass⟩
def sub (p q : Code) : Code := add p (scale (-1) q)

noncomputable section

def Rep (f : ℕ → ℝ) (p : Code) (v : ℕ → ℝ) :=
  ∃ (ι : Type) (s : Finset ι) (c : ι → ℤ) (d : ι → ℕ),
    p.word = ∑ i ∈ s, c i * radix ^ d i ∧
    (p.mass:ℤ) = ∑ i ∈ s, |c i| ∧
    ∀ k, v k = ∑ i ∈ s, (c i:ℝ)*f (k+d i)

variable {f u v : ℕ → ℝ} {p q : Code}

theorem origin (f : ℕ → ℝ) : Rep f unitCode f := by
  refine ⟨Unit,univ,fun _ => 1,fun _ => 0,?_⟩
  simp [unitCode]

theorem Rep.shifted (h : Rep f p u) (a : ℕ) :
    Rep f (shift a p) (fun k => u (k+a)) := by
  obtain ⟨ι,s,c,d,e,m,h⟩ := h
  refine ⟨ι,s,c,fun i => d i+a,?_,m,fun k => ?_⟩
  · simp [shift,e,sum_mul,pow_add,mul_assoc]
  · simp_rw [h,add_assoc,add_comm a]

theorem Rep.scaled (h : Rep f p u) (a : ℤ) :
    Rep f (scale a p) (fun k => a*u k) := by
  obtain ⟨ι,s,c,d,e,m,h⟩ := h
  refine ⟨ι,s,fun i => a*c i,d,?_,?_,fun k => ?_⟩
  · simp [scale,e,mul_sum,mul_assoc]
  · simp [scale,m,mul_sum,abs_mul]
  · simp [h,mul_sum,mul_assoc]

theorem Rep.plus (h : Rep f p u) (g : Rep f q v) :
    Rep f (add p q) (fun k => u k + v k) := by
  obtain ⟨ι,s,c,d,e,m,h⟩ := h
  obtain ⟨κ,t,a,b,r,n,g⟩ := g
  refine ⟨ι ⊕ κ,s.disjSum t,Sum.elim c a,Sum.elim d b,?_⟩
  simp [add,e,r,m,n,h,g,sum_disjSum]

theorem Rep.minus (h : Rep f p u) (g : Rep f q v) :
    Rep f (sub p q) (fun k => u k - v k) := by
  simpa [sub,sub_eq_add_neg] using h.plus (g.scaled (-1))

theorem Rep.zero (h : Rep f p u) (he : p.word = 0) (hm : p.mass < 2^79) :
    u 0 = 0 := by
  obtain ⟨ι,s,c,d,e,m,h⟩ := h
  have hd : ∀ i ∈ s, d i < s.sup d + 1 := fun i hi =>
    Nat.lt_succ_of_le (le_sup hi)
  have mass : ∑ i ∈ s, |c i| < (2:ℤ)^79 := by rw [← m]; exact_mod_cast hm
  have word : ((0:ℕ):ℤ) = ∑ i ∈ s, c i * (base 79:ℤ)^d i := he.symm.trans e
  have valid : 0 &&& mask 79 (s.sup d+1) = 0 := by simp
  have vanish (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) : ∑ i ∈ s, (c i:ℝ)*g (d i) = 0 := by
    have neg := sign (c := fun i => -c i) hd (by simpa using mass)
      (x := 0) (by simpa using congrArg Neg.neg word) valid g hg
    apply le_antisymm _ (sign hd mass word valid g hg)
    simpa [sum_neg_distrib] using neg
  rw [h]
  simp only [zero_add]
  have eq (i : ι) : (c i:ℝ)*f (d i) =
      c i * max (f (d i)) 0 - c i * max (-f (d i)) 0 := by
    rw [← mul_sub,max_zero_sub_max_neg_zero_eq_self]
  simp_rw [eq]
  rw [sum_sub_distrib,vanish (fun i => max (f i) 0) (fun _ => le_max_right _ _),
    vanish (fun i => max (-f i) 0) (fun _ => le_max_right _ _),sub_zero]

theorem Rep.unique (h : Rep f p u) (g : Rep f q v)
    (he : p.word = q.word) (hm : p.mass + q.mass < 2^79) : u 0 = v 0 := by
  exact sub_eq_zero.mp ((h.minus g).zero (by simp [sub,add,scale,he])
    (by simpa [sub,add,scale] using hm))

end
end FormalChemResearch.RefinedBMV.Stream
