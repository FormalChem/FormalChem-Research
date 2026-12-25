module

public import FormalChemResearch.RefinedBMV.Certificates.Radix

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Radix
open Finset

structure Format where
  bits : ℕ
  stride : ℕ
  height : ℕ

structure Packed where
  raw : ℤ
  mass : ℕ
  dx : ℕ
  dy : ℕ

def atom (f : Format) (c : ℤ) (i j : ℕ) : Packed :=
  ⟨c * (base f.bits:ℤ)^(i+f.stride*j),c.natAbs,i,j⟩

def plus (p q : Packed) : Packed :=
  ⟨p.raw+q.raw,p.mass+q.mass,max p.dx q.dx,max p.dy q.dy⟩

def times (p q : Packed) : Packed :=
  ⟨p.raw*q.raw,p.mass*q.mass,p.dx+q.dx,p.dy+q.dy⟩

def accept (f : Format) (p : Packed) : Bool :=
  decide (p.dx < f.stride ∧ p.dy < f.height ∧ p.mass < 2^f.bits ∧ 0 ≤ p.raw ∧
    p.raw.toNat &&& mask f.bits (f.stride*f.height) = p.raw.toNat)

def Represents (f : Format) (p : Packed) (x y v : ℝ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (a b : ι → ℕ) (c : ι → ℤ),
    (∀ i ∈ s, a i ≤ p.dx ∧ b i ≤ p.dy) ∧
    p.raw = ∑ i ∈ s, c i * (base f.bits:ℤ)^(a i+f.stride*b i) ∧
    (p.mass:ℤ) = ∑ i ∈ s, |c i| ∧
    v = ∑ i ∈ s, (c i:ℝ)*x^(a i)*y^(b i)

variable {f : Format} {p q : Packed} {x y v u : ℝ}

theorem atom_rep (f : Format) (x y : ℝ) (c : ℤ) (i j : ℕ) :
    Represents f (atom f c i j) x y (c*x^i*y^j) := by
  refine ⟨Unit,univ,fun _ => i,fun _ => j,fun _ => c,?_⟩
  simp [atom]

theorem Represents.add (hp : Represents f p x y v) (hq : Represents f q x y u) :
    Represents f (plus p q) x y (v+u) := by
  obtain ⟨ι,s,a,b,c,h,e,l,rfl⟩ := hp
  obtain ⟨κ,t,g,j,k,h',e',l',rfl⟩ := hq
  refine ⟨ι ⊕ κ,s.disjSum t,Sum.elim a g,Sum.elim b j,Sum.elim c k,?_,?_⟩
  · rintro (i|i) hi
    · obtain ⟨h₁,h₂⟩ := h i (by simpa using hi)
      exact ⟨h₁.trans (le_max_left _ _),h₂.trans (le_max_left _ _)⟩
    · obtain ⟨h₁,h₂⟩ := h' i (by simpa using hi)
      exact ⟨h₁.trans (le_max_right _ _),h₂.trans (le_max_right _ _)⟩
  · simp [plus,sum_disjSum,e,e',l,l']

theorem Represents.mul (hp : Represents f p x y v) (hq : Represents f q x y u) :
    Represents f (times p q) x y (v*u) := by
  obtain ⟨ι,s,a,b,c,h,e,l,rfl⟩ := hp
  obtain ⟨κ,t,g,j,k,h',e',l',rfl⟩ := hq
  refine ⟨ι × κ,s ×ˢ t,fun i => a i.1+g i.2,fun i => b i.1+j i.2,fun i => c i.1*k i.2,?_,?_,?_,?_⟩
  · rintro ⟨i,o⟩ hi
    obtain ⟨hs,ht⟩ := mem_product.mp hi
    exact ⟨Nat.add_le_add (h i hs).1 (h' o ht).1,Nat.add_le_add (h i hs).2 (h' o ht).2⟩
  · simp only [times,e,e',sum_mul_sum,sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun o _ => ?_
    rw [Nat.mul_add]
    simp only [pow_add]
    ring
  · simp only [times,Nat.cast_mul,l,l',sum_mul_sum,sum_product,abs_mul]
  · simp only [sum_mul_sum,sum_product,Int.cast_mul,pow_add]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem sound (hp : Represents f p x y v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ok : accept f p = true) : 0 ≤ v := by
  obtain ⟨ι,s,a,b,c,h,e,l,rfl⟩ := hp
  unfold accept at ok
  obtain ⟨hd,he,hm,hr,maskOk⟩ := of_decide_eq_true ok
  have ht : ∀ i ∈ s, a i+f.stride*b i < f.stride*f.height := by
    intro i hi
    have hg := Nat.mul_le_mul_left f.stride ((h i hi).2.trans_lt he)
    rw [Nat.mul_succ] at hg
    have := (h i hi).1.trans_lt hd
    omega
  have mass : ∑ i ∈ s, |c i| < (2:ℤ)^f.bits := by rw [← l]; exact_mod_cast hm
  have raw : (p.raw.toNat:ℤ) = p.raw := Int.toNat_of_nonneg hr
  refine (sign ht mass (raw.trans e) maskOk (fun i => x^(i%f.stride)*y^(i/f.stride))
    (fun _ => by positivity)).trans_eq ?_
  refine sum_congr rfl fun i hi => ?_
  have hi' := (h i hi).1.trans_lt hd
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi',Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hi',zero_add,mul_assoc]

end FormalChemResearch.RefinedBMV.Radix
