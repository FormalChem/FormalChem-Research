module

public import Mathlib
public import FormalChemResearch.CoupledCluster.Excess
public import FormalChemResearch.CoupledCluster.Occupation

@[expose] public section
noncomputable section

namespace FormalChemResearch.CCSD
open MvPolynomial
open FormalChem.QuantumChemistry.CoupledCluster (Occupation)

abbrev Occ (d k : ℕ) := {s : Occupation d // Finset.card s = k}
abbrev Exc (d v k : ℕ) := Prod (Occ d k) (Occ v k)
abbrev Var (d v : ℕ) := Sum (Exc d v 1) (Exc d v 2)
abbrev EqIndex (d v : ℕ) := Σ k : ↥(Finset.Icc 3 (min d v)), Exc d v k
abbrev Poly (K : Type*) (d v : ℕ) [CommRing K] := MvPolynomial (Var d v) K

def ccsdVars (d v : ℕ) := d*v + Nat.choose d 2 * Nat.choose v 2
def ccsdEqs (d v : ℕ) := Finset.sum (Finset.Icc 3 (min d v)) fun k => d.choose k * v.choose k

theorem card_exc (d v k : ℕ) : Fintype.card (Exc d v k) = d.choose k * v.choose k := by
  simp [Exc, Occ, Occupation, Fintype.card_finset_len]

theorem card_var (d v : ℕ) : Fintype.card (Var d v) = ccsdVars d v := by
  rw [Fintype.card_sum, card_exc, card_exc]
  simp [ccsdVars]

theorem card_eqIndex (d v : ℕ) : Fintype.card (EqIndex d v) = ccsdEqs d v := by
  rw [Fintype.card_sigma]
  simp_rw [card_exc]
  exact Finset.sum_finset_coe (fun k => d.choose k * v.choose k) _

variable {d v p q : ℕ}

def weight : Var d v → ℕ
  | .inl _ => 1
  | .inr _ => 2

def invCount {n : ℕ} (I J : Occupation n) := CoupledCluster.inversions I J

def inside {k : ℕ} (a : Exc d v p) (z : Exc d v k) : Prop :=
  And (a.1.val ⊆ z.1.val) (a.2.val ⊆ z.2.val)

instance {k : ℕ} (a : Exc d v p) (z : Exc d v k) : Decidable (inside a z) := by
  unfold inside
  infer_instance

def complement {m k : ℕ} (a : Occ m p) (z : Occ m k)
    (h : a.val ⊆ z.val) (hk : k = p + q) : Occ m q :=
  ⟨z.val \ a.val, by rw [Finset.card_sdiff_of_subset h, z.property, a.property, hk]; omega⟩

def rest {k : ℕ} (a : Exc d v p) (z : Exc d v k) (h : inside a z) (hk : k = p + q) :
    Exc d v q := (complement a.1 z.1 h.1 hk, complement a.2 z.2 h.2 hk)

def crossings (a : Exc d v p) (b : Exc d v q) : ℕ :=
  (invCount a.1.val b.1.val) + (invCount a.2.val b.2.val)

def phase {k : ℕ} (z : Exc d v k) :=
  Finset.sum z.1.val Fin.val - Nat.choose k 2 + k * (d - k)

variable {R : Type*} [CommRing R]

def wedge {k : ℕ} (hk : k = p + q) (A : Exc d v p → R) (B : Exc d v q → R)
    (z : Exc d v k) : R :=
  ∑ a, if h : inside a z then
    (-1 : R) ^ crossings a (rest a z h hk) * (A a * B (rest a z h hk)) else 0

theorem map_wedge {T : Type*} [CommRing T] (f : R →+* T)
    {k : ℕ} (hk : k = p + q) (A : Exc d v p → R) (B : Exc d v q → R)
    (z : Exc d v k) :
    f (wedge hk A B z) = wedge hk (f ∘ A) (f ∘ B) z := by
  unfold wedge
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  split <;> simp

theorem wedge_zero_left {k : ℕ} (hk : k = p + q) (A : Exc d v p → R)
    (B : Exc d v q → R) (z : Exc d v k) (h : ∀ a, A a = 0) :
    wedge hk A B z = 0 := by simp [wedge, h]

theorem wedge_zero_right {k : ℕ} (hk : k = p + q) (A : Exc d v p → R)
    (B : Exc d v q → R) (z : Exc d v k) (h : ∀ b, B b = 0) :
    wedge hk A B z = 0 := by simp [wedge, h]

variable (K : Type*) [Field K]

def S : Exc d v 1 → Poly K d v := fun a => X (Sum.inl a)
def D : Exc d v 2 → Poly K d v := fun a => X (Sum.inr a)

def exterior (d v : ℕ) : (k : ℕ) → Exc d v k → Poly K d v
  | 0, _ => 1
  | 1, i => S K i
  | k+2, z =>
    C ((k + 2 : K)⁻¹) * (wedge (by omega) (S K) (exterior d v (k+1)) z -
      C 2 * wedge (by omega) (D K) (exterior d v k) z)

def ccsdEquations (d v : ℕ) (i : EqIndex d v) :=
  C ((-1 : K) ^ phase i.snd) * exterior K d v i.fst i.snd

def ccsdIdeal (d v : ℕ) : Ideal (Poly K d v) :=
  Ideal.span (Set.range (ccsdEquations K d v))
def ccsdZeroLocus (d v : ℕ) : Set (Var d v → K) := zeroLocus K (ccsdIdeal K d v)
theorem mem_ccsdZeroLocus (x : Var d v → K) :
    x ∈ ccsdZeroLocus K d v ↔ ∀ i, eval x (ccsdEquations K d v i) = 0 := by
  rw [ccsdZeroLocus, ccsdIdeal, zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_range, aeval_eq_eval]

theorem mem_iff_exterior (x : Var d v → K) :
    x ∈ ccsdZeroLocus K d v ↔
      ∀ k, 3 ≤ k → ∀ z : Exc d v k, eval x (exterior K d v k z) = 0 := by
  rw [mem_ccsdZeroLocus]
  simp only [ccsdEquations, map_mul, eval_C, mul_eq_zero,
    pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)), false_or]
  constructor
  · intro h k hk z
    have hd := Finset.card_le_univ z.1.val
    have hv := Finset.card_le_univ z.2.val
    rw [z.1.property, Fintype.card_fin] at hd
    rw [z.2.property, Fintype.card_fin] at hv
    exact h ⟨⟨k, Finset.mem_Icc.mpr ⟨hk, le_min hd hv⟩⟩, z⟩
  · exact fun h i => h i.1 (Finset.mem_Icc.mp i.1.property).1 i.2

theorem wedge_weighted {k : ℕ} (hk : k = p + q) (A : Exc d v p → Poly K d v)
    (B : Exc d v q → Poly K d v) (z : Exc d v k)
    (ha : ∀ a, IsWeightedHomogeneous weight (A a) p)
    (hb : ∀ b, IsWeightedHomogeneous weight (B b) q) :
    IsWeightedHomogeneous weight (wedge hk A B z) k := by
  apply IsWeightedHomogeneous.sum
  intro a _
  split
  · rename_i h
    let b := rest a z h hk
    have hm := ((ha a).mul (hb b)).C_mul ((-1 : K) ^ crossings a b)
    rw [map_pow, map_neg, map_one, ← hk] at hm
    exact hm
  · exact isWeightedHomogeneous_zero K _ _

theorem exterior_weighted (k : ℕ) (z : Exc d v k) :
    IsWeightedHomogeneous weight (exterior K d v k z) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rw [exterior]; exact isWeightedHomogeneous_one K _
    | 1 => rw [exterior]; exact isWeightedHomogeneous_X K weight (Sum.inl z)
    | n+2 =>
      rw [exterior]
      apply IsWeightedHomogeneous.C_mul
      apply IsWeightedHomogeneous.sub
      · exact wedge_weighted K _ _ _ _ (fun a => isWeightedHomogeneous_X K weight (Sum.inl a))
          (ih (n+1) (by omega))
      · apply IsWeightedHomogeneous.C_mul
        exact wedge_weighted K _ _ _ _ (fun a => isWeightedHomogeneous_X K weight (Sum.inr a))
          (ih n (by omega))

theorem ccsd_weighted_homogeneous (d v : ℕ) (i : EqIndex d v) :
    IsWeightedHomogeneous weight (ccsdEquations K d v i) i.1.val :=
  (exterior_weighted K _ i.2).C_mul _

theorem eval_exterior_step (x : Var d v → K) (k : ℕ) (z : Exc d v (k+2)) :
    eval x (exterior K d v (k+2) z) =
      (k + 2 : K)⁻¹ *
       (wedge (show k+2 = 1+(k+1) by omega) (x ∘ Sum.inl)
          (eval x ∘ exterior K d v (k+1)) z -
        2 * wedge (show k+2 = 2+k by omega) (x ∘ Sum.inr)
          (eval x ∘ exterior K d v k) z) := by
  rw [exterior, map_mul, eval_C, map_sub, map_mul, eval_C, map_wedge, map_wedge]
  simp [Function.comp_def, S, D]

theorem zero_mem (d v : ℕ) : (0 : Var d v → K) ∈ ccsdZeroLocus K d v := by
  rw [mem_iff_exterior]
  intro k hk z
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
  rw [add_comm] at hn
  subst k
  rw [eval_exterior_step]
  simp [wedge]

end FormalChemResearch.CCSD
