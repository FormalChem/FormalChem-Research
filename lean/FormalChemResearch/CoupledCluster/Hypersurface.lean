module

public import FormalChemResearch.CoupledCluster.CCD
public import FormalChemResearch.CoupledCluster.Excess
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster
open MvPolynomial

variable {K : Type*} [Field K] {σ : Type*}

theorem hypersurface_upper [Fintype σ] (I : Ideal (MvPolynomial σ K))
    {f : MvPolynomial σ K} (hf : f ∈ I) (hne : f ≠ 0) :
    reducedDim I + 1 ≤ Fintype.card σ := by
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hne)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card] at h
  refine le_trans (add_le_add_left ?_ 1) h
  unfold reducedDim
  rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]
  exact Order.krullDim_le_of_strictMono (Set.inclusion
    (PrimeSpectrum.zeroLocus_anti_mono_ideal (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf))))
      (fun _ _ hlt => hlt)

variable {d v p q k : ℕ}

theorem eval_wedge (t : σ → K) (A : Exc d v p → MvPolynomial σ K)
    (B : Exc d v q → MvPolynomial σ K) (z : Exc d v k) :
    eval t (wedge A B z) = wedge (fun i => eval t (A i)) (fun j => eval t (B j)) z := by
  simp [wedge, map_sum, apply_ite (eval t)]

private def point (a : Exc d v p) : Exc d v p → K := by
  classical
  exact fun i => if i = a then 1 else 0

private theorem point_product (a : Exc d v p) (b : Exc d v q) (z : Exc d v k) :
    wedge (point a) (point b) z =
      (by classical exact if merge a b z then
        (-1 : K)^(inversions a.1.val b.1.val + inversions a.2.val b.2.val) else 0 : K) := by
  classical
  unfold wedge
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp [point]
  · intro i _ hi
    simp [point, hi]
  · simp
  · intro i _ hi
    simp [point, hi]
  · simp

private theorem expand (A B : Exc d v p → K) (z : Exc d v k) :
    wedge (A+B) (A+B) z = wedge A A z + wedge A B z + wedge B A z + wedge B B z := by
  simp only [wedge, Pi.add_apply, mul_add, add_mul, ite_add_zero, Finset.sum_add_distrib]
  ring

private def a4 : Exc 4 4 2 := (⟨{0,1}, by rw [Set.powersetCard.mem_iff]; decide⟩, ⟨{0,1}, by rw [Set.powersetCard.mem_iff]; decide⟩)
private def b4 : Exc 4 4 2 := (⟨{2,3}, by rw [Set.powersetCard.mem_iff]; decide⟩, ⟨{2,3}, by rw [Set.powersetCard.mem_iff]; decide⟩)
private def z4 : Exc 4 4 4 := (⟨Finset.univ, by rw [Set.powersetCard.mem_iff]; decide⟩, ⟨Finset.univ, by rw [Set.powersetCard.mem_iff]; decide⟩)

theorem z48_ccd [CharZero K] :
    reducedDim (CCD.locus 4 4 K) + 1 = 36 := by
  have lo := CCD.expected_lower 4 4 K
  have ne : (CCD.quadric z4 : MvPolynomial (Exc 4 4 2) K) ≠ 0 := by
    intro h
    have e := congrArg (eval (point a4 + point b4 : Exc 4 4 2 → K)) h
    rw [CCD.quadric, map_mul, eval_C, eval_wedge, map_zero] at e
    simp only [eval_X] at e
    rw [expand] at e
    simp only [point_product, a4, b4, z4, merge, inversions] at e
    norm_num [Finset.disjoint_left, Fin.forall_fin_succ] at e
    norm_num [show ({2,0,1,3} : Finset (Fin 4)) = Finset.univ by decide,
      show ({0,2,3,1} : Finset (Fin 4)) = Finset.univ by decide] at e
  have hi := hypersurface_upper (CCD.locus 4 4 K) (Ideal.subset_span ⟨z4, rfl⟩) ne
  rw [card_exc] at hi
  norm_num [Nat.choose] at hi lo
  exact le_antisymm hi lo

private def a3 : Exc 3 3 1 := (⟨{0}, by simp⟩, ⟨{0}, by simp⟩)
private def b3 : Exc 3 3 2 := (⟨{1,2}, by rw [Set.powersetCard.mem_iff]; decide⟩,
  ⟨{1,2}, by rw [Set.powersetCard.mem_iff]; decide⟩)
private def z3 : Exc 3 3 3 := (⟨Finset.univ, by simp⟩, ⟨Finset.univ, by simp⟩)

private theorem z36_nonzero [CharZero K] : (coefficient 3 z3 : Poly 3 3 K) ≠ 0 := by
  let t : Var 3 3 → K := Sum.elim (point a3) (point b3)
  have e1 : (fun i => eval t (single i)) = point a3 := by
    funext i
    simp [single, t]
  have ed : (fun i => eval t (double i)) = point b3 := by
    funext i
    simp [double, t]
  have e2 : (fun i => eval t (coefficient 2 i)) = -point b3 := by
    funext i
    rw [coefficient, map_sub, map_mul, eval_wedge, e1, point_product]
    have h : ¬merge a3 a3 i := by simp [merge, a3]
    rw [ite_eq_right h, mul_zero, zero_sub, Pi.neg_apply]
    exact congrArg Neg.neg (congrFun ed i)
  intro h
  have e := congrArg (eval t) h
  rw [coefficient, map_mul, map_sub, map_mul, eval_wedge, eval_wedge, e1, e2, ed, map_zero] at e
  have neg : wedge (point a3) (-point b3) z3 = -wedge (point a3) (point b3) z3 (R := K) := by
    simp [wedge, ← Finset.sum_neg_distrib, neg_ite]
  have aux : (fun i => eval t (coefficient 1 i)) = point a3 := by simpa only [coefficient] using e1
  rw [neg, aux, point_product, point_product] at e
  norm_num [merge, a3, b3, z3, inversions, Finset.disjoint_left, Fin.forall_fin_succ] at e
  norm_num [show ({1,0,2} : Finset (Fin 3)) = Finset.univ by decide,
    show ({1,2,0} : Finset (Fin 3)) = Finset.univ by decide] at e

theorem z36_ccsd [CharZero K] : reducedDim (equations 3 3 K) + 1 = 18 := by
  have sub : equations 3 3 K ≤ Ideal.span (Set.range (coefficient 3)) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨k, hk, hk', z, rfl⟩
    obtain rfl : k = 3 := by omega
    exact Ideal.subset_span ⟨z, rfl⟩
  have org : ∀ z : Exc 3 3 3, coefficient 3 z ∈ idealOfVars (Var 3 3) K := by
    intro z
    rw [coefficient]
    refine Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (wedge_mem _ _ _ (.inl ?_) _)
      (Ideal.mul_mem_left _ _ (wedge_mem _ _ _ (.inl ?_) _)))
    · exact fun i => Ideal.subset_span ⟨Sum.inl i, rfl⟩
    · exact fun i => Ideal.subset_span ⟨Sum.inr i, rfl⟩
  have hi := hypersurface_upper (equations 3 3 K)
    (Ideal.subset_span ⟨3, le_rfl, le_rfl, z3, rfl⟩) z36_nonzero
  have lo := dim_lower _ org _ sub
  simp only [Var, Fintype.card_sum, card_exc] at hi lo
  norm_num [Nat.choose] at hi lo
  exact le_antisymm hi lo

end FormalChemResearch.CoupledCluster
