import Conjectures.RefinedBMV.Phase6QmALT.Spectral
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase6QmALT
open scoped Matrix
open Matrix
noncomputable section
variable {d m n : ℕ}

private def extend (f : Fin n → Fin d) (b : Fin d) : Fin (n + 1) → Fin d :=
  Fin.snoc f b

private lemma extend_cons (f : Fin n → Fin d) (a b : Fin d) :
    extend (Fin.cons (α := fun _ => Fin d) a f) b = Fin.cons a (extend f b) := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [extend, Fin.snoc_last, show Fin.last (n + 1) = (Fin.last n).succ from rfl,
      Fin.cons_succ, extend, Fin.snoc_last]
  | cast i =>
    rw [extend, Fin.snoc_castSucc]
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      rw [show i.succ.castSucc = i.castSucc.succ from rfl, Fin.cons_succ, Fin.cons_succ,
        extend, Fin.snoc_castSucc]

private lemma extend_cycle (f : Fin n → Fin d) (a : Fin d) (i : Fin (n + 1)) :
    Fin.cons (α := fun _ => Fin d) a f (i + 1) = extend f a i := by
  induction i using Fin.lastCases with
  | last => rw [Fin.last_add_one, Fin.cons_zero, extend, Fin.snoc_last]
  | cast i => rw [Fin.coeSucc_eq_succ, Fin.cons_succ, extend, Fin.snoc_castSucc]

private def orderedProd (F : Fin n → Mat d) :=
  ((List.finRange n).map F).prod

private lemma prod_tail (F : Fin (n + 1) → Mat d) :
    orderedProd F = F 0 * orderedProd (fun i : Fin n => F i.succ) := by
  simp only [orderedProd, List.finRange_succ, List.map_cons, List.map_map, List.prod_cons,
    Function.comp_def]

private lemma path_expansion (A : Mat d) (F : Fin n → Mat d) (a b : Fin d) :
    (A * orderedProd F) a b =
      ∑ f : Fin n → Fin d, A a (extend f b 0) *
        ∏ i, F i (f i) (extend f b i.succ) := by
  induction n generalizing A a with
  | zero => simp [orderedProd, extend, Fin.snoc_zero]
  | succ n ih =>
    rw [prod_tail, Matrix.mul_apply,
      ← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin d)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih (F 0) (fun i : Fin n => F i.succ) c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    change _ = A a (extend (Fin.cons (α := fun _ => Fin d) c f) b 0) *
      ∏ i, F i (Fin.cons (α := fun _ => Fin d) c f i) (extend (Fin.cons (α := fun _ => Fin d) c f) b i.succ)
    rw [extend_cons, Fin.cons_zero, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]

private lemma cyclic_expansion [NeZero m] (F : Fin m → Mat d) :
    (orderedProd F).trace =
      ∑ f : Fin m → Fin d, ∏ i, F i (f i) (f (i + 1)) := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [prod_tail, trace, ← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin d)).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [diag_apply, path_expansion]
    refine Finset.sum_congr rfl fun f _ => ?_
    change _ = ∏ i, F i (Fin.cons (α := fun _ => Fin d) a f i) (Fin.cons (α := fun _ => Fin d) a f (i + 1))
    simp_rw [extend_cycle, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

private lemma prod_mark (B Y : Mat d) {k : ℕ} (hk : k < n) :
    orderedProd (fun i : Fin n => if i.val = k then Y * B else B) =
      B ^ k * Y * B ^ (n - k) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [prod_tail]
    cases k with
    | zero =>
      simp only [Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero, ite_false, orderedProd,
        List.map_const', List.prod_replicate, List.length_finRange, pow_zero, one_mul, Nat.sub_zero]
      rw [pow_succ', Matrix.mul_assoc]
    | succ k =>
      simp only [Fin.val_zero, Nat.zero_ne_add_one, ite_false, Fin.val_succ, Nat.succ.injEq,
        Nat.succ_sub_succ_eq_sub]
      rw [ih (by omega), pow_succ']
      simp only [Matrix.mul_assoc]

private def marked (B X Y : Mat d) (k : Fin m) (i : Fin m) :=
  if i.val = 0 then X * B else if i.val = k.val then Y * B else B

private lemma prod_marked (B X Y : Mat d) (k : Fin m) (hk : 0 < k.val) :
    orderedProd (marked B X Y k) = X * B ^ k.val * Y * B ^ (m - k.val) := by
  cases m with
  | zero => exact Fin.elim0 k
  | succ n =>
    induction k using Fin.cases with
    | zero => simp at hk
    | succ k =>
      rw [prod_tail]
      simp only [marked, Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero, ite_false,
        Nat.succ.injEq, Nat.succ_sub_succ_eq_sub]
      rw [prod_mark B Y k.isLt, pow_succ']
      simp only [Matrix.mul_assoc]

def cycleProduct [NeZero m] (B : Mat d) (f : Fin m → Fin d) : ℂ :=
  ∏ i, B (f i) (f (i + 1))

lemma marked_cycle [NeZero m] (B : Mat d) (x y : Fin d → ℂ) (k : Fin m) (hk : 0 < k.val) :
    ∑ f : Fin m → Fin d, x (f 0) * y (f k) * cycleProduct B f =
      (diagonal x * B ^ k.val * diagonal y * B ^ (m - k.val)).trace := by
  rw [← prod_marked B _ _ k hk, cyclic_expansion]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h (i : Fin m) :
      marked B (diagonal x) (diagonal y) k i (f i) (f (i + 1)) =
        (if i = 0 then x (f 0) else 1) * (if i = k then y (f k) else 1) *
          B (f i) (f (i + 1)) := by
    have hk0 : k ≠ 0 := by intro he; simp [he] at hk
    unfold marked
    by_cases hi : i = 0
    · simp [hi, Ne.symm hk0, Matrix.diagonal_mul]
    by_cases hj : i = k
    · simp [hj, hk0, hk.ne', Matrix.diagonal_mul]
    have h0 : i.val ≠ 0 := fun e => hi (Fin.ext e)
    have h1 : i.val ≠ k.val := fun e => hj (Fin.ext e)
    simp [hi, hj, h0, h1]
  simp_rw [h, Finset.prod_mul_distrib]
  simp [cycleProduct]

end
end RefinedBMV.Phase6QmALT
