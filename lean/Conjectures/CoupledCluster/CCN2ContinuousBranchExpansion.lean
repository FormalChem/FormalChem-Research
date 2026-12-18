import Conjectures.CoupledCluster.CCN2ContinuousBranchActionProof
import Conjectures.CoupledCluster.CCN2ContinuousBranchPacked
import Conjectures.CoupledCluster.CCN2ContinuousBranchBasisProof

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCIntervalNorm CCIntervalNorm.PackedInt CCBeH2N2TensorCert CCRealSlaterCondonBridge

open Matrix
open CCN2ActiveBridge (step)

theorem sumZ_eq {n} (f : Fin n → ℤ) : sumZ f = ∑ i, f i := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih]
    exact Fin.foldr_succ ..

theorem dotZ_eq (x y : Idx → ℤ) : dotZ x y = ∑ i, x i * y i := sumZ_eq _

theorem row_eq {n} (l : Row n) (x : Fin n → ℤ) :
    Row.eval l x = ∑ i, Row.get l i * x i := by
  induction l with
  | nil => simp [Row.eval, Row.get]
  | cons a l ih =>
    have h (i : Fin n) : Row.get (a::l) i =
        (if a.1 = i then a.2 else 0) + Row.get l i := by
      simp only [Row.get, List.foldr_cons]
      split <;> simp
    change a.2 * x a.1 + Row.eval l x = _
    simp [h, ih, add_mul, ite_mul, Finset.sum_add_distrib]

private theorem fast_eq (i k : Idx) (x : Key → ℤ) (c : Idx → ℤ) :
    fastAct i k x c = actSum k c (link x i) := by
  unfold fastAct actSum
  rw [actions_eq i k]
  generalize jumps _ = l
  induction l with
  | nil => rfl
  | cons p l ih =>
    unfold slice at *
    rw [List.foldr_cons, List.foldr_cons]
    cases h : connect i p.2.2 <;> simp [link,h,Row.eval] at * <;> exact ih

private theorem act_eq (k : Idx) (c v : Idx → ℤ) :
    actSum k c v = ∑ j, jump j k (fun q => c j * v q) := by
  suffices h : ∀ {n} (g : Fin n → Idx),
      (Fin.foldr n (fun j (l : List (Idx × ℤ × Idx)) =>
        match step (g j) k with
        | none => l
        | some sq => (g j,sq) :: l) []).foldr
        (fun p z => p.2.1 * (c p.1 * v p.2.2) + z) 0 =
      ∑ j, jump (g j) k (fun q => c (g j) * v q) from h id
  intro n
  induction n with
  | zero => intro; simp
  | succ n ih =>
    intro g
    rw [Fin.foldr_succ, Fin.sum_univ_succ]
    simp only [jump] at *
    cases step (g 0) k <;> simp only [List.foldr_cons, zero_add, ih (fun i => g i.succ)]

def formQ (x : Key → ℤ) (i j k : Idx) : ℤ :=
  jump j k (link x i) - (if i = j then src x k else 0) - (if i = k then src x j else 0)

theorem src_eq (x : Key → ℤ) (i : Idx) :
    src x i = ∑ a, n2ConstBasis a i * x a := by
  simp only [src, row_eq, (source_ok _ _).1]

theorem formQ_eq (x : Key → ℤ) (i j k : Idx) :
    formQ x i j k = ∑ a, n2QuadBasis a i j k * x a := by
  simp only [formQ, jump, link, row_eq, (coupling_ok _ _ _).1, src_eq, n2QuadBasis,
    CCN2ActiveBridge.coeff, n2ConstBasis, sub_mul, Finset.sum_sub_distrib]
  cases step j k <;> split_ifs <;> simp [Finset.mul_sum, mul_assoc]

def embed (y : Key → ℤ) (a : Idx) := ∑ r, if idx r = a then y r else 0

theorem embed_eq (y : Key → ℤ) (x : Idx → ℤ) :
    ∑ a, embed y a * x a = ∑ r, y r * pick x r := by
  simp only [embed, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [pick]

namespace Cert
variable (d : Cert)

def J (a i k : Idx) : ℤ :=
  C * n2LinBasis a i k + embed (fun r => ∑ j, d.c j * n2QuadBasis r i j k) a

def F (a i : Idx) : ℤ :=
  2*C^2*embed (fun r => n2ConstBasis r i) a +
  ∑ k, (C*n2LinBasis a i k + d.J a i k) * d.c k

theorem jac_eq (x : Idx → ℤ) (i k : Idx) :
    d.jac x i k = ∑ a, d.J a i k * x a := by
  have eq : d.jac x i k =
      C * lin x i k + ∑ j, d.c j * formQ (pick x) i j k := by
    have h (j : Idx) : jump j k (fun q => d.c j * link (pick x) i q) =
        d.c j * jump j k (link (pick x) i) := by
      unfold jump
      cases step j k <;> simp [mul_left_comm]
    simp only [jac, fast_eq, formQ, act_eq, h, dotZ_eq, mul_sub, Finset.sum_sub_distrib,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    split <;> simp_all only [Finset.sum_const_zero] <;> ring
  rw [eq]
  simp only [J, add_mul, Finset.sum_add_distrib, embed_eq, lin, row_eq, (lin_ok _ _ _).1,
    formQ_eq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (f := fun j r => d.c j * (n2QuadBasis r i j k * pick x r))]

theorem value_eq (x : Idx → ℤ) (i : Idx) :
    d.value x i = ∑ a, d.F a i * x a := by
  have aux (k : Idx) : C*lin x i k + d.jac x i k =
      ∑ a, (C*n2LinBasis a i k + d.J a i k)*x a := by
    simp only [lin, row_eq, (lin_ok _ _ _).1, jac_eq, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have he : 2*C^2*src (pick x) i =
      ∑ a, 2*C^2*embed (fun r => n2ConstBasis r i) a * x a := by
    rw [src_eq, ← embed_eq]
    simp only [Finset.mul_sum, mul_assoc]
  rw [value, he, dotZ_eq]
  unfold F
  conv_rhs =>
    arg 2; ext a; rw [add_mul]
  rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) rfl ?_
  simp_rw [aux]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_comm, mul_assoc]

end Cert

end W4_CoupledCluster.CCN2ContinuousBranch
