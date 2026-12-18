import Conjectures.CoupledCluster.CCN2ContinuousBranchGram
import Conjectures.CoupledCluster.CCN2ContinuousBranchExpansion

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCIntervalNorm CCIntervalNorm.PackedInt CCBeH2N2TensorCert CCRealSlaterCondonBridge

open Matrix
open CCN2ActiveBridge (step)

def Q (a : Key) (i : Idx) (p : Idx × Idx) := n2QuadBasis a i p.1 p.2

private theorem columns_eq : ∀ q, columns q = (support q).map fun i => (i,connect i q) := by
  decide +kernel

private theorem contract_eq (q : Idx) (x : Key → ℤ) (v : Idx → ℤ) :
    contract q x v = ∑ i, link x i q * v i := by
  rw [contract, columns_eq, List.foldr_map]
  suffices h : ∀ {n} (g : Fin n → Idx),
      (Fin.foldr n (fun j (l : List Idx) =>
        if (connect (g j) q).isEmpty then l else (g j)::l) []).foldr
        (fun i z => link x i q * v i + z) 0 =
      ∑ j, link x (g j) q * v (g j) from h id
  intro n
  induction n with
  | zero => intro; simp
  | succ n ih =>
    intro g
    rw [Fin.foldr_succ, Fin.sum_univ_succ]
    by_cases h : (connect (g 0) q).isEmpty = true
    · rw [ite_eq_left h, ih (fun i => g i.succ)]
      have e : connect (g 0) q = [] := by
        simpa using h
      simp [link, e, Row.eval]
    · rw [ite_eq_right h, List.foldr_cons, ih (fun i => g i.succ)]

private theorem formQ_dot (x : Key → ℤ) (j k : Idx) (v : Idx → ℤ) :
    ∑ i, formQ x i j k * v i =
      jump j k (fun q => contract q x v) - src x k * v j - src x j * v k := by
  simp only [formQ, jump, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  cases step j k <;> simp [contract_eq, Finset.mul_sum, mul_assoc]

namespace Cert
variable (d : Cert)

theorem wQuad_eq (x : Key → ℤ) (i j k : Idx) :
    d.wQuad x i j k = ∑ l, d.W i l * formQ x l j k := by
  simp_rw [mul_comm (d.W i _) (formQ ..)]
  rw [formQ_dot]
  simp only [wQuad, mul_comm]
  rfl

theorem quadGram_eq (h : d.Basic) :
    d.quadGram = pack2 Rq (gram (project d.P Q)) := by
  have hw := (checkMul_iff ..).mp h.2.2.2.2.2.2
  have hq (r : ℤ) (i : Idx) (p : Idx × Idx) :
      mix Q r i p = formQ (powers r) i p.1 p.2 := (formQ_eq ..).symm
  rw [project_gram, ← hw, Fintype.sum_prod_type]
  simp only [quadGram, sumZ_eq, hq, ← wQuad_eq, formQ_dot]

theorem jacGram_eq (h : d.Basic) :
    d.jacGram = pack2 Rj (gram (project d.P d.J)) := by
  have hw := (checkMul_iff ..).mp h.2.2.2.2.2.2
  have hx (r : ℤ) (i k : Idx) :
      mix d.J r i k = d.jac (powers r) i k := (d.jac_eq ..).symm
  rw [project_gram, ← hw]
  simp only [jacGram, jacPart, sumZ_eq, big, small, hx, dotZ_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  let b : Fin 6 := ⟨k.val / 9, by omega⟩
  have hb : k.val / 9 = b.val := rfl
  simp only [hb, ← Fin.ext_iff]
  simp

def traceJ (a : Idx) := ∑ i, project d.P d.J a i i
def projF (i a : Idx) := ∑ j, d.P i j * d.F a j

theorem jacTrace_eq : d.jacTrace = packRow Rj d.traceJ := by
  rw [packRow_eq_sum]
  simp only [traceJ, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [jacTrace, sumZ_eq, dotZ_eq, small, jac_eq, powers, project,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem projF_eq (i : Idx) : dotZ (d.P i) (d.value (powers Rj)) = packRow Rj (d.projF i) := by
  simp only [dotZ_eq, value_eq, powers, packRow_eq_sum, projF, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

end Cert

end W4_CoupledCluster.CCN2ContinuousBranch
