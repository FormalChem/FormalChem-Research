module

public import FormalChemResearch.CatalysisHopfERK.Imaginary

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.FeliuKaihnsa
open Chemlib.Kinetics
set_option maxHeartbeats 4000000
open Matrix Polynomial

abbrev V2 := Fin 2 → ℝ
abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ
variable {C R : Type*} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]
  (N : ReactionNetwork (Fin 2) C R)

def flow (k : Rates R) (x : V2) (i : R) :=
  k i * Chemlib.Kinetics.monomial (N.complexVec (N.source i)) x

theorem flow_pos {k : Rates R} {x : V2} (hk : PosRates k) (hx : IsPos x) (i : R) :
    0 < flow N k x i := mul_pos (hk i) (Finset.prod_pos fun j _ => pow_pos (hx j) _)

private theorem power_rule (a : ℝ) (n : ℕ) :
    (n : ℝ) * a^(n-1) * a = n*a^n := by
  cases n with
  | zero => simp
  | succ n => simp [pow_succ,mul_assoc]

theorem planar_entry (k : Rates R) (x : V2) (i j : Fin 2) :
    massActionJac N k x i j * x j =
      ∑ t, flow N k x t * (N.complexVec (N.source t) j : ℝ) * N.rxnVec t i := by
  let v : V2 := Pi.single j 1
  have a : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have b := (differentiable_field N k x).hasFDerivAt.comp_hasDerivAt_of_eq 0 a
    (by simp : x = x + (0 : ℝ) • v)
  have e : massActionJac N k x i j =
      deriv (fun r : ℝ => N.massActionVF k (x+r • v) i) 0 :=
    ((hasDerivAt_pi.mp b i).deriv).symm
  rw [e]
  simp only [ReactionNetwork.massActionVF_apply,flow,Chemlib.Kinetics.monomial,
    Fin.prod_univ_succ,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [deriv_fun_sum (by intro t _; fun_prop),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  fin_cases j <;> norm_num [v,Pi.single_apply] <;>
    simp (disch := fun_prop) [deriv_fun_pow]
  · linear_combination k t * x 1 ^ N.complexVec (N.source t) 1 * N.rxnVec t i *
      power_rule (x 0) (N.complexVec (N.source t) 0)
  · linear_combination k t * x 0 ^ N.complexVec (N.source t) 0 * N.rxnVec t i *
      power_rule (x 1) (N.complexVec (N.source t) 1)

structure Motif (f r o : R) (a b : ℕ) : Prop where
  fr : f ≠ r
  fo : f ≠ o
  ro : r ≠ o
  forward : N.complexVec (N.source f) = ![a,0]
  intermediate : N.complexVec (N.target f) = ![0,1]
  reverse : N.complexVec (N.source r) = ![0,1]
  back : N.complexVec (N.target r) = ![a,0]
  output : N.complexVec (N.source o) = ![0,1]
  product : N.complexVec (N.target o) = ![b,0]
  others : ∀ t, t ≠ f → t ≠ r → t ≠ o →
    N.complexVec (N.source t) 1 = 0 ∧ N.complexVec (N.target t) 1 = 0

theorem planar_charpoly_containment (a b : ℕ) (d u w v t : ℝ)
    (hu : 0 < u) (hw : 0 < w) (hv : 0 < v) (ht : 0 < t) :
    ∃ U W : ℝ, 0 < U ∧ 0 < W ∧
      (!![d*U, b*v*W; a*v*U,-v*W] : M2).charpoly =
      (!![(d-a^2*t)*u, (a*t+b*v)*w; a*(v+t)*u,-(v+t)*w] : M2).charpoly := by
  let g := fun z : ℝ => d*u*z^2 - ((d-a^2*t)*u-(v+t)*w)*z - (v+t)*w
  have h0 : g 0 < 0 := by unfold g; nlinarith [mul_pos (add_pos hv ht) hw]
  have h1 : 0 ≤ g 1 := by
    unfold g
    nlinarith [mul_nonneg (sq_nonneg (a:ℝ)) (mul_pos ht hu).le]
  obtain ⟨z,hz,eq⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
    (show Continuous g by unfold g; fun_prop).continuousOn ⟨h0.le,h1⟩
  have h : 0 < z := hz.1.lt_of_ne (by intro e; rw [← e] at eq; exact h0.ne eq)
  unfold g at eq
  refine ⟨u*z,(v+t)*w/(v*z),by positivity,by positivity,?_⟩
  have same (M P : M2) (ht : M.trace = P.trace) (hd : M.det = P.det) : M.charpoly = P.charpoly := by
    rw [charpoly_fin_two,charpoly_fin_two,ht,hd]
  apply same <;> norm_num [trace_fin_two,det_fin_two] <;> field_simp <;> linarith

end CatalysisHopfERK.FeliuKaihnsa
