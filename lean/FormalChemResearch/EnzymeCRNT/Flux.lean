module

public import FormalChemResearch.EnzymeCRNT.Conservation

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Chemlib.Kinetics
open scoped Fin.CommRing

variable {m r : ℕ} [NeZero m] (σ : Assignment m r)
  (k : Rates (Fin (m*3))) (x : Species m r → ℝ)

def enzyme (i : Fin m) := (σ i).elim (1 : ℝ) (fun a => x (.inr (.inr a)))
def binding (i : Fin m) :=
  k (channel i 0) * (x (.inl i) * enzyme σ x i) - k (channel i 1) * x (.inr (.inl i))
def catalytic (i : Fin m) := k (channel i 2) * x (.inr (.inl i))

theorem monomial_pair (i : Fin m) :
    monomial (endpoint σ (i,0)) x = x (.inl i) * enzyme σ x i := by
  cases h : σ i
  · simp [endpoint,h,monomial_single,enzyme]
  · simp [endpoint,h,enzyme,monomial,pow_add,Pi.single_apply]

def change (i : Fin m) (z : Species m r) : ℝ :=
  binding σ k x i * ((endpoint σ (i,1) z : ℝ) - endpoint σ (i,0) z) +
  catalytic k x i * ((endpoint σ (i,2) z : ℝ) - endpoint σ (i,1) z)

theorem velocity_sum (z : Species m r) :
    (cycleNetwork σ).massActionVF k x z = ∑ i, change σ k x i z := by
  rw [ReactionNetwork.massActionVF_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have he : monomial (endpoint σ (i,1)) x = x (.inr (.inl i)) := by
    simp [endpoint,monomial_single]
  change ∑ j : Fin 3, k (channel i j) *
    monomial ((cycleNetwork σ).complexVec ((cycleNetwork σ).source (channel i j))) x *
      (cycleNetwork σ).rxnVec (channel i j) z = _
  simp only [ReactionNetwork.rxnVec, source_eq, target_eq, Fin.sum_univ_three]
  norm_num [monomial_pair, he, change, binding, catalytic]
  ring

theorem complex_velocity (j : Fin m) :
    (cycleNetwork σ).massActionVF k x (.inr (.inl j)) = binding σ k x j - catalytic k x j := by
  rw [velocity_sum]
  have eq (i) : change σ k x i (.inr (.inl j)) =
      if j = i then binding σ k x i - catalytic k x i else 0 := by
    cases h : σ i <;> by_cases e : j = i <;> norm_num [change,endpoint,h,e,sub_eq_add_neg]
  simp [eq]

theorem substrate_velocity (j : Fin m) :
    (cycleNetwork σ).massActionVF k x (.inl (j+1)) =
      catalytic k x j - binding σ k x (j+1) := by
  rw [velocity_sum]
  have eq (i) : change σ k x i (.inl (j+1)) =
      (if j = i then catalytic k x i else 0) -
      (if j+1 = i then binding σ k x i else 0) := by
    cases h : σ i <;> norm_num [change,endpoint,h,Pi.single_apply] <;>
      split_ifs <;> ring
  simp [eq,Finset.sum_sub_distrib]

variable {σ k x}

theorem common_throughput (h : (cycleNetwork σ).massActionVF k x = 0) :
    ∀ i, binding σ k x i = catalytic k x i ∧ catalytic k x i = catalytic k x 0 := by
  have eq (i) : binding σ k x i = catalytic k x i :=
    sub_eq_zero.mp ((complex_velocity σ k x i).symm.trans (congrFun h _))
  have next (i) : catalytic k x i = catalytic k x (i+1) :=
    (sub_eq_zero.mp ((substrate_velocity σ k x i).symm.trans (congrFun h _))).trans (eq _)
  have aux (n : ℕ) : catalytic k x (n : Fin m) = catalytic k x 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← next, ih]
  exact fun i => ⟨eq i, by simpa using aux i.val⟩

open FormalChem.Dynamics.GlobalAttractor.Persistence

variable {y : Species m r → ℝ}

def enzymeLoad (σ : Assignment m r) (x : Species m r → ℝ) (a : Fin r) :=
  ∑ i, if σ i = some a then x (.inr (.inl i)) else 0

theorem enzyme_total (h : y-x ∈ (cycleNetwork σ).stoichSubspace) (a : Fin r) :
    enzymeLoad σ y a + y (.inr (.inr a)) = enzymeLoad σ x a + x (.inr (.inr a)) := by
  have he := conservation_on_class (weight_conserved σ 0 (Pi.single a 1)) h
  have eq (i) : (σ i).elim (0 : ℝ) (Pi.single a 1) =
      if σ i = some a then 1 else 0 := by cases σ i <;> simp [Pi.single_apply]
  simpa [Fintype.sum_sum_type,weight,eq,enzymeLoad,ite_mul,Pi.single_apply] using he

theorem substrate_total (h : y-x ∈ (cycleNetwork σ).stoichSubspace) :
    (∑ i, y (.inl i)) + (∑ i, y (.inr (.inl i))) =
    (∑ i, x (.inl i)) + (∑ i, x (.inr (.inl i))) := by
  have eq (i) : (σ i).elim (0 : ℝ) (0 : Fin r → ℝ) = 0 := by cases σ i <;> rfl
  simpa [Fintype.sum_sum_type,weight,eq] using conservation_on_class (weight_conserved σ 1 0) h

omit [NeZero m] in
theorem enzyme_pos (σ : Assignment m r) (hx : IsPos x) (i : Fin m) : 0 < enzyme σ x i := by
  unfold enzyme
  cases σ i
  · exact zero_lt_one
  · exact hx _

theorem equilibrium_ordered (hk : PosRates k) (hx : (cycleNetwork σ).IsPosEquilibrium k x)
    (hy : (cycleNetwork σ).IsPosEquilibrium k y) (h : y-x ∈ (cycleNetwork σ).stoichSubspace)
    (hle : catalytic k x 0 ≤ catalytic k y 0) : x = y := by
  have ex := common_throughput hx.2
  have ey := common_throughput hy.2
  have hc (i : Fin m) : x (.inr (.inl i)) ≤ y (.inr (.inl i)) := by
    apply le_of_mul_le_mul_left _ (hk (channel i 2))
    exact (ex i).2.trans_le (hle.trans (ey i).2.ge)
  have he (a : Fin r) : y (.inr (.inr a)) ≤ x (.inr (.inr a)) := by
    have hload : enzymeLoad σ x a ≤ enzymeLoad σ y a :=
      Finset.sum_le_sum fun i _ => by split <;> simp [hc]
    linarith [enzyme_total h a]
  have hs (i : Fin m) : x (.inl i) ≤ y (.inl i) := by
    have hen : enzyme σ y i ≤ enzyme σ x i := by
      unfold enzyme
      cases σ i
      · exact le_rfl
      · exact he _
    apply le_of_mul_le_mul_right _ (enzyme_pos σ hy.1 i)
    apply (mul_le_mul_of_nonneg_left hen (hx.1 _).le).trans
    apply le_of_mul_le_mul_left _ (hk (channel i 0))
    have h₁ := (ex i).1.trans (ex i).2
    have h₂ := (ey i).1.trans (ey i).2
    unfold binding at h₁ h₂
    linarith [mul_le_mul_of_nonneg_left (hc i) (hk (channel i 1)).le]
  have ht := substrate_total h
  have sc := Finset.sum_le_sum (s := Finset.univ) fun i _ => hc i
  have ss := Finset.sum_le_sum (s := Finset.univ) fun i _ => hs i
  have eqc := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => hc i)).mp (by linarith)
  have eqs := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => hs i)).mp (by linarith)
  funext z
  rcases z with i | i | a
  · exact eqs i (Finset.mem_univ i)
  · exact eqc i (Finset.mem_univ i)
  · have hl : enzymeLoad σ x a = enzymeLoad σ y a := by
      unfold enzymeLoad
      exact Finset.sum_congr rfl fun i hi => by rw [eqc i hi]
    linarith [enzyme_total h a]

theorem cycle_equilibrium_unique (hk : PosRates k) (hx : (cycleNetwork σ).IsPosEquilibrium k x)
    (hy : (cycleNetwork σ).IsPosEquilibrium k y) (h : (cycleNetwork σ).PosCompatClass x y) :
    x = y := by
  rcases le_total (catalytic k x 0) (catalytic k y 0) with e | e
  · exact equilibrium_ordered hk hx hy h.2 e
  · exact (equilibrium_ordered hk hy hx (by rw [← neg_sub]; exact Submodule.neg_mem _ h.2) e).symm
