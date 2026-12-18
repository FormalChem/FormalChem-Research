import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import Chemlib.Kinetics.Network
import Chemlib.Kinetics.MassAction
import Chemlib.Dynamics.Flow

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Conjectures.EnzymeCRNT.CycleNetwork

open Chemlib.Kinetics Chemlib.Dynamics
open Set Filter
open scoped BigOperators Topology NNReal

inductive CycleSpecies (m r : ℕ)
  | sub (i : Fin m)
  | enz (a : Fin r)
  | cmp (i : Fin m)
  deriving DecidableEq, Fintype

inductive CycleComplex (m : ℕ)
  | reactant (i : Fin m)
  | interm (i : Fin m)
  | product (i : Fin m)
  deriving DecidableEq, Fintype

inductive CycleRxn (m : ℕ)
  | bind (i : Fin m)
  | unbind (i : Fin m)
  | cat (i : Fin m)
  deriving DecidableEq, Fintype

def nextIdx {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩

theorem nextIdx_eq_finRotate {m : ℕ} (hm : 0 < m) (i : Fin m) :
    nextIdx hm i = finRotate m i := by
  let : NeZero m := ⟨hm.ne'⟩
  rw [finRotate_apply, Fin.add_def]
  apply Fin.ext
  change (i.1 + 1) % m = (i.1 + 1 % m) % m
  rw [Nat.add_mod_mod]

def prevIdx {m : ℕ} (_hm : 0 < m) (i : Fin m) : Fin m :=
  (finRotate m).symm i

@[simp] theorem nextIdx_prevIdx {m : ℕ} (hm : 0 < m) (i : Fin m) :
    nextIdx hm (prevIdx hm i) = i := by
  rw [nextIdx_eq_finRotate]
  exact (finRotate m).apply_symm_apply i

@[simp] theorem prevIdx_nextIdx {m : ℕ} (hm : 0 < m) (i : Fin m) :
    prevIdx hm (nextIdx hm i) = i := by
  rw [nextIdx_eq_finRotate]
  exact (finRotate m).symm_apply_apply i

private def enzymeUnit {m r : ℕ} {R : Type*} [Zero R] [One R] :
    Option (Fin r) → CycleSpecies m r → R
  | none => 0
  | some a => Pi.single (.enz a) 1

def cycleNetwork (m r : ℕ) (hm : 0 < m) (σ : Fin m → Option (Fin r)) :
    ReactionNetwork (CycleSpecies m r) (CycleComplex m) (CycleRxn m) where
  complexVec
    | .reactant i => Pi.single (.sub i) 1 + enzymeUnit (σ i)
    | .interm i => Pi.single (.cmp i) 1
    | .product i => Pi.single (.sub (nextIdx hm i)) 1 + enzymeUnit (σ i)
  source
    | .bind i => .reactant i
    | .unbind i | .cat i => .interm i
  target
    | .bind i => .interm i
    | .unbind i => .reactant i
    | .cat i => .product i

def mkRates {m : ℕ} (kp km kc : Fin m → ℝ) : Rates (CycleRxn m)
  | .bind i => kp i
  | .unbind i => km i
  | .cat i => kc i

@[simp] theorem mkRates_bind {m : ℕ} (kp km kc : Fin m → ℝ) (i : Fin m) :
    mkRates kp km kc (.bind i) = kp i := rfl
@[simp] theorem mkRates_unbind {m : ℕ} (kp km kc : Fin m → ℝ) (i : Fin m) :
    mkRates kp km kc (.unbind i) = km i := rfl
@[simp] theorem mkRates_cat {m : ℕ} (kp km kc : Fin m → ℝ) (i : Fin m) :
    mkRates kp km kc (.cat i) = kc i := rfl

noncomputable section

variable {m r : ℕ} (hm : 0 < m) (σ : Fin m → Option (Fin r))

abbrev State (m r : ℕ) := CycleSpecies m r → ℝ

/-- The binding factor is one for an enzyme-free step. -/
def enzymeFactor (σ : Fin m → Option (Fin r)) (u : State m r) (i : Fin m) : ℝ :=
  (σ i).elim 1 (fun a => u (.enz a))

private theorem enzymeFactor_pos {u : State m r} (hu : IsPos u) (i : Fin m) :
    0 < enzymeFactor σ u i := by
  unfold enzymeFactor
  cases σ i with
  | none => exact one_pos
  | some a => exact hu (.enz a)

def bindingFlux (σ : Fin m → Option (Fin r)) (k : Rates (CycleRxn m))
    (u : State m r) (i : Fin m) : ℝ :=
  k (.bind i) * enzymeFactor σ u i * u (.sub i)

def complexFlux (σ : Fin m → Option (Fin r)) (k : Rates (CycleRxn m))
    (u : State m r) (i : Fin m) : ℝ :=
  bindingFlux σ k u i - (k (.unbind i) + k (.cat i)) * u (.cmp i)

private theorem monomial_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (s : ι) : monomial (Pi.single s 1) u = u s := by
  unfold monomial
  rw [Fintype.prod_eq_single s]
  · simp
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

private theorem monomial_add {ι : Type*} [Fintype ι] (u : ι → ℝ) (p q : ι → ℕ) :
    monomial (p + q) u = monomial p u * monomial q u := by
  simp [monomial, pow_add, Finset.prod_mul_distrib]

private theorem monomial_reactant (u : State m r) (i : Fin m) :
    monomial ((cycleNetwork m r hm σ).complexVec (.reactant i)) u =
      enzymeFactor σ u i * u (.sub i) := by
  change monomial (Pi.single (.sub i) 1 + enzymeUnit (σ i)) u = _
  rw [monomial_add, monomial_single, mul_comm]
  cases h : σ i with
  | none => simp [h, enzymeUnit, enzymeFactor, monomial]
  | some a => simp [h, enzymeUnit, enzymeFactor, monomial_single]

private theorem sum_rxn (f : CycleRxn m → ℝ) :
    ∑ j, f j = (∑ i, f (.bind i)) + (∑ i, f (.unbind i)) + ∑ i, f (.cat i) := by
  let e : CycleRxn m ≃ (Fin m ⊕ Fin m) ⊕ Fin m :=
    { toFun := fun j => match j with
        | .bind i => .inl (.inl i)
        | .unbind i => .inl (.inr i)
        | .cat i => .inr i
      invFun := Sum.elim (Sum.elim CycleRxn.bind CycleRxn.unbind) CycleRxn.cat
      left_inv := by intro j; cases j <;> rfl
      right_inv := by rintro ((i | i) | i) <;> rfl }
  rw [← e.symm.sum_comp f]
  simp [Fintype.sum_sum_type, e]

private theorem cast_single (s t : CycleSpecies m r) :
    ((Pi.single (M := fun _ => ℕ) s 1 t : ℕ) : ℝ) = Pi.single (M := fun _ => ℝ) s 1 t := by
  by_cases h : t = s <;> simp [h]

private theorem cast_enzymeUnit (a : Option (Fin r)) (s : CycleSpecies m r) :
    ((enzymeUnit a s : ℕ) : ℝ) = (enzymeUnit a s : ℝ) := by
  cases a <;> simp [enzymeUnit, cast_single]

@[simp] theorem rxnVec_bind (i : Fin m) :
    (cycleNetwork m r hm σ).rxnVec (.bind i) =
      Pi.single (.cmp i) 1 - (Pi.single (.sub i) 1 + enzymeUnit (σ i)) := by
  funext s
  simp [ReactionNetwork.rxnVec, cycleNetwork, cast_single, cast_enzymeUnit]

@[simp] theorem rxnVec_unbind (i : Fin m) :
    (cycleNetwork m r hm σ).rxnVec (.unbind i) =
      Pi.single (.sub i) 1 + enzymeUnit (σ i) - Pi.single (.cmp i) 1 := by
  funext s
  simp [ReactionNetwork.rxnVec, cycleNetwork, cast_single, cast_enzymeUnit]

@[simp] theorem rxnVec_cat (i : Fin m) :
    (cycleNetwork m r hm σ).rxnVec (.cat i) =
      Pi.single (.sub (nextIdx hm i)) 1 + enzymeUnit (σ i) - Pi.single (.cmp i) 1 := by
  funext s
  simp [ReactionNetwork.rxnVec, cycleNetwork, cast_single, cast_enzymeUnit]

private theorem enzymeUnit_sub (a : Option (Fin r)) (i : Fin m) :
    (enzymeUnit a (.sub i) : ℝ) = 0 := by cases a <;> simp [enzymeUnit]

private theorem enzymeUnit_cmp (a : Option (Fin r)) (i : Fin m) :
    (enzymeUnit a (.cmp i) : ℝ) = 0 := by cases a <;> simp [enzymeUnit]

private theorem enzymeUnit_enz (b : Option (Fin r)) (a : Fin r) :
    (enzymeUnit (m := m) b (.enz a) : ℝ) = if b = some a then 1 else 0 := by
  cases b <;> simp [enzymeUnit, Pi.single_apply, eq_comm]

private theorem massActionVF_expanded (k : Rates (CycleRxn m)) (u : State m r)
    (s : CycleSpecies m r) :
    (cycleNetwork m r hm σ).massActionVF k u s =
      (∑ i, bindingFlux σ k u i * (cycleNetwork m r hm σ).rxnVec (.bind i) s) +
      (∑ i, k (.unbind i) * u (.cmp i) * (cycleNetwork m r hm σ).rxnVec (.unbind i) s) +
      ∑ i, k (.cat i) * u (.cmp i) * (cycleNetwork m r hm σ).rxnVec (.cat i) s := by
  rw [ReactionNetwork.massActionVF_apply, sum_rxn]
  congr 1
  · congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [show (cycleNetwork m r hm σ).source (.bind i) = .reactant i from rfl,
        monomial_reactant, bindingFlux, ← mul_assoc (k (.bind i))]
    · simp only [show ∀ i, (cycleNetwork m r hm σ).source (.unbind i) = .interm i from
        fun _ => rfl, show ∀ i, (cycleNetwork m r hm σ).complexVec (.interm i) =
        Pi.single (.cmp i) 1 from fun _ => rfl, monomial_single]
  · simp only [show ∀ i, (cycleNetwork m r hm σ).source (.cat i) = .interm i from
      fun _ => rfl, show ∀ i, (cycleNetwork m r hm σ).complexVec (.interm i) =
      Pi.single (.cmp i) 1 from fun _ => rfl, monomial_single]

theorem massActionVF_sub (k : Rates (CycleRxn m)) (u : State m r) (i : Fin m) :
    (cycleNetwork m r hm σ).massActionVF k u (.sub i) =
      -bindingFlux σ k u i + k (.unbind i) * u (.cmp i) +
        k (.cat (prevIdx hm i)) * u (.cmp (prevIdx hm i)) := by
  rw [massActionVF_expanded]
  have h (j : Fin m) : i = nextIdx hm j ↔ prevIdx hm i = j := by
    constructor
    · intro hj
      rw [hj, prevIdx_nextIdx]
    · intro hj
      rw [← hj, nextIdx_prevIdx]
  simp [Pi.single_apply, enzymeUnit_sub, h, mul_ite, mul_neg, Finset.sum_neg_distrib]

theorem massActionVF_cmp (k : Rates (CycleRxn m)) (u : State m r) (i : Fin m) :
    (cycleNetwork m r hm σ).massActionVF k u (.cmp i) = complexFlux σ k u i := by
  rw [massActionVF_expanded]
  simp [Pi.single_apply, enzymeUnit_cmp, mul_ite, mul_neg, Finset.sum_neg_distrib, complexFlux]
  ring

theorem massActionVF_enz (k : Rates (CycleRxn m)) (u : State m r) (a : Fin r) :
    (cycleNetwork m r hm σ).massActionVF k u (.enz a) =
      -∑ i ∈ Finset.univ.filter (fun i => σ i = some a), complexFlux σ k u i := by
  rw [massActionVF_expanded]
  simp [enzymeUnit_enz, mul_neg, Finset.sum_neg_distrib, mul_ite,
    ← Finset.sum_filter, complexFlux, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-! ## Conservation and stoichiometric subspace -/

def substrateTotal (u : State m r) : ℝ := ∑ i : Fin m, (u (.sub i) + u (.cmp i))

def enzymeTotal (σ : Fin m → Option (Fin r)) (u : State m r) (a : Fin r) : ℝ :=
  u (.enz a) + ∑ i ∈ Finset.univ.filter (fun i => σ i = some a), u (.cmp i)

private def substrateTotalLin : State m r →ₗ[ℝ] ℝ :=
  ∑ i : Fin m, (LinearMap.proj (.sub i) + LinearMap.proj (.cmp i))

private def enzymeTotalLin (a : Fin r) : State m r →ₗ[ℝ] ℝ :=
  LinearMap.proj (.enz a) +
    ∑ i ∈ Finset.univ.filter (fun i => σ i = some a), LinearMap.proj (.cmp i)

@[simp] private theorem substrateTotalLin_apply (u : State m r) :
    substrateTotalLin u = substrateTotal u := by simp [substrateTotalLin, substrateTotal]

@[simp] private theorem enzymeTotalLin_apply (a : Fin r) (u : State m r) :
    enzymeTotalLin σ a u = enzymeTotal σ u a := by simp [enzymeTotalLin, enzymeTotal]

private theorem substrateTotal_rxnVec (j : CycleRxn m) :
    substrateTotal ((cycleNetwork m r hm σ).rxnVec j) = 0 := by
  cases j <;>
    simp [substrateTotal, Pi.single_apply, enzymeUnit_sub, enzymeUnit_cmp, eq_comm,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]

private theorem enzymeTotal_rxnVec (a : Fin r) (j : CycleRxn m) :
    enzymeTotal σ ((cycleNetwork m r hm σ).rxnVec j) a = 0 := by
  cases j <;>
    simp [enzymeTotal, Pi.single_apply, enzymeUnit_enz, enzymeUnit_cmp, eq_comm,
      Finset.sum_neg_distrib, Finset.mem_filter]

private theorem substrateTotal_stoich {v : State m r}
    (hv : v ∈ (cycleNetwork m r hm σ).stoichSubspace) : substrateTotal v = 0 := by
  rw [← substrateTotalLin_apply]
  change v ∈ LinearMap.ker substrateTotalLin
  refine (Submodule.span_le.mpr ?_) hv
  rintro _ ⟨j, rfl⟩
  simpa using substrateTotal_rxnVec hm σ j

private theorem enzymeTotal_stoich {v : State m r}
    (hv : v ∈ (cycleNetwork m r hm σ).stoichSubspace) (a : Fin r) : enzymeTotal σ v a = 0 := by
  rw [← enzymeTotalLin_apply]
  change v ∈ LinearMap.ker (enzymeTotalLin σ a)
  refine (Submodule.span_le.mpr ?_) hv
  rintro _ ⟨j, rfl⟩
  simpa using enzymeTotal_rxnVec hm σ a j

private theorem rxnVec_mem (j : CycleRxn m) :
    (cycleNetwork m r hm σ).rxnVec j ∈ (cycleNetwork m r hm σ).stoichSubspace :=
  Submodule.subset_span ⟨j, rfl⟩

abbrev RedIdx (m : ℕ) := Fin (m - 1) ⊕ Fin m

def firstIdx (hm : 0 < m) : Fin m := ⟨0, hm⟩

def lastIdx (positive : 0 < m) : Fin m := ⟨m - 1, Nat.sub_lt positive Nat.one_pos⟩

def keptIdx (i : Fin (m - 1)) : Fin m := ⟨i.1, i.isLt.trans_le (Nat.sub_le _ _)⟩

private theorem nextIdx_of_lt (i : Fin m) (hi : i.1 < m - 1) :
    nextIdx hm i = ⟨i.1 + 1, by omega⟩ := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (by omega)

/-- Binding columns together with the non-wrapping substrate differences. -/
def cycleStoichGenerators : RedIdx m → State m r
  | .inl i =>
    (cycleNetwork m r hm σ).rxnVec (.bind (keptIdx i)) +
      (cycleNetwork m r hm σ).rxnVec (.cat (keptIdx i))
  | .inr i => (cycleNetwork m r hm σ).rxnVec (.bind i)

private theorem cycleStoichGenerators_inl (i : Fin (m - 1)) :
    cycleStoichGenerators hm σ (.inl i) =
      Pi.single (.sub (nextIdx hm (keptIdx i))) 1 - Pi.single (.sub (keptIdx i)) 1 := by
  simp only [cycleStoichGenerators, rxnVec_bind, rxnVec_cat]
  abel

private theorem adjacent_mem (i : Fin (m - 1)) :
    (Pi.single (.sub (nextIdx hm (keptIdx i))) 1 - Pi.single (.sub (keptIdx i)) 1 : State m r) ∈
      Submodule.span ℝ (Set.range (cycleStoichGenerators hm σ)) := by
  rw [← cycleStoichGenerators_inl]
  exact Submodule.subset_span ⟨.inl i, rfl⟩

private theorem displacement_mem (n : ℕ) (hn : n < m) :
    (Pi.single (.sub ⟨n, hn⟩) 1 - Pi.single (.sub (firstIdx hm)) 1 : State m r) ∈
      Submodule.span ℝ (Set.range (cycleStoichGenerators hm σ)) := by
  induction n with
  | zero => simp [firstIdx]
  | succ n ih =>
    let i : Fin (m - 1) := ⟨n, by omega⟩
    have h := adjacent_mem hm σ i
    rw [nextIdx_of_lt hm (keptIdx i) i.isLt] at h
    change (Pi.single (.sub ⟨n + 1, hn⟩) 1 - Pi.single (.sub ⟨n, by omega⟩) 1 : State m r) ∈ _ at h
    convert Submodule.add_mem _ h (ih (by omega)) using 1
    abel

private theorem mem_span_cycleStoichGenerators_of_totals_zero {v : State m r} (hS : substrateTotal v = 0)
    (hT : ∀ a, enzymeTotal σ v a = 0) :
    v ∈ Submodule.span ℝ (Set.range (cycleStoichGenerators hm σ)) := by
  let b : State m r :=
    ∑ i, v (.cmp i) • (cycleNetwork m r hm σ).rxnVec (.bind i)
  have hb : b ∈ Submodule.span ℝ (Set.range (cycleStoichGenerators hm σ)) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩)
  have hbst : b ∈ (cycleNetwork m r hm σ).stoichSubspace :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (rxnVec_mem hm σ (.bind i))
  let w := v - b
  have hcmp (i : Fin m) : w (.cmp i) = 0 := by
    simp [w, b, Pi.single_apply, enzymeUnit_cmp, mul_ite]
  have hwS : substrateTotal w = 0 := by
    rw [← substrateTotalLin_apply, map_sub]
    simp [hS, substrateTotal_stoich hm σ hbst]
  have hwT (a : Fin r) : enzymeTotal σ w a = 0 := by
    rw [← enzymeTotalLin_apply, map_sub]
    simp [hT, enzymeTotal_stoich hm σ hbst]
  have hsum : ∑ i, w (.sub i) = 0 := by simpa [substrateTotal, hcmp] using hwS
  have henz (a : Fin r) : w (.enz a) = 0 := by simpa [enzymeTotal, hcmp] using hwT a
  have hw : w = ∑ i : Fin m, w (.sub i) •
      (Pi.single (.sub i) 1 - Pi.single (.sub (firstIdx hm)) 1 : State m r) := by
    funext s
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, zero_mul, sub_zero]
    cases s <;> simp [Pi.single_apply, hcmp, henz, mul_ite]
  have hwm : w ∈ Submodule.span ℝ (Set.range (cycleStoichGenerators hm σ)) := by
    rw [hw]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (displacement_mem hm σ i.1 i.2)
  simpa [w] using Submodule.add_mem _ hwm hb

private theorem cycleStoichGenerators_span_le :
    Submodule.span ℝ (Set.range (cycleStoichGenerators hm σ)) ≤
      (cycleNetwork m r hm σ).stoichSubspace := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  cases j with
  | inl i =>
    exact Submodule.add_mem _ (rxnVec_mem hm σ (.bind _)) (rxnVec_mem hm σ (.cat _))
  | inr i => exact rxnVec_mem hm σ (.bind i)

theorem cycleStoichGenerators_span :
    Submodule.span ℝ (Set.range (cycleStoichGenerators hm σ)) =
      (cycleNetwork m r hm σ).stoichSubspace :=
  le_antisymm (cycleStoichGenerators_span_le hm σ) fun _ hv =>
    mem_span_cycleStoichGenerators_of_totals_zero hm σ
      (substrateTotal_stoich hm σ hv) (enzymeTotal_stoich hm σ hv)

theorem cycleStoichGenerators_linearIndependent :
    LinearIndependent ℝ (cycleStoichGenerators hm σ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hz
  have hc (i : Fin m) : c (.inr i) = 0 := by
    have h := congrFun hz (.cmp i)
    simpa [Fintype.sum_sum_type, cycleStoichGenerators_inl, cycleStoichGenerators,
      Finset.sum_apply, Pi.single_apply, enzymeUnit_cmp, mul_ite] using h
  have hs (i : Fin m) :
      (∑ j : Fin (m - 1), c (.inl j) *
        ((if i = nextIdx hm (keptIdx j) then 1 else 0) -
          (if i = keptIdx j then 1 else 0))) = 0 := by
    have h := congrFun hz (.sub i)
    simpa only [Fintype.sum_sum_type, hc, zero_smul, Finset.sum_const_zero, add_zero,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zero_mul, cycleStoichGenerators_inl, Pi.sub_apply,
      Pi.single_apply, CycleSpecies.sub.injEq, Pi.zero_apply] using h
  have hi (n : ℕ) (hn : n < m - 1) : c (.inl ⟨n, hn⟩) = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      let i : Fin (m - 1) := ⟨n, hn⟩
      have h := hs (keptIdx i)
      simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h
      have hleft : (∑ j : Fin (m - 1), c (.inl j) *
          (if keptIdx i = nextIdx hm (keptIdx j) then 1 else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        split
        · rename_i hj
          have he := congrArg Fin.val (hj.trans (nextIdx_of_lt hm (keptIdx j) j.isLt))
          change n = j.1 + 1 at he
          rw [ih j.1 (by omega) j.isLt, zero_mul]
        · simp
      have hright (j : Fin (m - 1)) : keptIdx i = keptIdx j ↔ i = j := by
        simp only [Fin.ext_iff, keptIdx]
      rw [hleft] at h
      simpa [hright, mul_ite] using h.symm
  rintro (i | i)
  · exact hi i.1 i.isLt
  · exact hc i

/-- A basis indexed by the `m - 1` substrate differences and `m` binding columns. -/
def cycleStoichBasis : Module.Basis (RedIdx m) ℝ (cycleNetwork m r hm σ).stoichSubspace := by
  rw [← cycleStoichGenerators_span hm σ]
  exact Module.Basis.span (cycleStoichGenerators_linearIndependent hm σ)

theorem mem_stoichSubspace_iff (v : State m r) :
    v ∈ (cycleNetwork m r hm σ).stoichSubspace ↔
      substrateTotal v = 0 ∧ ∀ a, enzymeTotal σ v a = 0 :=
  ⟨fun hv => ⟨substrateTotal_stoich hm σ hv, enzymeTotal_stoich hm σ hv⟩,
    fun h => cycleStoichGenerators_span_le hm σ
      (mem_span_cycleStoichGenerators_of_totals_zero hm σ h.1 h.2)⟩

theorem posCompatClass_iff (xStar y : State m r) :
    (cycleNetwork m r hm σ).PosCompatClass xStar y ↔
      IsPos y ∧ substrateTotal y = substrateTotal xStar ∧
        ∀ a, enzymeTotal σ y a = enzymeTotal σ xStar a := by
  rw [ReactionNetwork.PosCompatClass, mem_stoichSubspace_iff]
  simp only [← substrateTotalLin_apply, ← enzymeTotalLin_apply, map_sub, sub_eq_zero]

private theorem massActionVF_mem_stoich (k : Rates (CycleRxn m)) (u : State m r) :
    (cycleNetwork m r hm σ).massActionVF k u ∈ (cycleNetwork m r hm σ).stoichSubspace := by
  rw [ReactionNetwork.massActionVF_eq_sum]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (rxnVec_mem hm σ j)

private theorem sum_fin_kept_last (f : Fin m → ℝ) :
    ∑ i, f i = (∑ i : Fin (m - 1), f (keptIdx i)) + f (lastIdx hm) := by
  cases m with
  | zero => omega
  | succ n =>
    exact Fin.sum_univ_castSucc f

/-! ## Positive equilibria -/

def mkState (x : Fin m → ℝ) (e : Fin r → ℝ) (c : Fin m → ℝ) : State m r
  | .sub i => x i
  | .enz a => e a
  | .cmp i => c i

@[simp] theorem mkState_sub (x : Fin m → ℝ) (e : Fin r → ℝ) (c : Fin m → ℝ) (i : Fin m) :
    mkState x e c (.sub i) = x i := rfl
@[simp] theorem mkState_enz (x : Fin m → ℝ) (e : Fin r → ℝ) (c : Fin m → ℝ) (a : Fin r) :
    mkState x e c (.enz a) = e a := rfl
@[simp] theorem mkState_cmp (x : Fin m → ℝ) (e : Fin r → ℝ) (c : Fin m → ℝ) (i : Fin m) :
    mkState x e c (.cmp i) = c i := rfl

theorem isPosEquilibrium_of_flux (k : Rates (CycleRxn m)) (u : State m r) (hu : IsPos u)
    (lam : ℝ) (hc : ∀ i, k (.cat i) * u (.cmp i) = lam)
    (hb : ∀ i, complexFlux σ k u i = 0) :
    (cycleNetwork m r hm σ).IsPosEquilibrium k u := by
  refine ⟨hu, funext fun s => ?_⟩
  cases s with
  | cmp i => rw [massActionVF_cmp, hb]; rfl
  | enz a => simp [massActionVF_enz, hb]
  | sub i =>
    rw [massActionVF_sub, hc]
    have h := hb i
    rw [complexFlux, add_mul, hc] at h
    change _ = (0 : ℝ)
    linarith

private theorem flux_of_equilibrium {k : Rates (CycleRxn m)} (hk : PosRates k)
    {u : State m r} (hu : (cycleNetwork m r hm σ).IsPosEquilibrium k u) :
    ∃ lam > 0, (∀ i, k (.cat i) * u (.cmp i) = lam) ∧
      ∀ i, complexFlux σ k u i = 0 := by
  have hb (i : Fin m) : complexFlux σ k u i = 0 := by
    rw [← massActionVF_cmp hm]
    exact congrFun hu.2 (.cmp i)
  let q (i : Fin m) := k (.cat i) * u (.cmp i)
  have hnext (i : Fin m) : q (nextIdx hm i) = q i := by
    have hs := congrFun hu.2 (.sub (nextIdx hm i))
    rw [massActionVF_sub, prevIdx_nextIdx] at hs
    have hc := hb (nextIdx hm i)
    unfold complexFlux at hc
    dsimp [q]
    rw [add_mul] at hc
    change _ = (0 : ℝ) at hs
    linarith
  refine ⟨q (firstIdx hm), mul_pos (hk _) (hu.1 _), ?_, hb⟩
  have h (n : ℕ) (hn : n < m) : q ⟨n, hn⟩ = q (firstIdx hm) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have he := hnext ⟨n, by omega⟩
      rw [nextIdx_of_lt hm ⟨n, by omega⟩ (by change n < m - 1; omega)] at he
      exact he.trans (ih (by omega))
  exact fun i => h i.val i.isLt

def fromEquilibriumState (x : Fin m → ℝ) (e : Fin r → ℝ)
    (lam : ℝ) (kc : Fin m → ℝ) : State m r :=
  mkState x e (fun i => lam / kc i)

def fromEquilibriumRates (σ : Fin m → Option (Fin r)) (x : Fin m → ℝ) (e : Fin r → ℝ)
    (lam : ℝ) (km kc : Fin m → ℝ) : Rates (CycleRxn m) :=
  mkRates (fun i => (km i + kc i) * (lam / kc i) / ((σ i).elim 1 e * x i)) km kc

theorem fromEquilibriumRates_pos (x : Fin m → ℝ) (e : Fin r → ℝ) (lam : ℝ)
    (km kc : Fin m → ℝ) (hx : ∀ i, 0 < x i) (he : ∀ a, 0 < e a) (hlam : 0 < lam)
    (hkm : ∀ i, 0 < km i) (hkc : ∀ i, 0 < kc i) :
    PosRates (fromEquilibriumRates σ x e lam km kc) := by
  intro j
  cases j with
  | unbind i => exact hkm i
  | cat i => exact hkc i
  | bind i =>
    have ha : 0 < (σ i).elim 1 e := by cases σ i; exact one_pos; exact he _
    exact div_pos (mul_pos (add_pos (hkm i) (hkc i)) (div_pos hlam (hkc i)))
      (mul_pos ha (hx i))

theorem fromEquilibriumRates_isPosEquilibrium (x : Fin m → ℝ) (e : Fin r → ℝ) (lam : ℝ)
    (km kc : Fin m → ℝ) (hx : ∀ i, 0 < x i) (he : ∀ a, 0 < e a) (hlam : 0 < lam)
    (hkc : ∀ i, 0 < kc i) :
    (cycleNetwork m r hm σ).IsPosEquilibrium (fromEquilibriumRates σ x e lam km kc)
      (fromEquilibriumState x e lam kc) := by
  refine isPosEquilibrium_of_flux hm σ _ _ ?_ lam ?_ ?_
  · intro s
    cases s with
    | sub i => exact hx i
    | enz a => exact he a
    | cmp i => exact div_pos hlam (hkc i)
  · intro i
    change kc i * (lam / kc i) = lam
    field_simp [(hkc i).ne']
  · intro i
    have ha : 0 < (σ i).elim 1 e := by cases σ i; exact one_pos; exact he _
    have hfac : enzymeFactor σ (fromEquilibriumState x e lam kc) i = (σ i).elim 1 e := by
      simp only [enzymeFactor, fromEquilibriumState, mkState_enz]
    simp only [complexFlux, bindingFlux, hfac,
      fromEquilibriumRates, mkRates_bind, mkRates_unbind, mkRates_cat]
    change ((km i + kc i) * (lam / kc i) / ((σ i).elim 1 e * x i)) *
      (σ i).elim 1 e * x i - (km i + kc i) * (lam / kc i) = 0
    rw [mul_assoc, div_mul_cancel₀ _ (mul_pos ha (hx i)).ne', sub_self]

private def enzymeOccupation (k : Rates (CycleRxn m)) (a : Fin r) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => σ i = some a), (k (.cat i))⁻¹

private def freeEnzyme (k : Rates (CycleRxn m)) (T : Fin r → ℝ) (lam : ℝ) (a : Fin r) : ℝ :=
  T a - lam * enzymeOccupation σ k a

private def substrateCoeff (k : Rates (CycleRxn m)) (i : Fin m) : ℝ :=
  (k (.unbind i) + k (.cat i)) / (k (.bind i) * k (.cat i))

private theorem substrateCoeff_pos {k : Rates (CycleRxn m)} (hk : PosRates k) (i : Fin m) :
    0 < substrateCoeff k i :=
  div_pos (add_pos (hk _) (hk _)) (mul_pos (hk _) (hk _))

private theorem enzymeOccupation_nonneg {k : Rates (CycleRxn m)} (hk : PosRates k) (a : Fin r) :
    0 ≤ enzymeOccupation σ k a :=
  Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hk (.cat i)).le

private def equilibriumAt (k : Rates (CycleRxn m)) (T : Fin r → ℝ) (lam : ℝ) : State m r :=
  mkState
    (fun i => (substrateCoeff k i * lam) / ((σ i).elim 1 (freeEnzyme σ k T lam)))
    (freeEnzyme σ k T lam)
    (fun i => lam / k (.cat i))

@[simp] private theorem enzymeTotal_equilibriumAt (k : Rates (CycleRxn m)) (T : Fin r → ℝ)
    (lam : ℝ) (a : Fin r) : enzymeTotal σ (equilibriumAt σ k T lam) a = T a := by
  simp [enzymeTotal, equilibriumAt, freeEnzyme, enzymeOccupation, div_eq_mul_inv, Finset.mul_sum]

private theorem enzymeFactor_equilibriumAt (k : Rates (CycleRxn m)) (T : Fin r → ℝ)
    (lam : ℝ) (i : Fin m) :
    enzymeFactor σ (equilibriumAt σ k T lam) i = (σ i).elim 1 (freeEnzyme σ k T lam) := rfl

private theorem equilibriumAt_isPosEquilibrium {k : Rates (CycleRxn m)} (hk : PosRates k)
    (T : Fin r → ℝ) {lam : ℝ} (hl : 0 < lam) (he : ∀ a, 0 < freeEnzyme σ k T lam a) :
    (cycleNetwork m r hm σ).IsPosEquilibrium k (equilibriumAt σ k T lam) := by
  have hf (i : Fin m) : 0 < (σ i).elim 1 (freeEnzyme σ k T lam) := by
    cases σ i; exact one_pos; exact he _
  refine isPosEquilibrium_of_flux hm σ _ _ ?_ lam ?_ ?_
  · intro s
    cases s with
    | sub i => exact div_pos (mul_pos (substrateCoeff_pos hk i) hl) (hf i)
    | enz a => exact he a
    | cmp i => exact div_pos hl (hk _)
  · intro i
    change k (.cat i) * (lam / k (.cat i)) = lam
    field_simp [(hk (.cat i)).ne']
  · intro i
    rw [complexFlux, bindingFlux, enzymeFactor_equilibriumAt]
    simp only [equilibriumAt, mkState_sub, mkState_cmp, substrateCoeff]
    field_simp [(hf i).ne', (hk (.bind i)).ne', (hk (.cat i)).ne']
    ring

private theorem eq_equilibriumAt_of_equilibrium {k : Rates (CycleRxn m)} (hk : PosRates k)
    {u : State m r} (hu : (cycleNetwork m r hm σ).IsPosEquilibrium k u) (T : Fin r → ℝ)
    (hT : ∀ a, enzymeTotal σ u a = T a) :
    ∃ lam > 0, (∀ a, 0 < freeEnzyme σ k T lam a) ∧ u = equilibriumAt σ k T lam := by
  obtain ⟨lam, hl, hc, hb⟩ := flux_of_equilibrium hm σ hk hu
  have hcmp (i : Fin m) : u (.cmp i) = lam / k (.cat i) :=
    (eq_div_iff (hk (.cat i)).ne').2 (by rw [mul_comm, hc i])
  have henz (a : Fin r) : u (.enz a) = freeEnzyme σ k T lam a := by
    rw [freeEnzyme, ← hT a, enzymeTotal]
    simp [enzymeOccupation, hcmp, div_eq_mul_inv, Finset.mul_sum]
  refine ⟨lam, hl, fun a => henz a ▸ hu.1 (.enz a), funext fun s => ?_⟩
  cases s with
  | cmp i => exact hcmp i
  | enz a => exact henz a
  | sub i =>
    have hfac : enzymeFactor σ u i = (σ i).elim 1 (freeEnzyme σ k T lam) := by
      simp [enzymeFactor, henz]
    have hh := hb i
    rw [complexFlux, bindingFlux, hcmp i] at hh
    change u (.sub i) = substrateCoeff k i * lam / (σ i).elim 1 (freeEnzyme σ k T lam)
    rw [← hfac, eq_div_iff (enzymeFactor_pos σ hu.1 i).ne', substrateCoeff,
      div_mul_eq_mul_div, eq_div_iff (mul_pos (hk _) (hk _)).ne']
    have hd : (k (.bind i) * enzymeFactor σ u i * u (.sub i)) * k (.cat i) =
        (k (.unbind i) + k (.cat i)) * lam := by
      apply (eq_div_iff (hk (.cat i)).ne').1
      rw [mul_div_assoc]
      exact sub_eq_zero.mp hh
    linear_combination hd

private theorem substrateTotal_equilibriumAt_strict {k : Rates (CycleRxn m)} (hm : 0 < m)
    (hk : PosRates k) (T : Fin r → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (htE : ∀ a, 0 < freeEnzyme σ k T t a) :
    substrateTotal (equilibriumAt σ k T s) < substrateTotal (equilibriumAt σ k T t) := by
  let : Nonempty (Fin m) := ⟨firstIdx hm⟩
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  have hd : (σ i).elim 1 (freeEnzyme σ k T t) ≤ (σ i).elim 1 (freeEnzyme σ k T s) := by
    cases h : σ i with
    | none => simp
    | some a =>
      simp only [Option.elim, freeEnzyme]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right hst.le
        (enzymeOccupation_nonneg σ hk a)) _
  have ht : 0 < (σ i).elim 1 (freeEnzyme σ k T t) := by
    cases σ i; exact one_pos; exact htE _
  apply add_lt_add
  · exact (div_le_div_of_nonneg_left (mul_nonneg (substrateCoeff_pos hk i).le hs) ht hd).trans_lt
      ((div_lt_div_iff_of_pos_right ht).2 (mul_lt_mul_of_pos_left hst (substrateCoeff_pos hk i)))
  · exact (div_lt_div_iff_of_pos_right (hk _)).2 hst

/-- A finite IVT interval suffices: at its right endpoint either the intermediates
or one substrate alone account for the prescribed substrate total. -/
private theorem exists_equilibrium_flux (hm : 0 < m) {k : Rates (CycleRxn m)} (hk : PosRates k)
    (S : ℝ) (hS : 0 < S) (T : Fin r → ℝ) (hT : ∀ a, 0 < T a) :
    ∃ lam > 0, (∀ a, 0 < freeEnzyme σ k T lam a) ∧
      substrateTotal (equilibriumAt σ k T lam) = S := by
  let : Nonempty (Fin m) := ⟨firstIdx hm⟩
  let C := ∑ i : Fin m, (k (.cat i))⁻¹
  have hC : 0 < C := Finset.sum_pos (fun i _ => inv_pos.mpr (hk (.cat i))) Finset.univ_nonempty
  let U (i : Fin m) := (σ i).elim (S / C)
    (fun a => S * T a / (substrateCoeff k i + S * enzymeOccupation σ k a))
  have hden (i : Fin m) (a : Fin r) :
      0 < substrateCoeff k i + S * enzymeOccupation σ k a :=
    add_pos_of_pos_of_nonneg (substrateCoeff_pos hk i)
      (mul_nonneg hS.le (enzymeOccupation_nonneg σ hk a))
  have hU (i : Fin m) : 0 < U i := by
    unfold U
    cases σ i with
    | none => exact div_pos hS hC
    | some a => exact div_pos (mul_pos hS (hT a)) (hden i a)
  let bounds := Finset.univ.image U
  have hb : bounds.Nonempty := Finset.univ_nonempty.image U
  let L := bounds.min' hb
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem bounds hb)
  change U j = L at hj
  have hL : 0 < L := hj ▸ hU j
  have hLU (i : Fin m) : L ≤ U i := Finset.min'_le bounds _ (Finset.mem_image_of_mem U (Finset.mem_univ i))
  have hbound (i : Fin m) (a : Fin r) (hi : σ i = some a) :
      L * (substrateCoeff k i + S * enzymeOccupation σ k a) ≤ S * T a := by
    apply (le_div_iff₀ (hden i a)).1
    simpa [U, hi] using hLU i
  have hfreeL (a : Fin r) : 0 < freeEnzyme σ k T L a := by
    by_cases ha : ∃ i, σ i = some a
    · obtain ⟨i, hi⟩ := ha
      have hh := hbound i a hi
      have hprod := mul_pos hL (substrateCoeff_pos hk i)
      have he : 0 < S * freeEnzyme σ k T L a := by unfold freeEnzyme; nlinarith only [hh, hprod]
      exact pos_of_mul_pos_right he hS.le
    · have hz : enzymeOccupation σ k a = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact False.elim (ha ⟨i, (Finset.mem_filter.mp hi).2⟩)
      simpa [freeEnzyme, hz] using hT a
  have hfree (l : ℝ) (hl : l ≤ L) (a : Fin r) : 0 < freeEnzyme σ k T l a :=
    (hfreeL a).trans_le
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hl (enzymeOccupation_nonneg σ hk a)) _)
  have hfactor (l : ℝ) (hl : l ≤ L) (i : Fin m) :
      0 < (σ i).elim 1 (freeEnzyme σ k T l) := by
    cases σ i; exact one_pos; exact hfree l hl _
  let f (l : ℝ) := substrateTotal (equilibriumAt σ k T l)
  have hf : ContinuousOn f (Icc 0 L) := by
    apply continuousOn_finsetSum
    intro i _
    apply ContinuousOn.add
    · change ContinuousOn (fun l : ℝ => substrateCoeff k i * l / (σ i).elim 1 (freeEnzyme σ k T l)) (Icc 0 L)
      refine ContinuousOn.div (continuousOn_const.mul continuousOn_id) ?_ (fun l hl => (hfactor l hl.2 i).ne')
      cases σ i <;> simp only [freeEnzyme] <;> fun_prop
    · change ContinuousOn (fun l : ℝ => l / k (.cat i)) _
      fun_prop
  have hf0 : f 0 = 0 := by simp [f, substrateTotal, equilibriumAt]
  have hxs (i : Fin m) : 0 ≤ equilibriumAt σ k T L (.sub i) :=
    (div_pos (mul_pos (substrateCoeff_pos hk i) hL) (hfactor L le_rfl i)).le
  have hcs (i : Fin m) : 0 ≤ equilibriumAt σ k T L (.cmp i) := (div_pos hL (hk _)).le
  have hfL : S ≤ f L := by
    cases h : σ j with
    | none =>
      have hLC : L * C = S := by
        rw [← hj]
        simp only [U, h, Option.elim]
        exact div_mul_cancel₀ _ hC.ne'
      have hsum : ∑ i, equilibriumAt σ k T L (.cmp i) = S := by
        simp only [equilibriumAt, mkState_cmp, div_eq_mul_inv, ← Finset.mul_sum]
        exact hLC
      simpa [f, substrateTotal, Finset.sum_add_distrib, hsum] using
        add_le_add_right (Finset.sum_nonneg fun i _ => hxs i) S
    | some a =>
      have hEq : L * (substrateCoeff k j + S * enzymeOccupation σ k a) = S * T a := by
        rw [← hj]
        simp only [U, h, Option.elim]
        exact div_mul_cancel₀ _ (hden j a).ne'
      have hxj : equilibriumAt σ k T L (.sub j) = S := by
        simp only [equilibriumAt, mkState_sub, h, Option.elim]
        apply (div_eq_iff (hfreeL a).ne').2
        unfold freeEnzyme
        nlinarith only [hEq]
      have hs : S ≤ ∑ i, equilibriumAt σ k T L (.sub i) := by
        rw [← hxj]
        exact Finset.single_le_sum (fun i _ => hxs i) (Finset.mem_univ j)
      exact hs.trans (by
        simp only [f, substrateTotal, Finset.sum_add_distrib]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hcs i))
  obtain ⟨l, hl, heq⟩ := intermediate_value_Icc hL.le hf
    (show S ∈ Icc (f 0) (f L) from ⟨by simpa only [hf0] using hS.le, hfL⟩)
  have hlpos : 0 < l := by
    by_contra! hn
    have he : l = 0 := le_antisymm hn hl.1
    rw [he, hf0] at heq
    exact hS.ne' heq.symm
  exact ⟨l, hlpos, hfree l hl.2, heq⟩

theorem cycleNetwork_existsUnique_posEquilibrium
    (m r : ℕ) (hm : 0 < m) (σ : Fin m → Option (Fin r))
    (k : Rates (CycleRxn m)) (hk : PosRates k)
    (x₀ : CycleSpecies m r → ℝ) (hx₀ : IsPos x₀) :
    ∃! xStar, (cycleNetwork m r hm σ).PosCompatClass x₀ xStar ∧
      (cycleNetwork m r hm σ).IsPosEquilibrium k xStar := by
  let : Nonempty (Fin m) := ⟨firstIdx hm⟩
  have hS : 0 < substrateTotal x₀ :=
    Finset.sum_pos (fun i _ => add_pos (hx₀ (.sub i)) (hx₀ (.cmp i))) Finset.univ_nonempty
  have hT (a : Fin r) : 0 < enzymeTotal σ x₀ a :=
    add_pos_of_pos_of_nonneg (hx₀ _) (Finset.sum_nonneg fun i _ => (hx₀ _).le)
  obtain ⟨l, hL, he, hs⟩ := exists_equilibrium_flux σ hm hk _ hS _ hT
  let xStar := equilibriumAt σ k (enzymeTotal σ x₀) l
  have hxStar := equilibriumAt_isPosEquilibrium hm σ hk _ hL he
  refine ⟨xStar, ⟨(posCompatClass_iff hm σ ..).2 ⟨hxStar.1, hs, by simp [xStar]⟩, hxStar⟩, ?_⟩
  intro y hy
  have hyc := (posCompatClass_iff hm σ ..).1 hy.1
  obtain ⟨l', hl', he', hy'⟩ := eq_equilibriumAt_of_equilibrium hm σ hk hy.2 _ hyc.2.2
  have hsum := hyc.2.1
  rw [hy'] at hsum
  have heq : l' = l := by
    rcases lt_trichotomy l' l with hh | hh | hh
    · have hlt := substrateTotal_equilibriumAt_strict σ hm hk _ hl'.le hh he
      exact False.elim (hlt.ne (hs ▸ hsum))
    · exact hh
    · have hlt := substrateTotal_equilibriumAt_strict σ hm hk _ hL.le hh he'
      exact False.elim (hlt.ne (hs.trans hsum.symm))
  simpa [xStar, heq] using hy'

/-! ## Global positive flow -/

section GlobalFlow

open Metric

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]

private theorem contDiff_massActionVF (N : ReactionNetwork S C R) (k : Rates R) :
    ContDiff ℝ 1 (N.massActionVF k) := by
  change ContDiff ℝ 1 (fun x => N.massActionVF k x)
  simp_rw [ReactionNetwork.massActionVF_eq_sum]
  unfold monomial
  fun_prop

omit [DecidableEq S] in
private theorem segment_agree {W : (S → ℝ) → (S → ℝ)} {K : ℝ≥0} (hW : LipschitzWith K W)
    {z : S → ℝ} {a b : ℝ} {f g : ℝ → S → ℝ}
    (hf : IsForwardSolutionSegment W z f a) (hg : IsForwardSolutionSegment W z g b) :
    EqOn f g (Icc 0 (min a b)) := by
  have sa : Icc 0 (min a b) ⊆ Icc 0 a := Icc_subset_Icc_right (min_le_left ..)
  have sb : Icc 0 (min a b) ⊆ Icc 0 b := Icc_subset_Icc_right (min_le_right ..)
  have cf : ContinuousOn f (Icc 0 (min a b)) :=
    fun t ht => (hf.2 t (sa ht)).continuousWithinAt.mono sa
  have cg : ContinuousOn g (Icc 0 (min a b)) :=
    fun t ht => (hg.2 t (sb ht)).continuousWithinAt.mono sb
  apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => W) (s := fun _ => univ)
    (fun _ _ => hW.lipschitzOnWith) cf _ (fun _ _ => mem_univ _) cg _ (fun _ _ => mem_univ _)
    (hf.1.trans hg.1.symm)
  · intro t ht
    have ha : t ∈ Ico 0 a := ⟨ht.1, ht.2.trans_le (min_le_left ..)⟩
    exact (hf.2 t ⟨ha.1, ha.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ha)
  · intro t ht
    have hb : t ∈ Ico 0 b := ⟨ht.1, ht.2.trans_le (min_le_right ..)⟩
    exact (hg.2 t ⟨hb.1, hb.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hb)

omit [DecidableEq S] in
private theorem bounded_global {W : (S → ℝ) → (S → ℝ)} {K : ℝ≥0}
    (hK : LipschitzWith K W) (hbound : ∃ L : ℝ, ∀ x, ‖W x‖ ≤ L) (z : S → ℝ) :
    ∃ x, IsGlobalForwardSolution W z x := by
  obtain ⟨L, hL⟩ := hbound
  let l : ℝ≥0 := ⟨L, (norm_nonneg (W z)).trans (hL z)⟩
  let H (t : ℝ) := |t| + 1
  have hH (t : ℝ) : 0 < H t := by dsimp [H]; positivity
  have htH (t : ℝ) : t < H t := by dsimp [H]; linarith [le_abs_self t]
  have seg (t : ℝ) : ∃ x, IsForwardSolutionSegment W z x (H t) := by
    let a : ℝ≥0 := l * ⟨H t, (hH t).le⟩
    let t₀ : Icc (0 : ℝ) (H t) := ⟨0, le_rfl, (hH t).le⟩
    have hpic : IsPicardLindelof (fun _ => W) t₀ z a 0 l K :=
      IsPicardLindelof.of_time_independent (fun x _ => hL x) hK.lipschitzOnWith
        (by simp [t₀, a, (hH t).le]; exact le_rfl)
    exact hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose X hs using seg
  let g := fun t => X t t
  refine ⟨g, (isGlobalForwardSolution_iff_ici W z g).2 ⟨(hs 0).1, ?_⟩⟩
  intro t ht
  have hn : Icc 0 (H t) ∈ 𝓝[Ici 0] t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (htH t))]
      with u hu hu'
    exact ⟨hu, hu'.le⟩
  have he : g =ᶠ[𝓝[Ici 0] t] X t := by
    filter_upwards [hn] with u hu
    exact segment_agree hK (hs u) (hs t) ⟨hu.1, le_min (htH u).le hu.2⟩
  exact ((hs t).2 t ⟨ht, (htH t).le⟩).mono_of_mem_nhdsWithin hn
    |>.congr_of_eventuallyEq_of_mem he ht

omit [DecidableEq S] in
private theorem global_segment {W : (S → ℝ) → (S → ℝ)} {z : S → ℝ} {x : ℝ → S → ℝ}
    (h : IsGlobalForwardSolution W z x) (T : ℝ) : IsForwardSolutionSegment W z x T :=
  ⟨h.1.1, fun t ht => (h.1.2 t ht.1).mono (fun _ hu => hu.1)⟩

omit [DecidableEq S] in
private theorem monomial_pos {x : S → ℝ} (hx : IsPos x) (y : S → ℕ) :
    0 < monomial y x :=
  Finset.prod_pos fun i _ => pow_pos (hx i) _

private def reducedExponent (y : S → ℕ) (i j : S) : ℕ :=
  if j = i then y j - 1 else y j

private theorem monomial_factor (y : S → ℕ) (x : S → ℝ) (i : S) (hi : 0 < y i) :
    monomial y x = x i * monomial (reducedExponent y i) x := by
  have hpow : x i ^ y i = x i * x i ^ (y i - 1) := by
    conv_lhs => rw [show y i = y i - 1 + 1 by omega, pow_succ']
  have hprod :
      (∏ j ∈ Finset.univ.erase i, x j ^ y j) =
        ∏ j ∈ Finset.univ.erase i, x j ^ reducedExponent y i j :=
    Finset.prod_congr rfl fun j hj => by simp [reducedExponent, Finset.ne_of_mem_erase hj]
  unfold monomial
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hpow, mul_assoc, hprod]
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp [reducedExponent]

private theorem exists_loss_bound (N : ReactionNetwork S C R) {k : Rates R}
    (hk : PosRates k) (M : ℝ) (i : S) :
    ∃ K ≥ 0, ∀ x : S → ℝ, IsPos x → (∀ j, x j ≤ M) →
      -K * x i ≤ N.massActionVF k x i := by
  let b : S → ℝ := fun _ => max M 1
  have hb : IsPos b := fun _ => zero_lt_one.trans_le (le_max_right M 1)
  let A (r : R) := k r * |N.rxnVec r i| *
    monomial (reducedExponent (N.complexVec (N.source r)) i) b
  have hA (r : R) : 0 ≤ A r :=
    mul_nonneg (mul_nonneg (hk r).le (abs_nonneg _)) (monomial_pos hb _).le
  refine ⟨∑ r, A r, Finset.sum_nonneg fun r _ => hA r, ?_⟩
  intro x hx hM
  rw [ReactionNetwork.massActionVF_apply, ← Finset.sum_neg_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro r _
  by_cases hr : 0 ≤ N.rxnVec r i
  · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hA r)) (hx i).le).trans
      (mul_nonneg (mul_nonneg (hk r).le (monomial_pos hx _).le) hr)
  · have hneg := lt_of_not_ge hr
    have hi : 0 < N.complexVec (N.source r) i := by
      by_contra! h
      rw [ReactionNetwork.rxnVec, Nat.eq_zero_of_le_zero h, Nat.cast_zero, sub_zero] at hneg
      exact (not_lt_of_ge (Nat.cast_nonneg _)) hneg
    let y := reducedExponent (N.complexVec (N.source r)) i
    have hmono : monomial y x ≤ monomial y b := by
      apply Finset.prod_le_prod₀
      · exact fun j _ => pow_nonneg (hx j).le _
      · exact fun j _ => pow_le_pow_left₀ (hx j).le ((hM j).trans (le_max_left M 1)) _
    rw [monomial_factor _ _ _ hi]
    change -(k r * |N.rxnVec r i| * monomial y b) * x i ≤
      k r * (x i * monomial y x) * N.rxnVec r i
    rw [abs_of_neg hneg]
    have h := mul_le_mul_of_nonpos_right hmono
      (show k r * x i * N.rxnVec r i ≤ 0 from
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk r).le (hx i).le) hneg.le)
    convert h using 1 <;> ring

/-- A scalar cutoff taking values in `[0, 1]` preserves finite-time positivity. -/
private theorem positive_of_scaled_solution (N : ReactionNetwork S C R) {k : Rates R}
    (hk : PosRates k) {α : (S → ℝ) → ℝ} (hα₀ : ∀ p, 0 ≤ α p) (hα₁ : ∀ p, α p ≤ 1)
    {x₀ : S → ℝ} (hx₀ : IsPos x₀) {x : ℝ → S → ℝ}
    (sol : IsGlobalForwardSolution (fun p => α p • N.massActionVF k p) x₀ x) :
    ∀ T ≥ 0, IsPos (x T) := by
  intro T hT
  by_contra hbad
  let I := Icc (0 : ℝ) T
  let positive : Set (S → ℝ) := {p | IsPos p}
  have hopen : IsOpen positive := by
    change IsOpen {p : S → ℝ | ∀ i, 0 < p i}
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hcont : ContinuousOn x I := fun t ht => ((global_segment sol T).2 t ht).continuousWithinAt
  -- A first exit from the positive orthant exists if positivity fails by time T.
  let failed := I ∩ x ⁻¹' positiveᶜ
  have hcompact : IsCompact failed := by
    apply isCompact_Icc.of_isClosed_subset
    · exact hcont.preimage_isClosed_of_isClosed isClosed_Icc hopen.isClosed_compl
    · exact inter_subset_left
  obtain ⟨τ, hτ⟩ := hcompact.exists_isLeast ⟨T, ⟨hT, le_rfl⟩, hbad⟩
  have hτmem : τ ∈ I := hτ.1.1
  have hbefore (t : ℝ) (ht₀ : 0 ≤ t) (htτ : t < τ) : IsPos (x t) := by
    by_contra ht
    exact (not_le_of_gt htτ) (hτ.2 ⟨⟨ht₀, htτ.le.trans hτmem.2⟩, ht⟩)
  obtain ⟨i, hi⟩ := not_forall.mp hτ.1.2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  obtain ⟨K, hK, hLoss⟩ := exists_loss_bound N hk M i
  let f (t : ℝ) := x t i * Real.exp (K * t)
  let D (t : ℝ) := ((α (x t) • N.massActionVF k (x t)) i + K * x t i) * Real.exp (K * t)
  have hsub : Icc 0 τ ⊆ I := Icc_subset_Icc_right hτmem.2
  have hf : ContinuousOn f (Icc 0 τ) := by
    exact ((continuous_apply i).comp_continuousOn (hcont.mono hsub)).mul
      (by fun_prop : Continuous (fun t : ℝ => Real.exp (K * t))).continuousOn
  have hder (t : ℝ) (ht : t ∈ interior (Icc 0 τ)) :
      HasDerivWithinAt f (D t) (interior (Icc 0 τ)) t := by
    rw [interior_Icc] at ht
    have hxi := hasDerivAt_pi.mp (sol.2 t ht.1) i
    have hlin : HasDerivAt (fun u : ℝ => K * u) K t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul K
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (K * u)) (Real.exp (K * t) * K) t :=
      (Real.hasDerivAt_exp (K * t)).comp t hlin
    apply HasDerivAt.hasDerivWithinAt
    convert hxi.mul hexp using 1
    dsimp [D]
    ring
  have hD (t : ℝ) (ht : t ∈ interior (Icc 0 τ)) : 0 ≤ D t := by
    rw [interior_Icc] at ht
    have hp := hbefore t ht.1.le ht.2
    have hcoord (j : S) : x t j ≤ M :=
      (le_abs_self _).trans ((norm_le_pi_norm (x t) j).trans (hM t (hsub ⟨ht.1.le, ht.2.le⟩)))
    have h₁ := mul_le_mul_of_nonneg_left (hLoss (x t) hp hcoord) (hα₀ (x t))
    have h₂ := mul_le_mul_of_nonpos_right (hα₁ (x t))
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) (hp i).le)
    dsimp [D]
    exact mul_nonneg (by linarith only [h₁, h₂]) (Real.exp_pos _).le
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 τ) hf hder hD
  have hCompare := hmono ⟨le_rfl, hτmem.1⟩ ⟨hτmem.1, le_rfl⟩ hτmem.1
  have hinit : 0 < f 0 := by
    dsimp [f]
    rw [sol.1.1]
    exact mul_pos (hx₀ i) (Real.exp_pos _)
  exact hi (pos_of_mul_pos_left (hinit.trans_le hCompare) (Real.exp_pos _).le)

end GlobalFlow

private theorem sub_le_substrateTotal {u : State m r} (hu : IsPos u) (i : Fin m) :
    u (.sub i) ≤ substrateTotal u :=
  (le_add_of_nonneg_right (hu (.cmp i)).le).trans
    (Finset.single_le_sum (fun j _ => add_nonneg (hu (.sub j)).le (hu (.cmp j)).le) (Finset.mem_univ i))

private theorem cmp_le_substrateTotal {u : State m r} (hu : IsPos u) (i : Fin m) :
    u (.cmp i) ≤ substrateTotal u :=
  (le_add_of_nonneg_left (hu (.sub i)).le).trans
    (Finset.single_le_sum (fun j _ => add_nonneg (hu (.sub j)).le (hu (.cmp j)).le) (Finset.mem_univ i))

private theorem enzymeTotal_nonneg {u : State m r} (hu : IsPos u) (a : Fin r) :
    0 ≤ enzymeTotal σ u a :=
  add_nonneg (hu _).le (Finset.sum_nonneg fun i _ => (hu (.cmp i)).le)

private theorem substrateTotal_nonneg {u : State m r} (hu : IsPos u) : 0 ≤ substrateTotal u :=
  Finset.sum_nonneg fun i _ => add_nonneg (hu (.sub i)).le (hu (.cmp i)).le

private theorem coordinate_le_total {u : State m r} (hu : IsPos u) (s : CycleSpecies m r) :
    u s ≤ substrateTotal u + ∑ a, enzymeTotal σ u a := by
  have hT := Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) => enzymeTotal_nonneg σ hu a)
  cases s with
  | sub i => exact (sub_le_substrateTotal hu i).trans (le_add_of_nonneg_right hT)
  | cmp i => exact (cmp_le_substrateTotal hu i).trans (le_add_of_nonneg_right hT)
  | enz a =>
    calc
      u (.enz a) ≤ enzymeTotal σ u a := le_add_of_nonneg_right
        (Finset.sum_nonneg fun i _ => (hu (.cmp i)).le)
      _ ≤ ∑ b, enzymeTotal σ u b :=
        Finset.single_le_sum (fun b _ => enzymeTotal_nonneg σ hu b) (Finset.mem_univ a)
      _ ≤ _ := le_add_of_nonneg_left (substrateTotal_nonneg hu)

private theorem linear_conserved {W : State m r → State m r} {x₀ : State m r}
    {x : ℝ → State m r} (sol : IsGlobalForwardSolution W x₀ x)
    (L : State m r →ₗ[ℝ] ℝ) (hL : ∀ u, L (W u) = 0) (t : ℝ) (ht : 0 ≤ t) :
    L (x t) = L x₀ := by
  have hd (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt (fun u => L (x u)) 0 (Ici 0) s := by
    change HasDerivWithinAt (L ∘ x) 0 (Ici 0) s
    simpa only [LinearMap.coe_toContinuousLinearMap', hL] using
      L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s (sol.1.2 s hs)
  have hcont : ContinuousOn (fun u => L (x u)) (Icc 0 t) :=
    fun s hs => ((hd s hs.1).mono Icc_subset_Ici_self).continuousWithinAt
  have he := constant_of_has_deriv_right_zero (a := 0) (b := t) hcont
    (fun s (hs : s ∈ Ico 0 t) => (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1))
      t ⟨ht, le_rfl⟩
  simpa [sol.1.1] using he

theorem exists_global_pos_solution
    (m r : ℕ) (hm : 0 < m) (σ : Fin m → Option (Fin r))
    (k : Rates (CycleRxn m)) (hk : PosRates k)
    (x₀ : CycleSpecies m r → ℝ) (hx₀ : IsPos x₀) :
    ∃ x : ℝ → CycleSpecies m r → ℝ,
      IsGlobalForwardSolution ((cycleNetwork m r hm σ).massActionVF k) x₀ x ∧
      ∀ t ≥ 0, (cycleNetwork m r hm σ).PosCompatClass x₀ (x t) := by
  let N := cycleNetwork m r hm σ
  let M := substrateTotal x₀ + ∑ a, enzymeTotal σ x₀ a
  have hM : 0 ≤ M := add_nonneg (substrateTotal_nonneg hx₀)
    (Finset.sum_nonneg fun a _ => enzymeTotal_nonneg σ hx₀ a)
  let bump : ContDiffBump (0 : State m r) :=
    ⟨M + 1, M + 1 + 1, by linarith, lt_add_one _⟩
  let W (u : State m r) := bump u • N.massActionVF k u
  have hsmooth : ContDiff ℝ 1 W := bump.contDiff.smul (contDiff_massActionVF N k)
  have hcompact : HasCompactSupport W := bump.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hsmooth.lipschitzWith_of_hasCompactSupport hcompact (by norm_num)
  obtain ⟨x, sol⟩ := bounded_global hK (hcompact.exists_bound_of_continuous hsmooth.continuous) x₀
  have hpos := positive_of_scaled_solution N hk (α := bump) bump.nonneg'
    (fun _ => bump.le_one) hx₀ sol
  have hmem (u : State m r) : W u ∈ N.stoichSubspace :=
    Submodule.smul_mem _ _ (massActionVF_mem_stoich hm σ k u)
  have hS (t : ℝ) (ht : 0 ≤ t) : substrateTotal (x t) = substrateTotal x₀ := by
    simpa using linear_conserved sol substrateTotalLin
      (fun u => by simpa using substrateTotal_stoich hm σ (hmem u)) t ht
  have hT (t : ℝ) (ht : 0 ≤ t) (a : Fin r) : enzymeTotal σ (x t) a = enzymeTotal σ x₀ a := by
    simpa using linear_conserved sol (enzymeTotalLin σ a)
      (fun u => by simpa using enzymeTotal_stoich hm σ (hmem u) a) t ht
  have hone (t : ℝ) (ht : 0 ≤ t) : bump (x t) = 1 := by
    apply bump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by change 0 ≤ M + 1; linarith)).2
    intro s
    rw [Real.norm_eq_abs, abs_of_pos (hpos t ht s)]
    have h := coordinate_le_total σ (hpos t ht) s
    simp only [hS t ht, hT t ht] at h
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨x, (isGlobalForwardSolution_iff_ici ..).2 ⟨sol.1.1, fun t ht => ?_⟩, fun t ht => ?_⟩
  · simpa only [W, hone t ht, one_smul] using sol.1.2 t ht
  · exact (posCompatClass_iff hm σ ..).2 ⟨hpos t ht, hS t ht, hT t ht⟩

/-! ## Reduced dynamics -/

abbrev ReducedState (m : ℕ) := EuclideanSpace ℝ (RedIdx m)

def keptSpecies {r : ℕ} : RedIdx m → CycleSpecies m r :=
  Sum.elim (fun i => .sub (keptIdx i)) CycleSpecies.cmp

/-- Extract the first `m - 1` substrates and all intermediates. -/
def projState (_hm : 0 < m) : State m r →L[ℝ] ReducedState m :=
  (EuclideanSpace.equiv (RedIdx m) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (keptSpecies j)))

@[simp] theorem projState_apply (u : State m r) (j : RedIdx m) :
    projState hm u j = u (keptSpecies j) := rfl

private def liftSubLinear (i : Fin m) : ReducedState m →L[ℝ] ℝ :=
  if h : i.1 < m - 1 then EuclideanSpace.proj (.inl ⟨i.1, h⟩)
  else -(∑ j : RedIdx m, EuclideanSpace.proj j)

private def liftEnzLinear (a : Fin r) : ReducedState m →L[ℝ] ℝ :=
  -(∑ j ∈ Finset.univ.filter (fun j => σ j = some a), EuclideanSpace.proj (.inr j))

/-- Linear part of the affine embedding at fixed totals. -/
def liftLinear (_hm : 0 < m) (σ : Fin m → Option (Fin r)) : ReducedState m →L[ℝ] State m r :=
  ContinuousLinearMap.pi fun s =>
    match s with
    | .sub i => liftSubLinear i
    | .enz a => liftEnzLinear σ a
    | .cmp i => EuclideanSpace.proj (.inr i)

private def liftOffset (S : ℝ) (T : Fin r → ℝ) : State m r :=
  mkState (fun i => if i = lastIdx hm then S else 0) T 0

/-- Recover the last substrate and the enzymes from their prescribed totals. -/
def liftState (hm : 0 < m) (σ : Fin m → Option (Fin r)) (S : ℝ) (T : Fin r → ℝ) (u : ReducedState m) : State m r :=
  liftLinear hm σ u + liftOffset hm S T

private theorem keptIdx_ne_last (i : Fin (m - 1)) : keptIdx i ≠ lastIdx hm := by
  intro h
  exact i.isLt.ne (congrArg Fin.val h)

@[simp] theorem liftState_sub_kept (S : ℝ) (T : Fin r → ℝ) (u : ReducedState m)
    (i : Fin (m - 1)) : liftState hm σ S T u (.sub (keptIdx i)) = u (.inl i) := by
  simp [liftState, liftLinear, liftSubLinear, liftOffset, keptIdx_ne_last,
    show (keptIdx i).1 < m - 1 from i.isLt]
  rfl

@[simp] theorem liftState_sub_last (S : ℝ) (T : Fin r → ℝ) (u : ReducedState m) :
    liftState hm σ S T u (.sub (lastIdx hm)) =
      S - (∑ j : Fin (m - 1), u (.inl j)) - ∑ j : Fin m, u (.inr j) := by
  simp [liftState, liftLinear, liftSubLinear, liftOffset, lastIdx, Fintype.sum_sum_type]
  ring

@[simp] theorem liftState_cmp (S : ℝ) (T : Fin r → ℝ) (u : ReducedState m) (i : Fin m) :
    liftState hm σ S T u (.cmp i) = u (.inr i) := by
  simp [liftState, liftLinear, liftOffset]

@[simp] theorem liftState_enz (S : ℝ) (T : Fin r → ℝ) (u : ReducedState m) (a : Fin r) :
    liftState hm σ S T u (.enz a) = T a -
      ∑ j ∈ Finset.univ.filter (fun j => σ j = some a), u (.inr j) := by
  simp [liftState, liftLinear, liftEnzLinear, liftOffset, sub_eq_add_neg, add_comm]

@[simp] theorem substrateTotal_liftState (S : ℝ) (T : Fin r → ℝ) (u : ReducedState m) :
    substrateTotal (liftState hm σ S T u) = S := by
  rw [substrateTotal, Finset.sum_add_distrib, sum_fin_kept_last hm (fun i => liftState hm σ S T u (.sub i))]
  simp only [liftState_sub_kept, liftState_sub_last, liftState_cmp]
  ring

@[simp] theorem enzymeTotal_liftState (S : ℝ) (T : Fin r → ℝ) (u : ReducedState m) (a : Fin r) :
    enzymeTotal σ (liftState hm σ S T u) a = T a := by
  simp [enzymeTotal]

@[simp] theorem projState_liftState (S : ℝ) (T : Fin r → ℝ) (u : ReducedState m) :
    projState hm (liftState hm σ S T u) = u := by
  ext j
  cases j <;> simp [keptSpecies]

theorem liftState_projState (v : State m r) :
    liftState hm σ (substrateTotal v) (enzymeTotal σ v) (projState hm v) = v := by
  funext s
  cases s with
  | cmp i => simp [keptSpecies]
  | enz a => simp [enzymeTotal, keptSpecies]
  | sub i =>
    by_cases hi : i.1 < m - 1
    · let j : Fin (m - 1) := ⟨i.1, hi⟩
      change liftState hm σ (substrateTotal v) (enzymeTotal σ v) (projState hm v)
        (.sub (keptIdx j)) = v (.sub (keptIdx j))
      simp [keptSpecies]
    · have hil : i = lastIdx hm := Fin.ext (by have := i.isLt; change i.1 = m - 1; omega)
      subst i
      rw [liftState_sub_last, substrateTotal, Finset.sum_add_distrib,
        sum_fin_kept_last hm (fun i => v (.sub i))]
      simp only [projState_apply, keptSpecies, Sum.elim_inl, Sum.elim_inr]
      ring

private theorem liftState_projState_of_totals {v : State m r} {S : ℝ} {T : Fin r → ℝ}
    (hS : substrateTotal v = S) (hT : ∀ a, enzymeTotal σ v a = T a) :
    liftState hm σ S T (projState hm v) = v := by
  rw [← hS, ← funext hT, liftState_projState]

theorem liftLinear_projState_of_mem_stoich {v : State m r}
    (hv : v ∈ (cycleNetwork m r hm σ).stoichSubspace) :
    liftLinear hm σ (projState hm v) = v := by
  obtain ⟨hS, hT⟩ := (mem_stoichSubspace_iff hm σ v).1 hv
  have h := liftState_projState_of_totals hm σ hS hT
  have hz : liftOffset hm 0 (fun _ : Fin r => 0) = 0 := by
    funext s
    cases s <;> simp [liftOffset]
  simpa only [liftState, hz, add_zero] using h

theorem contDiff_liftState (S : ℝ) (T : Fin r → ℝ) :
    ContDiff ℝ 1 (liftState hm σ S T) :=
  (liftLinear hm σ).contDiff.add contDiff_const

def reducedDomain (S : ℝ) (T : Fin r → ℝ) : Set (ReducedState m) :=
  {u | IsPos (liftState hm σ S T u)}

theorem isOpen_reducedDomain (S : ℝ) (T : Fin r → ℝ) :
    IsOpen (reducedDomain hm σ S T) := by
  change IsOpen {u | ∀ s, 0 < liftState hm σ S T u s}
  rw [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro s
  exact isOpen_lt continuous_const
    ((continuous_apply s).comp (contDiff_liftState hm σ S T).continuous)

theorem isBounded_reducedDomain (S : ℝ) (T : Fin r → ℝ) :
    Bornology.IsBounded (reducedDomain hm σ S T) := by
  refine isBounded_iff_forall_norm_le.2 ⟨‖projState (r := r) hm‖ * (S + ∑ a, T a), ?_⟩
  intro u hu
  let v := liftState hm σ S T u
  have hv : IsPos v := hu
  have hM : 0 ≤ S + ∑ a, T a := by
    rw [← substrateTotal_liftState hm σ S T u]
    simp_rw [← enzymeTotal_liftState hm σ S T u]
    exact add_nonneg (substrateTotal_nonneg hv) (Finset.sum_nonneg fun a _ => enzymeTotal_nonneg σ hv a)
  have hnorm : ‖v‖ ≤ S + ∑ a, T a := by
    apply (pi_norm_le_iff_of_nonneg hM).2
    intro s
    rw [Real.norm_eq_abs, abs_of_pos (hv s)]
    simpa only [v, substrateTotal_liftState, enzymeTotal_liftState] using coordinate_le_total σ hv s
  calc
    ‖u‖ = ‖projState hm v‖ := by rw [projState_liftState]
    _ ≤ ‖projState (r := r) hm‖ * ‖v‖ := (projState hm).le_opNorm v
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)

def reducedVF (k : Rates (CycleRxn m)) (S : ℝ) (T : Fin r → ℝ) :
    ReducedState m → ReducedState m :=
  projState hm ∘ (cycleNetwork m r hm σ).massActionVF k ∘ liftState hm σ S T

theorem contDiff_reducedVF (k : Rates (CycleRxn m)) (S : ℝ) (T : Fin r → ℝ) :
    ContDiff ℝ 1 (reducedVF hm σ k S T) :=
  (projState hm).contDiff.comp
    ((contDiff_massActionVF _ k).comp (contDiff_liftState hm σ S T))

theorem reducedVF_eq_zero_iff (k : Rates (CycleRxn m)) (S : ℝ) (T : Fin r → ℝ)
    {u : ReducedState m} (hu : u ∈ reducedDomain hm σ S T) :
    reducedVF hm σ k S T u = 0 ↔
      (cycleNetwork m r hm σ).IsPosEquilibrium k (liftState hm σ S T u) := by
  let v := liftState hm σ S T u
  let w := (cycleNetwork m r hm σ).massActionVF k v
  have h := liftLinear_projState_of_mem_stoich hm σ (massActionVF_mem_stoich hm σ k v)
  change projState hm w = 0 ↔ IsPos v ∧ w = 0
  constructor
  · intro hz
    rw [show projState hm w = 0 from hz, map_zero] at h
    exact ⟨hu, h.symm⟩
  · rintro ⟨_, hw⟩
    rw [hw, map_zero]

/-- The library's forward solution predicate transported through Euclidean coordinates. -/
abbrev IsReducedForwardSolution (F : ReducedState m → ReducedState m)
    (u₀ : ReducedState m) (u : ℝ → ReducedState m) : Prop :=
  let e := EuclideanSpace.equiv (RedIdx m) ℝ
  IsGlobalForwardSolution (e ∘ F ∘ e.symm) (e u₀) (e ∘ u)

theorem isReducedForwardSolution_iff {F : ReducedState m → ReducedState m}
    {u₀ : ReducedState m} {u : ℝ → ReducedState m} :
    IsReducedForwardSolution F u₀ u ↔
      u 0 = u₀ ∧ ∀ t ≥ 0, HasDerivWithinAt u (F (u t)) (Ici 0) t := by
  let e := EuclideanSpace.equiv (RedIdx m) ℝ
  change IsGlobalForwardSolution (e ∘ F ∘ e.symm) (e u₀) (e ∘ u) ↔ _
  rw [isGlobalForwardSolution_iff_ici]
  constructor
  · intro h
    refine ⟨e.injective h.1, fun t ht => ?_⟩
    have hd := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (h.2 t ht)
    simpa only [Function.comp_apply, Function.comp_def, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using hd
  · rintro ⟨h₀, hu⟩
    refine ⟨congrArg e h₀, fun t ht => ?_⟩
    have hd := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hu t ht)
    simpa only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using hd

theorem liftState_globalForwardSolution (k : Rates (CycleRxn m)) (S : ℝ) (T : Fin r → ℝ)
    {u₀ : ReducedState m} {u : ℝ → ReducedState m}
    (sol : IsReducedForwardSolution (reducedVF hm σ k S T) u₀ u)
    (hu : ∀ t ≥ 0, u t ∈ reducedDomain hm σ S T) :
    IsGlobalForwardSolution ((cycleNetwork m r hm σ).massActionVF k)
      (liftState hm σ S T u₀) (liftState hm σ S T ∘ u) ∧
      ∀ t ≥ 0, (cycleNetwork m r hm σ).PosCompatClass
        (liftState hm σ S T u₀) (liftState hm σ S T (u t)) := by
  obtain ⟨h₀, hd⟩ := isReducedForwardSolution_iff.1 sol
  constructor
  · apply (isGlobalForwardSolution_iff_ici ..).2
    refine ⟨congrArg (liftState hm σ S T) h₀, fun t ht => ?_⟩
    have ha := ((liftLinear hm σ).hasFDerivAt (x := u t)).add_const (liftOffset hm S T)
    have h := ha.comp_hasDerivWithinAt t (hd t ht)
    have he : liftLinear hm σ (reducedVF hm σ k S T (u t)) =
        (cycleNetwork m r hm σ).massActionVF k (liftState hm σ S T (u t)) :=
      liftLinear_projState_of_mem_stoich hm σ (massActionVF_mem_stoich hm σ k _)
    rw [he] at h
    exact h
  · intro t ht
    exact (posCompatClass_iff hm σ ..).2 ⟨hu t ht, by simp, by simp⟩

theorem projState_globalForwardSolution (k : Rates (CycleRxn m)) {x₀ : State m r}
    {x : ℝ → State m r}
    (sol : IsGlobalForwardSolution ((cycleNetwork m r hm σ).massActionVF k) x₀ x)
    (hx : ∀ t ≥ 0, (cycleNetwork m r hm σ).PosCompatClass x₀ (x t)) :
    IsReducedForwardSolution
      (reducedVF hm σ k (substrateTotal x₀) (enzymeTotal σ x₀)) (projState hm x₀) (projState hm ∘ x) ∧
      ∀ t ≥ 0, (projState hm ∘ x) t ∈ reducedDomain hm σ (substrateTotal x₀) (enzymeTotal σ x₀) := by
  have h (t : ℝ) (ht : 0 ≤ t) :=
    (posCompatClass_iff hm σ ..).1 (hx t ht)
  have hLift (t : ℝ) (ht : 0 ≤ t) :=
    liftState_projState_of_totals hm σ (h t ht).2.1 (h t ht).2.2
  constructor
  · apply isReducedForwardSolution_iff.2
    refine ⟨congrArg (projState hm) sol.1.1, fun t ht => ?_⟩
    simpa only [reducedVF, Function.comp_apply, hLift t ht] using
      (projState hm).hasFDerivAt.comp_hasDerivWithinAt t (sol.1.2 t ht)
  · intro t ht
    change IsPos (liftState hm σ (substrateTotal x₀) (enzymeTotal σ x₀) (projState hm (x t)))
    rw [hLift t ht]
    exact (h t ht).1

theorem exists_global_reduced_solution (k : Rates (CycleRxn m)) (hk : PosRates k)
    (S : ℝ) (T : Fin r → ℝ) {u₀ : ReducedState m}
    (hu₀ : u₀ ∈ reducedDomain hm σ S T) :
    ∃ u, IsReducedForwardSolution (reducedVF hm σ k S T) u₀ u ∧
      ∀ t ≥ 0, u t ∈ reducedDomain hm σ S T := by
  obtain ⟨x, sol, hx⟩ := exists_global_pos_solution m r hm σ k hk _ hu₀
  have hT : enzymeTotal σ (liftState hm σ S T u₀) = T := funext (enzymeTotal_liftState hm σ S T u₀)
  exact ⟨projState hm ∘ x, by simpa [hT] using projState_globalForwardSolution hm σ k sol hx⟩

theorem liftState_projState_eqOn {x₀ : State m r} {x : ℝ → State m r}
    (hx : ∀ t ≥ 0, (cycleNetwork m r hm σ).PosCompatClass x₀ (x t)) :
    EqOn (liftState hm σ (substrateTotal x₀) (enzymeTotal σ x₀) ∘ projState hm ∘ x) x (Ici 0) :=
  fun t ht => by
    have h := (posCompatClass_iff hm σ ..).1 (hx t ht)
    exact liftState_projState_of_totals hm σ h.2.1 h.2.2

theorem tendsto_projState_iff {xStar : State m r} {x : ℝ → State m r}
    (hx : ∀ t ≥ 0, (cycleNetwork m r hm σ).PosCompatClass xStar (x t)) :
    Tendsto x atTop (𝓝 xStar) ↔
      Tendsto (projState hm ∘ x) atTop (𝓝 (projState hm xStar)) := by
  constructor
  · intro h
    exact (projState hm).continuous.continuousAt.tendsto.comp h
  · intro h
    have hc := (contDiff_liftState hm σ (substrateTotal xStar) (enzymeTotal σ xStar)).continuous
    have hl := hc.continuousAt.tendsto.comp h
    rw [liftState_projState] at hl
    apply hl.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact liftState_projState_eqOn hm σ hx ht

theorem tendsto_liftState_iff (S : ℝ) (T : Fin r → ℝ) {uStar : ReducedState m}
    {u : ℝ → ReducedState m} :
    Tendsto (liftState hm σ S T ∘ u) atTop (𝓝 (liftState hm σ S T uStar)) ↔
      Tendsto u atTop (𝓝 uStar) := by
  constructor
  · intro h
    simpa only [Function.comp_def, projState_liftState] using
      (projState hm).continuous.continuousAt.tendsto.comp h
  · intro h
    exact (contDiff_liftState hm σ S T).continuous.continuousAt.tendsto.comp h

/-! ## Reduced Jacobian -/

/-- Entry of the derivative of the affine embedding in the reduced standard basis. -/
def liftPartial (σ : Fin m → Option (Fin r)) (s : CycleSpecies m r) (j : RedIdx m) : ℝ :=
  match s with
  | .sub i =>
    if h : i.1 < m - 1 then (if j = .inl ⟨i.1, h⟩ then 1 else 0) else -1
  | .enz a => match j with
    | .inl _ => 0
    | .inr b => if σ b = some a then -1 else 0
  | .cmp i => if j = .inr i then 1 else 0

/-- Derivative of the forward binding flux with respect to one retained coordinate. -/
def bindingPartial (σ : Fin m → Option (Fin r)) (k : Rates (CycleRxn m))
    (xStar : State m r) (i : Fin m) (j : RedIdx m) : ℝ :=
  k (.bind i) * enzymeFactor σ xStar i * liftPartial σ (.sub i) j +
    k (.bind i) * xStar (.sub i) *
      (σ i).elim 0 (fun a => liftPartial σ (.enz a) j)

/-- Each column differentiates along the corresponding affine lift of a retained coordinate. -/
def reducedJacobian (k : Rates (CycleRxn m)) (xStar : State m r) :
    Matrix (RedIdx m) (RedIdx m) ℝ :=
  fun i j => match i with
  | .inl a =>
    let b := keptIdx a
    Neg.neg (bindingPartial σ k xStar b j) +
      k (.unbind b) * liftPartial σ (.cmp b) j +
      k (.cat (prevIdx hm b)) * liftPartial σ (.cmp (prevIdx hm b)) j
  | .inr b =>
    bindingPartial σ k xStar b j -
      (k (.unbind b) + k (.cat b)) * liftPartial σ (.cmp b) j

private theorem liftLinear_single (s : CycleSpecies m r) (j : RedIdx m) :
    liftLinear hm σ (EuclideanSpace.single j 1) s = liftPartial σ s j := by
  cases s with
  | sub i =>
    by_cases h : i.1 < m - 1
    · simp [liftLinear, liftSubLinear, liftPartial, h, PiLp.single_apply, eq_comm (a := j)]
    · simp only [liftLinear, ContinuousLinearMap.pi_apply, liftSubLinear, liftPartial, h,
        dite_false, neg_apply, sum_apply,
        EuclideanSpace.coe_proj, PiLp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | cmp i => simp [liftLinear, liftPartial, PiLp.single_apply, eq_comm (a := j)]
  | enz a =>
    cases j with
    | inl i => simp [liftLinear, liftEnzLinear, liftPartial]
    | inr i =>
      simp [liftLinear, liftEnzLinear, liftPartial, PiLp.single_apply, Finset.mem_filter]
      split <;> simp_all

private def liftCoord (s : CycleSpecies m r) : ReducedState m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj s).comp (liftLinear hm σ)

private def bindingDifferential (k : Rates (CycleRxn m)) (xStar : State m r) (i : Fin m) :
    ReducedState m →L[ℝ] ℝ :=
  (k (.bind i) * enzymeFactor σ xStar i) • liftCoord hm σ (.sub i) +
    (k (.bind i) * xStar (.sub i)) • (σ i).elim 0 (fun a => liftCoord hm σ (.enz a))

private def reducedRow (k : Rates (CycleRxn m)) (xStar : State m r) (j : RedIdx m) :
    ReducedState m →L[ℝ] ℝ :=
  match j with
  | .inl a =>
    let b := keptIdx a
    Neg.neg (bindingDifferential hm σ k xStar b) +
      k (.unbind b) • liftCoord hm σ (.cmp b) +
      k (.cat (prevIdx hm b)) • liftCoord hm σ (.cmp (prevIdx hm b))
  | .inr b =>
    bindingDifferential hm σ k xStar b -
      (k (.unbind b) + k (.cat b)) • liftCoord hm σ (.cmp b)

private theorem bindingDifferential_single (k : Rates (CycleRxn m)) (xStar : State m r)
    (i : Fin m) (j : RedIdx m) :
    bindingDifferential hm σ k xStar i (EuclideanSpace.single j 1) =
      bindingPartial σ k xStar i j := by
  cases h : σ i <;> simp [bindingDifferential, bindingPartial, h, liftCoord, liftLinear_single]

private theorem reducedRow_single (k : Rates (CycleRxn m)) (xStar : State m r)
    (i j : RedIdx m) :
    reducedRow hm σ k xStar i (EuclideanSpace.single j 1) = reducedJacobian hm σ k xStar i j := by
  cases i <;> simp [reducedRow, reducedJacobian, bindingDifferential_single, liftCoord, liftLinear_single]

private theorem hasFDerivAt_liftCoord (S : ℝ) (T : Fin r → ℝ)
    (s : CycleSpecies m r) (u : ReducedState m) :
    HasFDerivAt (fun v => liftState hm σ S T v s) (liftCoord hm σ s) u :=
  (liftCoord hm σ s).hasFDerivAt.add_const (liftOffset hm S T s)

private theorem hasFDerivAt_bindingFlux (k : Rates (CycleRxn m)) (S : ℝ) (T : Fin r → ℝ)
    (u : ReducedState m) (i : Fin m) :
    HasFDerivAt (fun v => bindingFlux σ k (liftState hm σ S T v) i)
      (bindingDifferential hm σ k (liftState hm σ S T u) i) u := by
  have hE : HasFDerivAt (fun v => enzymeFactor σ (liftState hm σ S T v) i)
      ((σ i).elim 0 (fun a => liftCoord hm σ (.enz a))) u := by
    cases h : σ i with
    | none => simpa [enzymeFactor, h] using
        (hasFDerivAt_const (c := (1 : ℝ)) (x := u))
    | some a => simpa [enzymeFactor, h] using hasFDerivAt_liftCoord hm σ S T (.enz a) u
  have hh := (hE.const_mul (k (.bind i))).mul (hasFDerivAt_liftCoord hm σ S T (.sub i) u)
  convert hh using 1
  · rfl
  · ext v
    simp [bindingDifferential, mul_assoc, mul_left_comm]

private theorem hasFDerivAt_reducedRow (k : Rates (CycleRxn m)) (S : ℝ) (T : Fin r → ℝ)
    (u : ReducedState m) (j : RedIdx m) :
    HasFDerivAt (fun v => reducedVF hm σ k S T v j)
      (reducedRow hm σ k (liftState hm σ S T u) j) u := by
  cases j with
  | inl a =>
    simp only [reducedVF, Function.comp_apply, projState_apply, keptSpecies, Sum.elim_inl,
      massActionVF_sub, reducedRow]
    exact (((hasFDerivAt_bindingFlux hm σ k S T u (keptIdx a)).neg).add
      ((hasFDerivAt_liftCoord hm σ S T (.cmp (keptIdx a)) u).const_mul _)).add
        ((hasFDerivAt_liftCoord hm σ S T (.cmp (prevIdx hm (keptIdx a))) u).const_mul _)
  | inr b =>
    simp only [reducedVF, Function.comp_apply, projState_apply, keptSpecies, Sum.elim_inr,
      massActionVF_cmp, complexFlux, reducedRow]
    exact (hasFDerivAt_bindingFlux hm σ k S T u b).sub
      ((hasFDerivAt_liftCoord hm σ S T (.cmp b) u).const_mul _)

private theorem sum_smul_euclideanSingle (v : ReducedState m) :
    (∑ j : RedIdx m, v j • EuclideanSpace.single j 1) = v := by
  apply (EuclideanSpace.equiv (RedIdx m) ℝ).injective
  rw [map_sum]
  ext i
  simp [PiLp.single_apply, Finset.sum_apply, mul_ite]

theorem toEuclideanLin_apply_coordinate {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (A : Matrix κ ι ℝ) (v : EuclideanSpace ℝ ι) (i : κ) :
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) v i = ∑ j, A i j * v j :=
  rfl

theorem hasFDerivAt_reducedVF (k : Rates (CycleRxn m)) (xStar : State m r) :
    HasFDerivAt (reducedVF hm σ k (substrateTotal xStar) (enzymeTotal σ xStar))
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (reducedJacobian hm σ k xStar)))
      (projState hm xStar) := by
  let S := substrateTotal xStar
  let T := enzymeTotal σ xStar
  let u := projState hm xStar
  let e := EuclideanSpace.equiv (RedIdx m) ℝ
  have hrow (j : RedIdx m) :
      HasFDerivAt (fun v => reducedVF hm σ k S T v j) (reducedRow hm σ k xStar j) u := by
    simpa only [S, T, u, liftState_projState] using hasFDerivAt_reducedRow hm σ k S T u j
  have hpi := hasFDerivAt_pi.2 hrow
  have hout := e.symm.toContinuousLinearMap.hasFDerivAt.comp u hpi
  convert hout using 1
  · exact (funext fun v => e.symm_apply_apply (reducedVF hm σ k S T v)).symm
  · ext1 v
    apply e.injective
    funext i
    change LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (reducedJacobian hm σ k xStar)) v i =
      reducedRow hm σ k xStar i v
    rw [toEuclideanLin_apply_coordinate]
    conv_rhs => rw [← sum_smul_euclideanSingle v]
    simp only [map_sum, map_smul, smul_eq_mul, reducedRow_single]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end
end Conjectures.EnzymeCRNT.CycleNetwork
