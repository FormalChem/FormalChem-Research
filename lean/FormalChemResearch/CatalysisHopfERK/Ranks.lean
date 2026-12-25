module

public import FormalChemResearch.CatalysisHopfERK.Field4
public import FormalChemResearch.CatalysisHopfERK.Field5
public import FormalChemResearch.CatalysisHopfERK.FieldLV
public import FormalChemResearch.CatalysisHopfERK.Factors

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.FeliuKaihnsa
open Chemlib.Kinetics
set_option maxHeartbeats 4000000
open Matrix Polynomial

theorem net4_stoich (v : V) : v ∈ net4.stoichSubspace ↔ v 0 - v 1 - v 2 = 0 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      fin_cases i <;> norm_num [ReactionNetwork.rxnVec,net4,complex3]
    | zero => simp
    | add _ _ _ _ a b => simp only [Pi.add_apply]; linarith
    | smul r _ _ h => simp only [Pi.smul_apply,smul_eq_mul]; linear_combination r*h
  · intro h
    have a (i : Fin 4) : net4.rxnVec i ∈ net4.stoichSubspace := Submodule.subset_span ⟨i,rfl⟩
    have eq : v = v 0 • net4.rxnVec 0 + (-v 2) • net4.rxnVec 1 := by
      funext i
      fin_cases i <;> norm_num [net4,complex3,ReactionNetwork.rxnVec]; linarith
    rw [eq]
    exact net4.stoichSubspace.add_mem (net4.stoichSubspace.smul_mem _ (a _))
      (net4.stoichSubspace.smul_mem _ (a _))

theorem net4_rank : Module.finrank ℝ net4.stoichSubspace = 2 := by
  let f : net4.stoichSubspace →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i => x.val i.castSucc
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro x y e
      have ex := (net4_stoich _).mp x.property
      have ey := (net4_stoich _).mp y.property
      have h0 : x.val 0 = y.val 0 := congrFun e 0
      have h1 : x.val 1 = y.val 1 := congrFun e 1
      apply Subtype.ext
      funext i
      fin_cases i <;> norm_num <;> linarith
    · intro v
      exact ⟨⟨![v 0,v 1,v 0-v 1],(net4_stoich _).mpr (by simp)⟩,by
        funext i; fin_cases i <;> rfl⟩
  simpa using (LinearEquiv.ofBijective f hf).finrank_eq

theorem netLV_bimolecular (i : Fin 7) : ∑ j, netLV.complexVec i j ≤ 2 := by
  fin_cases i <;> decide

theorem net5_stoich : net5.stoichSubspace = ⊤ := by
  apply top_unique
  intro v _
  have a (i : Fin 5) : net5.rxnVec i ∈ net5.stoichSubspace := Submodule.subset_span ⟨i,rfl⟩
  have eq : v = (v 1+2*v 0) • net5.rxnVec 0 +
      v 0 • net5.rxnVec 1 + (-v 2) • net5.rxnVec 2 + v 2 • net5.rxnVec 0 := by
    funext i
    fin_cases i <;> norm_num [ReactionNetwork.rxnVec,net5,complex3]; ring
  rw [eq]
  repeat' first | apply Submodule.add_mem |
    exact Submodule.smul_mem _ _ (a _)

theorem netLV_stoich : netLV.stoichSubspace = ⊤ := by
  apply top_unique
  intro v _
  have a (i : Fin 5) : netLV.rxnVec i ∈ netLV.stoichSubspace := Submodule.subset_span ⟨i,rfl⟩
  have eq : v = (v 0+v 1) • netLV.rxnVec 0 +
      v 1 • netLV.rxnVec 1 + (-v 2) • netLV.rxnVec 2 := by
    funext i
    fin_cases i <;> norm_num [ReactionNetwork.rxnVec,netLV,complex3]
  rw [eq]
  repeat' first | apply Submodule.add_mem |
    exact Submodule.smul_mem _ _ (a _)

end CatalysisHopfERK.FeliuKaihnsa
