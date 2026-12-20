import Phase4AFormalSource
import Phase4APresentation
namespace RefinedBMV.AllNCubic.Interior.Phase4AKronecker
open Phase4ASource
noncomputable section

def treeOK (cap : Limit) (g : Nat × Nat × Phase4AHorner) : Bool :=
  decide (g.1 ≤ cap.m ∧ g.2.1 ≤ cap.r ∧ ∀ i, g.2.2.extent i ≤ cap.deg i)

private theorem cost_trees (xs : TreeGroups) :
    groupCost (treeGroups xs) ≤ ((xs.map (fun g => g.2.2.weight)).sum : Nat) := by
  induction xs with
  | nil => simp [treeGroups,groupCost]
  | cons g xs ih =>
    change mass g.2.2.poly + groupCost (treeGroups xs) ≤ _
    simpa only [List.map_cons,List.sum_cons,Nat.cast_add] using add_le_add g.2.2.mass_poly ih

def presentTrees (xs : TreeGroups) (cap : Limit) (hw : (xs.map (fun g => g.2.2.weight)).sum ≤ cap.cost)
    (hf : xs.all (treeOK cap) = true) : Presentation (sourceOuter xs) cap where
  rows := treeGroups xs
  poly := rfl
  cost := (cost_trees xs).trans (by exact_mod_cast hw)
  bounds g hg := by
    obtain ⟨⟨m,r,t⟩,ht,rfl⟩ := List.mem_map.mp hg
    obtain ⟨hm,hr,hd⟩ := of_decide_eq_true (List.all_eq_true.mp hf _ ht)
    exact ⟨hm,hr,fun i => (t.degree_poly i).trans (hd i)⟩

def limitA : Limit := ⟨3,3,![2,2,2,1,2],36⟩
def limitB : Limit := ⟨3,0,![2,0,2,0,1],14⟩
def limitZ : Limit := ⟨3,3,![2,4,5,4,5],4560⟩
def limitP : Limit := ⟨9,3,![7,3,9,2,7],1215216⟩
def presentA := presentTrees treeA limitA (by decide +kernel) (by decide +kernel)
def presentB := presentTrees treeB limitB (by decide +kernel) (by decide +kernel)
def presentZ := presentTrees treeZ limitZ (by decide +kernel) (by decide +kernel)
def presentP := presentTrees treeP limitP (by decide +kernel) (by decide +kernel)

end
end RefinedBMV.AllNCubic.Interior.Phase4AKronecker
