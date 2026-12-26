module

public import FormalChemResearch.RefinedBMV.Words

public section
namespace FormalChemResearch.RefinedBMV
open Finset
noncomputable section
variable {d : ℕ} (A B : Mat d)

private def positions (k m : ℕ) :=
  ∑ S ∈ (univ : Finset (Fin k)).powersetCard m,
    (List.ofFn fun i : Fin k => if i ∈ S then B else A).prod

private theorem positions_succ (k m : ℕ) :
    positions A B (k+1) (m+1) = A * positions A B k (m+1) + B * positions A B k m := by
  let t := univ.map (Fin.succEmb k)
  have h0 (S : Finset (Fin k)) : 0 ∉ S.map (Fin.succEmb k) := by simp
  have he : (univ : Finset (Fin (k+1))) = insert 0 t := by
    ext i
    cases i using Fin.cases <;> simp [t]
  have fresh {n : ℕ} {S : Finset (Fin (k+1))} (h : S ∈ t.powersetCard n) : 0 ∉ S :=
    fun hz => h0 univ ((mem_powersetCard.mp h).1 hz)
  have dis : Disjoint (t.powersetCard (m+1)) ((t.powersetCard m).image (insert 0)) := by
    refine disjoint_left.mpr fun S hs ht => fresh hs ?_
    obtain ⟨T,_,rfl⟩ := mem_image.mp ht
    exact mem_insert_self ..
  have inj : Set.InjOn (fun S : Finset (Fin (k+1)) => insert 0 S) (↑(t.powersetCard m) : Set _) := by
    intro S hs T ht e
    simpa only [erase_insert (fresh hs),erase_insert (fresh ht)] using
      congrArg (fun u : Finset (Fin (k+1)) => u.erase 0) e
  unfold positions
  rw [he,powersetCard_succ_insert (h0 univ),sum_union dis,sum_image inj]
  unfold t
  rw [powersetCard_map,powersetCard_map,sum_map,sum_map,Finset.mul_sum,Finset.mul_sum]
  congr 1 <;> refine sum_congr rfl fun S _ => ?_ <;>
    simp [List.ofFn_succ,Finset.mem_map]

/-- Select the positions of B, retaining the original order of the noncommuting factors. -/
theorem wordSum_eq_powersetCard_sum (n m : ℕ) :
    wordSum A B n m = ∑ S ∈ (univ : Finset (Fin (n+m))).powersetCard m,
      (List.ofFn fun i : Fin (n+m) => if i ∈ S then B else A).prod := by
  change wordSum A B n m = positions A B (n+m) m
  induction n generalizing m with
  | zero =>
    rw [wordSum,Nat.zero_add,positions]
    have h := powersetCard_self (univ : Finset (Fin m))
    rw [card_univ,Fintype.card_fin] at h
    simp [h,List.ofFn_const]
  | succ n ih =>
    induction m with
    | zero => simp [wordSum,positions,List.ofFn_const,pow_succ']
    | succ m jh =>
      rw [wordSum,ih,jh,Nat.add_succ (n+1),positions_succ,Nat.succ_add n m,Nat.add_succ]

end
end FormalChemResearch.RefinedBMV
