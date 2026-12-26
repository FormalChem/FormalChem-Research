module

public import FormalChemResearch.PerdewSunFx.Profiles128

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Partition
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

@[expose] def pushPath (axis high : Bool) (p : ℕ) :=
  4*p + (if axis then 2 else 0) + (if high then 1 else 0)

@[expose] def paths : Tree → List ℕ
  | .terminal k => if k = 3 then [1] else []
  | .split axis l r => (paths l).map (pushPath axis false) ++ (paths r).map (pushPath axis true)

theorem path_member (t : Tree) {p : ℕ} (h : profilePath t p = true) : p ∈ paths t := by
  induction t generalizing p with
  | terminal k => simp [profilePath] at h; simp [paths,h]
  | split axis l r il ir =>
    simp only [profilePath,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨⟨hp,rfl⟩,h⟩ := h
    rw [paths,List.mem_append]
    split at h
    · exact .inr (List.mem_map.mpr ⟨_,ir h,by simp [pushPath]; split <;> omega⟩)
    · exact .inl (List.mem_map.mpr ⟨_,il h,by simp [pushPath]; split <;> omega⟩)

@[expose] def treeAt (i : ℕ) := parse ((forest[i/50%24]?.getD [])[i%50]?.getD 0)

@[expose] def markers : List ℕ :=
  (List.range 1200).flatMap fun i =>
    match treeAt i with
    | some t => (paths t).map fun p => 1200*p+i
    | none => []

private theorem index_subset : addresses.map address ⊆ markers := by
  intro n hn
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hn
  have h := (address_valid ha).2.2
  have h₁ : treeAt (address a % 1200) = treeAt (address a) := by
    unfold treeAt
    rw [show address a % 1200 / 50 % 24 = address a / 50 % 24 by omega,
      show address a % 1200 % 50 = address a % 50 by omega]
  refine List.mem_flatMap.mpr ⟨address a%1200,List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  rw [h₁]
  simp only [located] at h
  split at h
  · contradiction
  · rename_i t ht
    rw [show treeAt (address a) = some t from ht]
    exact List.mem_map.mpr ⟨_,path_member t h,by omega⟩

private theorem distinct_codes (xs : List ℕ) (n : ℕ) (h : ordered n xs = true) :
    (xs.map address).Nodup ∧ ∀ i ∈ xs.map address, n < i := by
  induction xs generalizing n with
  | nil => simp
  | cons a as ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    have hp := h.1.1.1.1
    obtain ⟨hd,hl⟩ := ih _ h.2
    rw [List.map_cons,List.nodup_cons]
    refine ⟨⟨fun h => (lt_irrefl _) (hl _ h),hd⟩,?_⟩
    intro i hi
    exact (List.mem_cons.mp hi).elim (fun e => e.symm ▸ hp) (fun h => hp.trans (hl _ h))

theorem marker_count : markers.length = 3322 := by decide +kernel

theorem address_complete {n : ℕ} (hn : n ∈ markers) : ∃ a ∈ addresses, address a = n := by
  apply List.mem_map.mp
  by_contra he
  have h₀ := (distinct_codes addresses 0 addresses_checked.2).1
  have hd : (n :: addresses.map address).Nodup := List.nodup_cons.mpr ⟨he,h₀⟩
  have h : n :: addresses.map address ⊆ markers := by
    intro i hi
    exact (List.mem_cons.mp hi).elim (fun e => e.symm ▸ hn) (fun h => index_subset h)
  have bad := hd.length_le_of_subset h
  rw [marker_count,List.length_cons,List.length_map,addresses_checked.1] at bad
  omega

end FormalChemResearch.PerdewSunFx.D128
