module

public import FormalChemResearch.FancherHorowitz.Theta

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph
open Relation Finset
open scoped Classical
variable {n : ℕ}

def bidirCycle (n : ℕ) (x y : Fin n) :=
  x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
  (x.val + 1 = n ∧ y.val = 0) ∨ (y.val + 1 = n ∧ x.val = 0)

theorem cycle_blocks (n : ℕ) : BlockForest (bidirCycle n) := by
  apply BlockForest.block
  · unfold bidirCycle
    tauto
  intro x
  let a : Fin n := ⟨if x.val + 1 = n then 0 else x.val+1,by split <;> omega⟩
  let b : Fin n := ⟨if x.val = 0 then n-1 else x.val-1,by split <;> omega⟩
  refine le_trans (b := ({a,b} : Finset _).card) (card_le_card ?_) card_le_two
  intro y hy
  obtain ⟨_,z,hz,h⟩ := mem_exits.mp hy
  rw [mem_singleton.mp hz] at h
  simp only [mem_insert,mem_singleton,Fin.ext_iff,a,b]
  unfold bidirCycle at h
  split <;> split <;> omega

theorem bidirCycle_connected (n : ℕ) (hn : 3 ≤ n) :
    ∀ x y, ReflTransGen (bidirCycle n) x y := by
  apply connected_hub (⟨0,by omega⟩ : Fin n) (by unfold bidirCycle; tauto)
  rintro ⟨j,hj⟩
  induction j with
  | zero => exact .refl
  | succ i ih => exact (ih (by omega)).tail (.inl rfl)

theorem conjectures_bidirCycle (n : ℕ) (hn : 3 ≤ n) [DecidableRel (bidirCycle n)]
    (W : Fin n → Fin n → ℝ) (hw : ∀ i j, bidirCycle n i j → 0 < W i j) :
    AllHulls (bidirCycle n) W :=
  allHulls_minorFree (by unfold bidirCycle; intro x; omega) (bidirCycle_connected n hn)
    (cactus_minorFree (cycle_blocks n)) W hw

theorem conjectureADom_bidirCycle (n : ℕ) (hn : 3 ≤ n) [DecidableRel (bidirCycle n)]
    (W : Fin n → Fin n → ℝ) (hw : ∀ i j, bidirCycle n i j → 0 < W i j) :
    StrictHull (bidirCycle n) W := (conjectures_bidirCycle n hn W hw).1
end FormalChemResearch.FancherHorowitz.FiniteGraph
