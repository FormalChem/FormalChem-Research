module

public import FormalChemResearch.FancherHorowitz.Hierarchy

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Chemlib.Foundations.MatrixTree Relation
open scoped Classical

variable {V E : Type} (G : Graph V E) [Fintype E]

def Arc (i j : V) : Prop := ∃ e, G.tail e = i ∧ G.head e = j

theorem strong_iff_reachable :
    Strong G ↔ ∀ i j, ReflTransGen (Arc G) i j := by
  constructor
  · intro hs i j
    by_contra h
    let C := {a | ReflTransGen (Arc G) i a}
    obtain ⟨e, _, he, hn⟩ := drains_univ G hs j C ⟨i, ReflTransGen.refl⟩ h
    exact hn (ReflTransGen.tail he ⟨e, rfl, rfl⟩)
  intro h i j
  induction h i j with
  | refl => exact ⟨0, fun _ => le_rfl, fun _ => by simp⟩
  | tail _ he ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨e, rfl, rfl⟩ := he
    exact ⟨_, route_comp G hq (edge_route G e)⟩

variable [Fintype V]

def multiplicity (F : V → Finset E) (e : E) := (univ.filter fun r => e ∈ F r).card

theorem aggregate (F : V → Finset E) (w : E → ℝ) :
    ∑ r, cost w (F r) = ∑ e, (multiplicity F e : ℝ) * w e := by
  have h (r : V) : cost w (F r) = ∑ e, if e ∈ F r then w e else 0 := by
    simp [cost]
  simp_rw [h]
  rw [sum_comm]
  simp [multiplicity, ← sum_filter]

theorem unique_iff_counts (F : V → Finset E) :
    UniqueFamily G F ↔ (∀ r, Tree G r (F r)) ∧
      ∀ H, (∀ r, Tree G r (H r)) → multiplicity H = multiplicity F → H = F := by
  constructor
  · rintro ⟨ht, hu⟩
    refine ⟨ht, fun H hh he => hu H hh fun w => ?_⟩
    rw [aggregate, aggregate, he]
  rintro ⟨ht, hu⟩
  refine ⟨ht, fun H hh he => hu H hh (funext fun e => ?_)⟩
  have h := he (fun i => if i = e then 1 else 0)
  simpa [aggregate, mul_ite] using h

end FormalChemResearch.FancherHorowitz
