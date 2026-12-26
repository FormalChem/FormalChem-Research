module

public import FormalChemResearch.EnzymeCRNT.Networks

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Chemlib.Kinetics Chemlib.Dynamics
open FormalChem.Dynamics.GlobalAttractor.Persistence

variable {m r : ℕ} [NeZero m] {σ : Assignment m r}

omit [NeZero m] in
theorem not_shared_iff :
    ¬ Shared σ ↔
      (∀ a i j, σ i = some a → σ j = some a → i = j) ∨ ∃ a, ∀ i, σ i = some a := by
  constructor
  · intro h
    by_cases hn : ∀ a i j, σ i = some a → σ j = some a → i = j
    · exact Or.inl hn
    push Not at hn
    obtain ⟨a, i, j, hi, hj, hij⟩ := hn
    right
    refine ⟨a, fun l => ?_⟩
    by_contra hl
    apply h
    let s := Finset.univ.filter fun i => σ i = some a
    have hsub : {i,j} ⊆ s := by simp [Finset.subset_iff, s, hi, hj]
    have hlt : s ⊂ Finset.univ :=
      ⟨Finset.subset_univ _, fun e => hl (Finset.mem_filter.mp (e (Finset.mem_univ l))).2⟩
    exact ⟨a, by simpa [hij] using Finset.card_le_card hsub,
      by simpa using Finset.card_lt_card hlt⟩
  · rintro (h | ⟨b,h⟩) ⟨a,ha,hb⟩
    · have he : (Finset.univ.filter fun i => σ i = some a).card ≤ 1 := Finset.card_le_one.mpr
        (fun i hi j hj => h a i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
      omega
    · by_cases e : b = a
      · simp [h,e] at hb
      · simp [h,e] at ha

variable {k : Rates (Fin (m * 3))} {b x : Species m r → ℝ}

theorem cycle_positive_class (hk : PosRates k) (hx : (cycleNetwork σ).PosCompatClass b x)
    {u : ℝ → Species m r → ℝ} (hu : IsGlobalForwardSolution
      (ReactionNetworkSystem.netFlux (ratedCycle σ k hk)) x u) (t : ℝ) (ht : 0 ≤ t) :
    (cycleNetwork σ).PosCompatClass b (u t) := by
  have hs := (ReactionNetworkSystem.solution_iff (ratedCycle σ k hk) x u).mp hu
  refine ⟨massAction_pos hk hx.1 hs t ht, ?_⟩
  rw [← sub_add_sub_cancel (u t) x b]
  exact Submodule.add_mem _ (trajectory_mem_stoich hs t ht) hx.2

theorem cycle_stationary (hk : PosRates k) (hd : (cycleNetwork σ).deficiency = 0)
    (hb : (cycleNetwork σ).IsPosEquilibrium k b) {V : ℝ} (hv : 0 < V)
    (n : Species m r → ℕ) :
    (cycleNetwork σ).master k V (ReactionNetwork.poissonWeight V b) n = 0 ∧
    ((cycleNetwork σ).PosCompatClass b x → (cycleNetwork σ).massActionVF k x = 0 → x = b) := by
  have h := (cycleNetwork σ).deficiency_zero_with_witness hk hd hb
  exact ⟨(cycleNetwork σ).poisson_stationary hv h.2.1 n,
    ReactionNetworkSystem.unique_steady (ratedCycle σ k hk) hd hb.1 hb.2⟩
