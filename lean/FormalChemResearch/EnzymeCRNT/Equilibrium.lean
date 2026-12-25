module

public import FormalChemResearch.EnzymeCRNT.Trial

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Chemlib.Kinetics FormalChem.Dynamics.GlobalAttractor.Persistence

variable {m r : ℕ} [NeZero m] {σ : Assignment m r} {k : Rates (Fin (m*3))}
  {x : Species m r → ℝ} {t : ℝ}

theorem trial_exact (hk : PosRates k) (hx : IsPos x) (ht : 0 < t)
    (he : total (trial σ k x t) = total x) (i : Fin m) :
    divisor σ k x t i = available σ k x t i := by
  unfold divisor
  apply max_eq_left
  by_contra! h
  have hd : divisor σ k x t i = demand k t i / (total x + 1) := max_eq_right h.le
  have hcap : trial σ k x t (.inl i) = total x + 1 := by
    change demand k t i / divisor σ k x t i = _
    rw [hd]
    have hp := demand_pos hk ht i
    have hs := total_positive hx
    field_simp
  have le : trial σ k x t (.inl i) + trial σ k x t (.inr (.inl i)) ≤
      total (trial σ k x t) :=
    Finset.single_le_sum (fun j _ => add_nonneg (trial_nonneg σ hk hx ht.le j).1
      (trial_nonneg σ hk hx ht.le j).2) (Finset.mem_univ i)
  linarith [(trial_nonneg σ hk hx ht.le i).2]

theorem trial_positive (hk : PosRates k) (hx : IsPos x) (ht : 0 < t)
    (he : total (trial σ k x t) = total x) : IsPos (trial σ k x t) := by
  rintro (i | i | a)
  · exact div_pos (demand_pos hk ht i) (divisor_pos σ hk hx ht.le i)
  · exact div_pos ht (hk _)
  · change 0 < freeAt σ k x t a
    by_cases ha : ∃ i, σ i = some a
    · obtain ⟨i,hi⟩ := ha
      have hp := divisor_pos σ hk hx ht.le i
      rw [trial_exact hk hx ht he i] at hp
      simpa [available,hi] using hp
    · push Not at ha
      simpa [freeAt,ha] using inventory_positive σ hx a

theorem trial_class (hk : PosRates k) (hx : IsPos x) (ht : 0 < t)
    (he : total (trial σ k x t) = total x) : (cycleNetwork σ).PosCompatClass x (trial σ k x t) := by
  refine ⟨trial_positive hk hx ht he,stoich_of_totals he ?_⟩
  funext a
  simp [inventory,trial,enzymeLoad,freeAt]

theorem steady_of_common_throughput (hk : PosRates k)
    (h : ∀ i, binding σ k x i = t ∧ catalytic k x i = t) :
    (cycleNetwork σ).massActionVF k x = 0 := by
  let v := (cycleNetwork σ).massActionVF k x
  have hc (i) : v (.inr (.inl i)) = 0 := by
    unfold v
    rw [complex_velocity,(h i).1,(h i).2,sub_self]
  have hs (i) : v (.inl i) = 0 := by
    have eq := substrate_velocity σ k x (i-1)
    rw [sub_add_cancel,(h _).1,(h _).2,sub_self] at eq
    exact eq
  have hv : v-0 ∈ (cycleNetwork σ).stoichSubspace := by
    rw [sub_zero]
    exact ReactionNetworkSystem.netFlux_mem (ratedCycle σ k hk) x
  change v = 0
  funext z
  rcases z with i | i | a
  · exact hs _
  · exact hc _
  · simpa [enzymeLoad,hc] using enzyme_total hv a

theorem trial_steady (hk : PosRates k) (hx : IsPos x) (ht : 0 < t)
    (he : total (trial σ k x t) = total x) : (cycleNetwork σ).IsPosEquilibrium k (trial σ k x t) := by
  refine ⟨trial_positive hk hx ht he, steady_of_common_throughput (t := t) hk ?_⟩
  intro i
  have hcat : k (channel i 2) * boundAt k t i = t := mul_div_cancel₀ _ (hk _).ne'
  refine ⟨?_,hcat⟩
  change k (channel i 0) * (demand k t i / divisor σ k x t i * available σ k x t i) -
    k (channel i 1) * boundAt k t i = t
  rw [← trial_exact hk hx ht he i,div_mul_cancel₀ _ (divisor_pos σ hk hx ht.le i).ne',
    demand,mul_div_cancel₀ _ (hk _).ne']
  linarith

theorem positive_equilibrium_exists_unique (σ : Assignment m r) (hk : PosRates k) (hx : IsPos x) :
    ∃! y, (cycleNetwork σ).PosCompatClass x y ∧ (cycleNetwork σ).IsPosEquilibrium k y := by
  obtain ⟨t,ht,he⟩ := exists_throughput σ hk hx
  have hc := trial_class hk hx ht he
  have hs := trial_steady hk hx ht he
  refine ⟨_,⟨hc,hs⟩,fun y hy => cycle_equilibrium_unique hk hy.2 hs ⟨hs.1,?_⟩⟩
  rw [← sub_sub_sub_cancel_right _ _ x]
  exact Submodule.sub_mem _ hc.2 hy.1.2
