module

public import FormalChemResearch.Morse8GlobalMin.Full.Deletion

@[expose] public section


/-! Relabelling of arbitrary retained subclusters, attainment, and the
initial star and deletion filters for the three smaller instances. -/

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition
set_option maxHeartbeats 1000000

def GlobalFloor (n : ℕ) (b : ℚ) : Prop := ∀ X : Config 3 n, (b:ℝ) ≤ morseEnergy 3 3 n X

theorem GlobalFloor.restrict {n m : ℕ} {b : ℚ} (prior : GlobalFloor m b)
    (X : Config 3 n) (S : Finset (Fin n)) (h : n-S.card = m) :
    (b:ℝ) ≤ retainedEnergy (morsePair 3) X S := by
  have hc : Sᶜ.card = m := by simpa [Finset.card_compl] using h
  let f := Sᶜ.orderEmbOfFin hc
  let Y : Config 3 m := fun i a => X (f i) a
  have hr (j : Fin n) (hj : j ∉ S) : ∃ i, f i = j := by
    change j ∈ Set.range (Sᶜ.orderEmbOfFin hc)
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_compl.mpr hj
  refine (prior Y).trans_eq ?_
  unfold morseEnergy energy retainedEnergy
  refine Finset.sum_bij (fun p _ => (f p.1, f p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      f.strictMono (Finset.mem_filter.mp hp).2⟩,?_,?_⟩
    · exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem _ _ _)
    · exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem _ _ _)
  · intro p _ q _ he
    exact Prod.ext (f.injective (congrArg Prod.fst he)) (f.injective (congrArg Prod.snd he))
  · rintro ⟨i,j⟩ hp
    obtain ⟨ho,hi,hj⟩ := Finset.mem_filter.mp hp
    obtain ⟨a,ha⟩ := hr i hi
    obtain ⟨c,hc⟩ := hr j hj
    refine ⟨(a,c),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,Prod.ext ha hc⟩
    change a < c
    rw [← f.lt_iff_lt,ha,hc]
    exact (Finset.mem_filter.mp ho).2

theorem smaller_of_floors (m5 : GlobalFloor 5 (retainedFloor 3))
    (m6 : GlobalFloor 6 (retainedFloor 2)) (m7 : GlobalFloor 7 (retainedFloor 1)) :
    SmallerClusters := by
  intro X S _ hl hu
  interval_cases h : S.card
  · exact m7.restrict X S (by omega)
  · exact m6.restrict X S (by omega)
  · exact m5.restrict X S (by omega)

theorem floor_four : GlobalFloor 4 (-6) := by
  intro X
  simpa using (morse4_global_min_and_unique (by norm_num : (0:ℝ) < 3) X).1

noncomputable def StarCheck (n : ℕ) (a b r : ℚ) := decide (0 < r ∧ r ≤ 1 ∧ |3*(1-r)| ≤ 8 ∧
    (n:ℚ)-1+b-a-1 < (pairRange 10 r r).1)

theorem cluster_star {n m : ℕ} {a b r : ℚ} (prior : GlobalFloor m a)
    (hm : n-1 = m) (hc : StarCheck n a b r = true) (X : Config 3 n)
    (hu : morseEnergy 3 3 n X ≤ b) (i j : Fin n) (hij : i ≠ j) :
    (r:ℝ) < morseDistance X i j := by
  have h := morse_sublevel_star_budget_rmin 3 X (b:ℝ) (a:ℝ) hu i j hij
    (prior.restrict X {i} (by simpa))
  obtain ⟨hr,hr',he,hh⟩ := of_decide_eq_true hc
  have hv := ((Rat.cast_lt (K := ℝ)).mpr hh).trans_le
    (pairRange_sound 10 r r he he _ ⟨le_rfl,le_rfl⟩).1
  push_cast at hv
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  have hp' : (r:ℝ) ≤ 1 := by exact_mod_cast hr'
  by_contra! hn
  have hl : 1 ≤ morseU 3 r := Real.one_le_exp_iff.mpr (by linarith)
  have ht : morseU 3 r ≤ morseU 3 (morseDistance X i j) :=
    Real.exp_le_exp.mpr (by linarith)
  have hcmp : morsePair 3 r ≤ morsePair 3 (morseDistance X i j) :=
    sub_le_sub (pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_sub ht le_rfl) 2) le_rfl
  exact (not_lt_of_ge (hcmp.trans h)) hv

def StationaryCase (n : ℕ) (b r : ℚ) (P : Config 3 n → Prop) :=
  ∀ X, CollisionFree X → Stationary (morseEnergy 3 3 n) X →
    morseEnergy 3 3 n X ≤ b → (∀ i j, i ≠ j → (r:ℝ) < morseDistance X i j) →
    P X → (b:ℝ) ≤ morseEnergy 3 3 n X

private theorem reduce_case {n m : ℕ} {a b r : ℚ} {P : Config 3 n → Prop}
    (prior : GlobalFloor m a) (hm : n-1 = m) (hc : StarCheck n a b r = true)
    (eligible : ∀ X, CollisionFree X → morseEnergy 3 3 n X ≤ b → P X)
    (core : StationaryCase n b r P) : GlobalFloor n b := by
  obtain ⟨X,hmin⟩ := cluster_minimum n
  intro Y
  apply le_trans _ (hmin Y)
  rcases le_total (b:ℝ) (morseEnergy 3 3 n X) with h|h
  · exact h
  have hs := cluster_star prior hm hc X h
  have hf : CollisionFree X := by
    intro i j hn
    exact Real.sqrt_pos.mp (lt_trans (by exact_mod_cast (of_decide_eq_true hc).1) (hs i j hn))
  exact core X hf (global_minimizer_stationary ⟨hf,fun Z _ => hmin Z⟩
    (cluster_differentiable X hf)) h hs (eligible X hf h)

def NoWeak {n : ℕ} (X : Config 3 n) := ∀ i j, i ≠ j →
    morsePair 3 (morseDistance X i j) < -(1/5)

private theorem no_weak {n m : ℕ} {a b : ℚ} (prior : GlobalFloor m a) (hm : n-1 = m)
    (ht : (n:ℚ)-1+b-a-1 < -(1/5)) (X : Config 3 n) (hu : morseEnergy 3 3 n X ≤ b) :
    NoWeak X := by
  intro i j hn
  have h := morse_sublevel_star_budget_rmin 3 X (b:ℝ) (a:ℝ) hu i j hn
    (prior.restrict X {i} (by simpa))
  have hh := (Rat.cast_lt (K := ℝ)).mpr ht
  push_cast at hh
  exact h.trans_lt hh

theorem five_of_candidate (core : StationaryCase 5 (retainedFloor 3) (1993/2500) NoWeak) :
    GlobalFloor 5 (retainedFloor 3) :=
  reduce_case floor_four rfl (by decide +kernel)
    (fun X _ => no_weak floor_four rfl (by decide +kernel) X) core

theorem six_of_candidate (m5 : GlobalFloor 5 (retainedFloor 3))
    (core : StationaryCase 6 (retainedFloor 2) (1583/2000) NoWeak) :
    GlobalFloor 6 (retainedFloor 2) :=
  reduce_case m5 rfl (by decide +kernel)
    (fun X _ => no_weak m5 rfl (by decide +kernel) X) core

def SevenSurvivor (X : Config 3 7) :=
  (weakPairs (morsePair 3) X (2/5)).card ≤ 5 ∧
  (∀ S : Finset (Fin 7), S.card = 1 → (weakIncidentPairs (morsePair 3) X S (2/5)).card ≤ 3) ∧
  (∀ S : Finset (Fin 7), S.card = 2 → (weakIncidentPairs (morsePair 3) X S (2/5)).card ≤ 4)

theorem seven_deletions (m5 : GlobalFloor 5 (retainedFloor 3))
    (m6 : GlobalFloor 6 (retainedFloor 2)) (X : Config 3 7)
    (hf : CollisionFree X) (hu : morseEnergy 3 3 7 X ≤ (retainedFloor 1:ℝ)) :
    SevenSurvivor X := by
  refine ⟨?_,?_,?_⟩
  · by_contra! hn
    have h := weak_edge_count_le (morsePair 3) X (2/5) (retainedFloor 1)
      (fun r _ => morsePair_ge_neg_one _ r) hf (by norm_num) 6 hn hu
    norm_num [retainedFloor] at h
  · intro S hc
    by_contra! hn
    have h := vertex_deletion_energy_lower_bound _ X S (2/5) _ (fun r _ => morsePair_ge_neg_one 3 r)
      hf (by norm_num) (m6.restrict X S (by omega)) 4 hn
    rw [incident_pairs_card,hc] at h
    have H := h.trans hu
    norm_num [retainedFloor,Nat.choose] at H
  · intro S hc
    by_contra! hn
    have h := vertex_deletion_energy_lower_bound _ X S (2/5) _ (fun r _ => morsePair_ge_neg_one 3 r)
      hf (by norm_num) (m5.restrict X S (by omega)) 5 hn
    rw [incident_pairs_card,hc] at h
    have H := h.trans hu
    norm_num [retainedFloor,Nat.choose] at H

theorem seven_of_survivors (m5 : GlobalFloor 5 (retainedFloor 3))
    (m6 : GlobalFloor 6 (retainedFloor 2))
    (core : StationaryCase 7 (retainedFloor 1) (3533/5000) SevenSurvivor) :
    GlobalFloor 7 (retainedFloor 1) :=
  reduce_case m6 rfl (by decide +kernel) (seven_deletions m5 m6) core

theorem smaller_of_stationary
    (h5 : StationaryCase 5 (retainedFloor 3) (1993/2500) NoWeak)
    (h6 : StationaryCase 6 (retainedFloor 2) (1583/2000) NoWeak)
    (h7 : StationaryCase 7 (retainedFloor 1) (3533/5000) SevenSurvivor) :
    SmallerClusters := by
  have m5 := five_of_candidate h5
  have m6 := six_of_candidate m5 h6
  exact smaller_of_floors m5 m6 (seven_of_survivors m5 m6 h7)

end Morse8
