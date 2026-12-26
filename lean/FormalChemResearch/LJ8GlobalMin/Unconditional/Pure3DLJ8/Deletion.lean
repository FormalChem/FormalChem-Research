module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.StationarySeparation
public import FormalChemResearch.LJ8GlobalMin.Unconditional.LJ8RigidityUniqueness

@[expose] public section
set_option warningAsError false

/-! Vertex-deletion inequalities used by the eight-particle graph census. -/

open LJ8SoundnessKernel LJ8RigidityUniqueness Finset
namespace Pure3DLJ8
noncomputable section

theorem retained (X : Config 8) (hf : CollisionFree X) (S : Finset (Fin 8))
    {n : ℕ} (hn : S.card = n) {L : ℝ}
    (floor : ∀ Y : Config n, CollisionFree Y → L ≤ ljEnergy Y) :
    L ≤ inducedEnergy X S ∧ (inducedPairs S).card = (unorderedPairs n).card := by
  let f := S.orderEmbOfFin hn
  let e : (Fin n × Fin n) ↪ (Fin 8 × Fin 8) :=
    ⟨fun p => (f p.1, f p.2), fun _ _ h => Prod.ext
      (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))⟩
  have image : inducedPairs S = (unorderedPairs n).map e := by
    ext p
    constructor
    · intro h
      obtain ⟨hp,ha,hb⟩ := mem_filter.mp h
      have rng : Set.range f = (S : Set (Fin 8)) := range_orderEmbOfFin S hn
      obtain ⟨a,ea⟩ : ∃ a, f a = p.1 := by rw [← Set.mem_range, rng]; exact ha
      obtain ⟨b,eb⟩ : ∃ b, f b = p.2 := by rw [← Set.mem_range, rng]; exact hb
      have hab : f a < f b := by rw [ea,eb]; exact (mem_filter.mp hp).2
      exact mem_map.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,f.lt_iff_lt.mp hab⟩,Prod.ext ea eb⟩
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,f.strictMono (mem_filter.mp hp).2⟩,
        S.orderEmbOfFin_mem hn p.1,S.orderEmbOfFin_mem hn p.2⟩
  rw [inducedEnergy,image,card_map,sum_map]
  exact ⟨floor (X ∘ f) (fun _ _ ne => hf _ _ (f.injective.ne ne)),rfl⟩

theorem deletion (X : Config 8) (hf : CollisionFree X) (he : ljEnergy X ≤ U8)
    (S : Finset (Fin 8)) {n : ℕ} (hn : Sᶜ.card = n) {L : ℝ}
    (floor : ∀ Y : Config n, CollisionFree Y → L ≤ ljEnergy Y) :
    L - (28 - ((unorderedPairs n).card : ℝ)) + 3/4 *
      (((weakEdges X).filter fun p => p.1 ∈ S ∨ p.2 ∈ S).card : ℝ) ≤ U8 := by
  classical
  obtain ⟨hl,hc⟩ := retained X hf _ hn floor
  have e := (vertex_deletion_lower_bound X Sᶜ (weakEdges X) L hl
    (fun _ _ hw => (mem_filter.mp hw).2)).trans he
  have a : (inducedPairs Sᶜ).card + (incidentPairs Sᶜ).card = 28 := by
    rw [inducedPairs,incidentPairs,card_filter_add_card_filter_not]
    decide
  have b := card_filter_add_card_filter_not (s := incidentPairs Sᶜ) (fun p => p ∈ weakEdges X)
  have eq : ((weakEdges X).filter fun p => p.1 ∈ S ∨ p.2 ∈ S) =
      (incidentPairs Sᶜ).filter fun p => p ∈ weakEdges X := by
    ext p
    simp only [weakEdges,incidentPairs,mem_filter,mem_compl]
    tauto
  rw [eq,← hc]
  have a' : ((inducedPairs Sᶜ).card:ℝ) + (incidentPairs Sᶜ).card = 28 := by exact_mod_cast a
  have b' := congrArg (Nat.cast : ℕ → ℝ) b
  push_cast at b'
  linarith only [a',b',e]

theorem lj8_sublevel_incident_filters (X : Config 8) (hf : CollisionFree X)
    (he : ljEnergy X ≤ U8) : passesIncidentFilters X := by
  intro S
  let n := ((weakEdges X).filter fun p => p.1 ∈ S ∨ p.2 ∈ S).card
  change (S.card = 1 → n ≤ 4) ∧ (S.card = 2 → n ≤ 7) ∧ (S.card = 3 → n ≤ 9)
  refine ⟨?_,?_,?_⟩
  · intro hs
    have h := deletion X hf he S (by simp [card_compl,hs])
      UnconditionalSubclusters.lj3d_n7_energy_lower_bound
    rw [show (unorderedPairs 7).card = 21 by decide] at h
    have hn : (n:ℝ) < 5 := by unfold n; unfold U8 at h; linarith
    have : n < 5 := by exact_mod_cast hn
    omega
  · intro hs
    have h := deletion X hf he S (by simp [card_compl,hs])
      UnconditionalSubclusters.lj3d_n6_energy_lower_bound
    rw [show (unorderedPairs 6).card = 15 by decide] at h
    have hn : (n:ℝ) < 8 := by unfold n; unfold U8 at h; linarith
    have : n < 8 := by exact_mod_cast hn
    omega
  · intro hs
    have h := deletion X hf he S (by simp [card_compl,hs])
      UnconditionalSubclusters.lj3d_n5_energy_lower_bound
    rw [show (unorderedPairs 5).card = 10 by decide] at h
    have hn : (n:ℝ) < 10 := by unfold n; unfold U8 at h; linarith
    have : n < 10 := by exact_mod_cast hn
    omega

theorem lj8_minimizer_filters (X : Config 8) (hm : globalMinimizer X) :
    separated X ∧ (weakEdges X).card ≤ 10 ∧ passesIncidentFilters X := by
  have he : ljEnergy X ≤ U8 :=
    (hm.2 LJ8UpperAndSeparation.csConfig LJ8UpperAndSeparation.lj8_Cs_witness_upper_bound.1).trans
      LJ8UpperAndSeparation.lj8_Cs_witness_upper_bound.2.le
  exact ⟨lj8_minimizer_rmin_9013 hm, lj8_at_most_ten_weak_edges X he,
    lj8_sublevel_incident_filters X hm.1 he⟩

end
end Pure3DLJ8
