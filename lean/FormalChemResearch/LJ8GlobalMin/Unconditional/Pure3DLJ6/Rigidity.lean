module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ6.Energy

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters Finset
namespace Pure3DLJ6
noncomputable section

theorem classify_sublevel {X : Config 6} (hx : CollisionFree X)
    (he : ljEnergy X ≤ -3267/257) : ∃ σ : Equiv.Perm (Fin 6), Shape (X ∘ σ) := by
  obtain ⟨σ,ho⟩ := order_axes X
  have hu : ljEnergy (X ∘ σ) ≤ -3267/257 := (energy_perm X σ).le.trans he
  have hl : Low (X ∘ σ) := by
    refine ⟨fun _ _ hn => hx _ _ (σ.injective.ne hn),?_⟩
    rw [total_loss]
    linarith
  exact ⟨σ,shape_of_low (region_of_low hl ho) hu⟩

/-- Sharp, untruncated six-particle lower bound in three dimensions. -/
theorem lj3d_n6_energy_lower_bound (X : Config 6) (hx : CollisionFree X) :
    -3267/257 ≤ ljEnergy X := by
  rcases le_total (-3267/257) (ljEnergy X) with h|h
  · exact h
  obtain ⟨σ,hs⟩ := classify_sublevel hx h
  exact (shape_energy hs).symm.le.trans (energy_perm X σ).le

theorem octahedron_minimizer : Minimizer octahedron :=
  ⟨lj3d_n6_witness.1,fun Y hy => lj3d_n6_witness.2.le.trans (lj3d_n6_energy_lower_bound Y hy)⟩

/-- All twelve edges have length (257/264)^(1/6) and the three remaining
distances are sqrt(2) times that length. -/
theorem lj3d_n6_global_minimizer_exists :
    ∃ X : Config 6, Minimizer X ∧ Shape X ∧ ljEnergy X = -3267/257 :=
  ⟨octahedron,octahedron_minimizer,octahedron_shape,lj3d_n6_witness.2⟩

theorem lj3d_n6_minimizer_iff (X : Config 6) :
    Minimizer X ↔ ∃ σ : Equiv.Perm (Fin 6), Shape (X ∘ σ) := by
  constructor
  · intro hx
    exact classify_sublevel hx.1 ((hx.2 _ lj3d_n6_witness.1).trans lj3d_n6_witness.2.le)
  · rintro ⟨σ,hs⟩
    refine ⟨?_,fun Y hy => ?_⟩
    · intro i j hn
      have hh := shape_free hs _ _ (σ.symm.injective.ne hn)
      simpa [sqDist] using hh
    · rw [← energy_perm X σ,shape_energy hs]
      exact lj3d_n6_energy_lower_bound Y hy

theorem shape_isometry {X Y : Config 6} (hx : Shape X) (hy : Shape Y) :
    ∃ f : Space ≃ᵃⁱ[ℝ] Space, ∀ i, f (point X i) = point Y i := by
  have hd (i j : Fin 6) (h : i < j) : sqDist X i j = sqDist Y i j := by
    change q X (i,j) = q Y (i,j)
    by_cases ha : (i,j) ∈ axes
    · rw [hx.long _ ha,hy.long _ ha]
    have hp : (i,j) ∈ sides := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,ha⟩
    rw [hx.short _ hp,hy.short _ hp]
  apply rigid_of_congruent
  apply Congruent.of_dist_eq
  intro i j
  have hs : sqDist X i j = sqDist Y i j := by
    rcases lt_trichotomy i j with h|rfl|h
    · exact hd i j h
    · simp [sqDist]
    · rw [sq_symm X,sq_symm Y,hd j i h]
  simp only [point,EuclideanSpace.dist_eq,Real.dist_eq,sq_abs]
  exact congrArg Real.sqrt hs

theorem lj3d_n6_global_minimizer_unique {X Y : Config 6} (hx : Minimizer X) (hy : Minimizer Y) :
    ∃ (σ : Equiv.Perm (Fin 6)) (f : Space ≃ᵃⁱ[ℝ] Space),
      ∀ i, f (point X i) = point Y (σ i) := by
  obtain ⟨σ,hσ⟩ := (lj3d_n6_minimizer_iff _).mp hx
  obtain ⟨τ,hτ⟩ := (lj3d_n6_minimizer_iff _).mp hy
  obtain ⟨f,hf⟩ := shape_isometry hσ hτ
  exact ⟨σ.symm.trans τ,f,fun i => by simpa [point] using hf (σ.symm i)⟩

end
end Pure3DLJ6
