import Conjectures.FancherHorowitz.FixedWDAndSI1.K5Orbital.Coverage
import Conjectures.FancherHorowitz.FixedWDAndSI1.K5Orbital.Margins

/-! SI Theorem 1 for the complete directed graph on five vertices.

Normalize the tree at root zero, retain every family not ruled out by a
checked two-root exchange, and identify each survivor with a relabelled
representative. The normal for each representative is checked separately.
No count of unique families or assumption about orbit sizes is needed. -/

namespace FancherHorowitz.FixedWDAndSI1.K5Orbital

theorem relabel_comp (π ρ : Equiv.Perm V) (σ : TreeFamily G) :
    relabel π (relabel ρ σ) = relabel (ρ.trans π) σ := by
  funext r
  apply RootedTree.ext
  rfl

private theorem normalized_index (σ : TreeFamily G) :
    ∃ (π : Equiv.Perm V) (x : V → I), x 0 ∈ roots ∧ relabel π σ = family x := by
  obtain ⟨i, hi⟩ := tree_surjective 0 (σ 0)
  let π := normalize i
  obtain ⟨hm, hz, hp⟩ := reduction i
  have he : relabel π σ 0 = tree 0 (first i) := by
    apply RootedTree.ext
    funext v
    change π ((σ (π.symm 0)).parent (π.symm v)) = parent 0 (first i) v
    rw [show π.symm 0 = 0 from hz, ← hi]
    exact (hp v).symm
  choose y hy using fun r => tree_surjective r (relabel π σ r)
  refine ⟨π, Function.update y 0 (first i), by simpa using hm, ?_⟩
  funext r
  by_cases hr : r = 0
  · subst r
    simpa only [family, Function.update_self] using he
  · simp only [family, Function.update_of_ne hr, hy]

/-- Every uniquely constructable family lies in one of the certified orbits. -/
theorem coverage (σ : TreeFamily G) (hu : IsUniquelyConstructable G σ) :
    ∃ (π : Equiv.Perm V) (k : Rep), σ = relabel π (family (rep k)) := by
  obtain ⟨π, x, hx, he⟩ := normalized_index σ
  have h := relabel_unique π hu
  rw [he] at h
  obtain ⟨ρ, k, hk⟩ := normalized_coverage hx h
  refine ⟨ρ.trans π.symm, k, ?_⟩
  rw [← relabel_comp, ← hk, ← he, relabel_cancel]

theorem si1 (σ : TreeFamily (completeDigraph 5)) :
    IsUniquelyConstructable (completeDigraph 5) σ ↔ IsDominant (completeDigraph 5) σ := by
  refine ⟨fun hu => ?_, IsDominant.isUniquelyConstructable⟩
  obtain ⟨π, k, rfl⟩ := coverage σ hu
  exact relabel_dominant π (representative_dominates k).isDominant

end FancherHorowitz.FixedWDAndSI1.K5Orbital
