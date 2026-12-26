module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DSubclusters.Simplex

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel
namespace Pure3DSubclusters
noncomputable section
open Finset

open EuclideanGeometry AffineSubspace
abbrev Space := EuclideanSpace ℝ (Fin 3)
def point {N : ℕ} (X : Config N) (i : Fin N) : Space := WithLp.toLp 2 (X i)

variable {N : ℕ}

theorem extend_congruence {X Y : Fin N → Space} (h : Congruent X Y)
    (s : Finset (Fin N)) : ∃ f : Space ≃ᵃⁱ[ℝ] Space, ∀ i ∈ s, f (X i) = Y i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨AffineIsometryEquiv.refl ℝ Space, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨f,hf⟩ := ih
    let P := perpBisector (f (X i)) (Y i)
    refine ⟨f.trans (reflection P), ?_⟩
    intro j hj
    change reflection P (f (X j)) = Y j
    rcases mem_insert.mp hj with rfl | hj
    · exact reflection_perpBisector_left _ _
    · have hmem : f (X j) ∈ P := by
        rw [show P = perpBisector (f (X i)) (Y i) by rfl, mem_perpBisector_iff_dist_eq,
          f.dist_map, hf j hj, h.dist_eq]
      exact ((reflection_eq_self_iff _).mpr hmem).trans (hf j hj)

theorem rigid_of_congruent {X Y : Config N} (h : Congruent (point X) (point Y)) :
    ∃ f : Space ≃ᵃⁱ[ℝ] Space, ∀ i, f (point X i) = point Y i := by
  obtain ⟨f,hf⟩ := extend_congruence h univ
  exact ⟨f,fun i => hf i (mem_univ _)⟩

theorem lj3d_n2_global_minimizer_unique {X Y : Config 2} (hx : Minimizer X) (hy : Minimizer Y) :
    ∃ f : Space ≃ᵃⁱ[ℝ] Space, ∀ i, f (point X i) = point Y i :=
  rigid_of_congruent (simplex_congruent ((lj3d_n2_global_minimizer.2 X).2.mp hx)
    ((lj3d_n2_global_minimizer.2 Y).2.mp hy))

theorem lj3d_n3_global_minimizer_unique {X Y : Config 3} (hx : Minimizer X) (hy : Minimizer Y) :
    ∃ f : Space ≃ᵃⁱ[ℝ] Space, ∀ i, f (point X i) = point Y i :=
  rigid_of_congruent (simplex_congruent ((lj3d_n3_global_minimizer.2 X).2.mp hx)
    ((lj3d_n3_global_minimizer.2 Y).2.mp hy))

theorem lj3d_n4_global_minimizer_unique {X Y : Config 4} (hx : Minimizer X) (hy : Minimizer Y) :
    ∃ f : Space ≃ᵃⁱ[ℝ] Space, ∀ i, f (point X i) = point Y i :=
  rigid_of_congruent (simplex_congruent ((lj3d_n4_global_minimizer.2 X).2.mp hx)
    ((lj3d_n4_global_minimizer.2 Y).2.mp hy))

end
end Pure3DSubclusters
