module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.LJ8UpperAndSeparation

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel
namespace Pure3DSubclusters
noncomputable section
open Finset

variable {N : ℕ}

def Minimizer (X : Config N) : Prop :=
  CollisionFree X ∧ ∀ Y : Config N, CollisionFree Y → ljEnergy X ≤ ljEnergy Y

def UnitSimplex (X : Config N) : Prop := ∀ i j, i ≠ j → sqDist X i j = 1

theorem lj3d_pair_lower (q : ℝ) : -1 ≤ ljPair q ∧ (ljPair q = -1 ↔ q = 1) := by
  refine ⟨ljPair_ge_neg_one _, ?_⟩
  rw [ljPair_eq_square]
  constructor
  · intro h
    have he : q⁻¹ ^ 3 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    exact inv_eq_one.mp ((show Odd 3 by decide).pow_injective (by simpa using he))
  · rintro rfl
    norm_num

theorem sq_symm (X : Config N) (i j : Fin N) : sqDist X i j = sqDist X j i := by
  simp only [sqDist, ← neg_sub (X j _) (X i _), even_two.neg_pow]

theorem simplex_congruent {X Y : Config N} (hx : UnitSimplex X) (hy : UnitSimplex Y) :
    Congruent (fun i => (WithLp.toLp 2 (X i) : EuclideanSpace ℝ (Fin 3)))
      (fun i => (WithLp.toLp 2 (Y i) : EuclideanSpace ℝ (Fin 3))) := by
  apply Congruent.of_dist_eq
  intro i j
  by_cases h : i = j
  · simp [h]
  simp only [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]
  exact congrArg Real.sqrt ((hx i j h).trans (hy i j h).symm)

theorem unit_iff (X : Config N) :
    -((unorderedPairs N).card : ℝ) ≤ ljEnergy X ∧
      (ljEnergy X = -((unorderedPairs N).card : ℝ) ↔ UnitSimplex X) := by
  have h : ∀ p ∈ unorderedPairs N, (-1 : ℝ) ≤ ljPair (sqDist X p.1 p.2) :=
    fun _ _ => ljPair_ge_neg_one _
  have he : ∑ _p ∈ unorderedPairs N, (-1 : ℝ) = -((unorderedPairs N).card : ℝ) := by simp
  unfold ljEnergy
  rw [← he, eq_comm, sum_eq_sum_iff_of_le h]
  refine ⟨sum_le_sum h, ?_⟩
  constructor
  · intro hh i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact (lj3d_pair_lower _).2.mp (hh (i,j) (mem_filter.mpr ⟨mem_univ _,hlt⟩)).symm
    · rw [sq_symm]
      exact (lj3d_pair_lower _).2.mp (hh (j,i) (mem_filter.mpr ⟨mem_univ _,hlt⟩)).symm
  · intro hh p hp
    exact ((lj3d_pair_lower _).2.mpr (hh _ _ (mem_filter.mp hp).2.ne)).symm

def vertices : Config 4 :=
  let a := Real.sqrt (1/2)
  ![![0,0,0], ![0,a,a], ![a,0,a], ![a,a,0]]

theorem regular : UnitSimplex vertices := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num)
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | norm_num [vertices, sqDist, Fin.sum_univ_three, h]

theorem classification (hN : N ≤ 4) (m : ℝ) (hm : ((unorderedPairs N).card : ℝ) = m) :
    (∃ X : Config N, Minimizer X ∧ ljEnergy X = -m) ∧
      (∀ X : Config N, -m ≤ ljEnergy X ∧ (Minimizer X ↔ UnitSimplex X)) := by
  let V : Config N := fun i => vertices (Fin.castLE hN i)
  have hu : UnitSimplex V := fun i j hij => regular _ _ (fun h => hij (Fin.ext (congrArg (@Fin.val 4) h)))
  have hf : CollisionFree V := fun i j hij => by rw [hu i j hij]; norm_num
  have he := (unit_iff V).2.mpr hu
  rw [← hm]
  refine ⟨⟨V, ⟨hf, fun Y _ => he.le.trans (unit_iff Y).1⟩, he⟩,
    fun X => ⟨(unit_iff X).1, ?_⟩⟩
  constructor
  · intro hx
    exact (unit_iff X).2.mp (le_antisymm ((hx.2 V hf).trans he.le) (unit_iff X).1)
  · intro hx
    exact ⟨fun i j hij => by rw [hx i j hij]; norm_num,
      fun Y _ => ((unit_iff X).2.mpr hx).le.trans (unit_iff Y).1⟩

theorem lj3d_n2_global_minimizer :
    (∃ X : Config 2, Minimizer X ∧ ljEnergy X = -1) ∧
      (∀ X : Config 2, -1 ≤ ljEnergy X ∧ (Minimizer X ↔ UnitSimplex X)) :=
  classification (by decide) _ (by norm_num [show (unorderedPairs 2).card = 1 by decide])

theorem lj3d_n3_global_minimizer :
    (∃ X : Config 3, Minimizer X ∧ ljEnergy X = -3) ∧
      (∀ X : Config 3, -3 ≤ ljEnergy X ∧ (Minimizer X ↔ UnitSimplex X)) :=
  classification (by decide) _ (by norm_num [show (unorderedPairs 3).card = 3 by decide])

theorem lj3d_n4_global_minimizer :
    (∃ X : Config 4, Minimizer X ∧ ljEnergy X = -6) ∧
      (∀ X : Config 4, -6 ≤ ljEnergy X ∧ (Minimizer X ↔ UnitSimplex X)) :=
  classification (by decide) _ (by norm_num [show (unorderedPairs 4).card = 6 by decide])

end
end Pure3DSubclusters
