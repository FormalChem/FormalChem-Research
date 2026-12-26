module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DSubclusters
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Support.LJ2DSeparationAndWitness

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters Finset
namespace Pure3DLJ6
noncomputable section

/-- Both the small-cluster minimizer predicate and the general kernel use the
same sum over unordered pairs of squared distances. -/
theorem energy_eq_general {N : ℕ} (X : Config N) :
    ljEnergy X = LJ2DSeparationAndWitness.ljEnergy 3 N X := rfl

theorem lj3d_n6_energy_eq_general (X : Config 6) :
    ljEnergy X = LJ2DSeparationAndWitness.ljEnergy 3 6 X := energy_eq_general X

abbrev Pair := Fin 6 × Fin 6
def q (X : Config 6) (p : Pair) := sqDist X p.1 p.2
def axes : Finset Pair := {(0,1),(2,3),(4,5)}
def sides : Finset Pair := unorderedPairs 6 \ axes

theorem sum_axes (f : Pair → ℝ) :
    ∑ p ∈ axes, f p = f (0,1) + f (2,3) + f (4,5) := by
  simp [axes,add_assoc]

theorem sum_sides (f : Pair → ℝ) : ∑ p ∈ sides, f p =
    f (0,2) + f (0,3) + f (1,2) + f (1,3) +
    f (0,4) + f (0,5) + f (1,4) + f (1,5) +
    f (2,4) + f (2,5) + f (3,4) + f (3,5) := by
  rw [show sides = {(0,2),(0,3),(1,2),(1,3),(0,4),(0,5),(1,4),(1,5),
    (2,4),(2,5),(3,4),(3,5)} by decide]
  simp [add_assoc]

theorem partition (f : Pair → ℝ) :
    ∑ p ∈ unorderedPairs 6, f p = ∑ p ∈ sides, f p + ∑ p ∈ axes, f p :=
  (sum_sdiff (by decide : axes ⊆ unorderedPairs 6)).symm

theorem energy_split (X : Config 6) :
    ljEnergy X = ∑ p ∈ sides, ljPair (q X p) + ∑ p ∈ axes, ljPair (q X p) :=
  partition (fun p => ljPair (q X p))

theorem total_loss (X : Config 6) :
    ∑ p ∈ unorderedPairs 6, loss (q X p) = ljEnergy X + 15 := by
  have h (p : Pair) : loss (q X p) = ljPair (q X p) + 1 := by
    rw [ljPair_eq_square]; unfold loss; ring
  simp_rw [h]
  simp [sum_add_distrib, ljEnergy, q, show (unorderedPairs 6).card = 15 by decide]

/-- Optimal edge length, and its square. -/
def edge : ℝ := (257/264 : ℝ) ^ (1/6 : ℝ)
def s : ℝ := edge ^ 2

theorem edge_pos : 0 < edge := by unfold edge; positivity
theorem edge_pow : edge ^ 6 = 257/264 := by
  unfold edge
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 257/264)]
  norm_num

theorem s_cube : s ^ 3 = 257/264 := by
  rw [s, ← pow_mul]; exact edge_pow

theorem s_bounds : 99/100 ≤ s ∧ s ≤ 1 := by
  have h : StrictMono (fun x : ℝ => x ^ 3) := (show Odd 3 by decide).strictMono_pow
  constructor <;> apply h.le_iff_le.mp <;> norm_num [s_cube]

def octahedron : Config 6 :=
  let r := Real.sqrt (s/2)
  ![![r,0,0],![-r,0,0],![0,r,0],![0,-r,0],![0,0,r],![0,0,-r]]

structure Shape (X : Config 6) : Prop where
  short : ∀ p ∈ sides, q X p = s
  long : ∀ p ∈ axes, q X p = 2*s

set_option maxHeartbeats 1000000 in
theorem octahedron_shape : Shape octahedron := by
  have hr := Real.sq_sqrt (show 0 ≤ s/2 by linarith [s_bounds.1])
  norm_num at hr
  constructor
  · intro p hp
    rw [show sides = {(0,2),(0,3),(1,2),(1,3),(0,4),(0,5),(1,4),(1,5),
      (2,4),(2,5),(3,4),(3,5)} by decide] at hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [q,octahedron,sqDist,Fin.sum_univ_three] <;> linarith
  · intro p hp
    simp only [axes,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;>
      norm_num [q,octahedron,sqDist,Fin.sum_univ_three] <;> linarith

theorem shape_free {X : Config 6} (h : Shape X) : CollisionFree X := by
  apply (collisionFree_iff_pair_positive X).2
  intro p hp
  change 0 < q X p
  by_cases ha : p ∈ axes
  · rw [h.long p ha]; linarith [s_bounds.1]
  · rw [h.short p (mem_sdiff.mpr ⟨hp,ha⟩)]; linarith [s_bounds.1]

theorem octahedral_square (b : ℝ) :
    12 * ljPair b + 3 * ljPair (2*b) =
      -3267/257 + 771/64 * (b⁻¹^3 - 264/257)^2 := by
  simp only [ljPair,mul_inv_rev]
  ring

theorem exact_energy : 12 * ljPair s + 3 * ljPair (2*s) = -3267/257 := by
  rw [octahedral_square, inv_pow,s_cube]
  norm_num

theorem shape_energy {X : Config 6} (h : Shape X) : ljEnergy X = -3267/257 := by
  rw [energy_split, sum_congr rfl (show ∀ p ∈ sides, ljPair (q X p) = ljPair s from
    fun p hp => congrArg ljPair (h.short p hp)), sum_congr rfl
    (show ∀ p ∈ axes, ljPair (q X p) = ljPair (2*s) from
      fun p hp => congrArg ljPair (h.long p hp))]
  simpa [show sides.card = 12 by decide, show axes.card = 3 by decide] using exact_energy

theorem lj3d_n6_witness : CollisionFree octahedron ∧ ljEnergy octahedron = -3267/257 :=
  ⟨shape_free octahedron_shape,shape_energy octahedron_shape⟩

end
end Pure3DLJ6
