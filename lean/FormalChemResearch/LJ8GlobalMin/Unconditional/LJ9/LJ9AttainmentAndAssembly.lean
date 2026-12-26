module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.LJ9.LJ9WeakGraph

@[expose] public section
set_option warningAsError false

open scoped Matrix.Norms.Frobenius
open GeneralSoundnessKernel GeneralRigidityUniqueness LJ2DSeparationAndWitness
namespace LJ9GlobalMin
noncomputable section

def sublevel : Set Cloud :=
  {X | X 0 = 0 ∧ CollisionFree X ∧ ljEnergy 3 9 X ≤ U9}

structure Bounds where
  r : ℝ
  D : ℝ
  positive : 0 < r
  separation : ∀ X ∈ sublevel, ∀ i j, i ≠ j → r^2 ≤ sqDist X i j
  diameter : ∀ X ∈ sublevel, ∀ i j, sqDist X i j ≤ D^2

theorem sublevel_nonempty : sublevel.Nonempty := by
  refine ⟨c2vConfig, ?_, c2v_witness.1, c2v_witness.2.le⟩
  funext a
  fin_cases a <;> simp [c2vConfig]

theorem sublevel_compact (b : Bounds) : IsCompact sublevel := by
  let safe : Set Cloud := {X | X 0 = 0 ∧ ∀ i j, i ≠ j → b.r^2 ≤ sqDist X i j}
  have hs : IsClosed safe := by
    have he : safe = {X : Cloud | X 0 = 0} ∩
        ⋂ i, ⋂ j : {j : Fin 9 // i ≠ j}, {X : Cloud | b.r^2 ≤ sqDist X i j.val} := by
      ext X
      exact ⟨fun h => ⟨h.1, Set.mem_iInter₂.mpr fun i j => h.2 i j.val j.property⟩,
        fun h => ⟨h.1, fun i j hn => Set.mem_iInter₂.mp h.2 i ⟨j,hn⟩⟩⟩
    rw [he]
    refine (isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le continuous_const ?_)
    unfold sqDist
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_apply_apply i k).sub (continuous_apply_apply j.val k)).pow 2
  have hf (X : Cloud) (hx : X ∈ safe) : CollisionFree X :=
    fun i j hn => (sq_pos_of_pos b.positive).trans_le (hx.2 i j hn)
  have hc : ContinuousOn (ljEnergy 3 9) safe :=
    fun X hx => (lj9_diff X (hf X hx)).continuousAt.continuousWithinAt
  have hclosed : IsClosed sublevel := by
    have he : sublevel = safe ∩ ljEnergy 3 9 ⁻¹' Set.Iic U9 :=
      Set.ext fun X => ⟨fun h => ⟨⟨h.1,b.separation X h⟩,h.2.2⟩,
        fun h => ⟨h.1.1,hf X h.1,h.2⟩⟩
    rw [he]
    exact hc.preimage_isClosed_of_isClosed hs isClosed_Iic
  let box : Set Cloud := Set.pi Set.univ fun _ =>
    Set.pi Set.univ fun _ => Set.Icc (-|b.D|) |b.D|
  have hb : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hb.of_isClosed_subset hclosed ?_
  intro X hx i _ a _
  have ht := b.diameter X hx i 0
  have hg : X 0 = 0 := hx.1
  simp only [sqDist, hg, Pi.zero_apply, sub_zero] at ht
  have h : X i a ^ 2 ≤ b.D^2 := le_trans
    (Finset.single_le_sum (f := fun k => X i k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ a)) ht
  exact abs_le.mp (sq_le_sq.mp h)

theorem attain (b : Bounds) : ∃ X : Cloud, GlobalMinimizer (ljEnergy 3 9) X := by
  obtain ⟨X,hx,hmin⟩ := (sublevel_compact b).exists_isMinOn sublevel_nonempty
    (show ContinuousOn (ljEnergy 3 9) sublevel from fun Z hz =>
      (lj9_diff Z hz.2.1).continuousAt.continuousWithinAt)
  refine ⟨X,hx.2.1,?_⟩
  intro Z hz
  by_cases hu : ljEnergy 3 9 Z ≤ U9
  · let W : Cloud := Matrix.of fun i a => Z i a - Z 0 a
    have hd (i j : Fin 9) : sqDist W i j = sqDist Z i j := by
      simp [sqDist,W]
    have he : ljEnergy 3 9 W = ljEnergy 3 9 Z := Finset.sum_congr rfl fun p _ =>
      congrArg ljPair (hd p.1 p.2)
    have hw : W ∈ sublevel := by
      refine ⟨by funext a; simp [W],?_,he.trans_le hu⟩
      intro i j hij
      rw [hd]
      exact hz i j hij
    exact (hmin hw).trans_eq he
  · exact hx.2.2.trans (le_of_not_ge hu)

structure Replay (Y : Cloud) (R : ℝ) (K : ℕ) (basis : Fin 21 → Cloud) where
  bounds : Bounds
  slices : 0 < K
  cert : SlicedHessianCertificate (ljEnergy 3 9) Y R K basis
  stationary : Stationary (ljEnergy 3 9) Y
  free : CollisionFree Y
  upper : ljEnergy 3 9 Y ≤ U9
  excluded : Set (WeakGraph 9)
  partition : ∀ X : Cloud, CollisionFree X → ljEnergy 3 9 X ≤ U9 →
    canonical X ∈ excluded ∨ canonical X = canonical Y
  exclude : ∀ X : Cloud, CollisionFree X → Stationary (ljEnergy 3 9) X →
    ljEnergy 3 9 X ≤ U9 → canonical X ∈ excluded → False
  glue : ∀ X : Cloud, CollisionFree X → ljEnergy 3 9 X ≤ U9 → canonical X = canonical Y →
    Stationary (ljEnergy 3 9) X → ∃ Z, congruent X Z ∧ rigidSlice Y (Z - Y) ∧ frobNorm (Z - Y) ≤ R

theorem lj9_global_optimality_and_uniqueness {Y : Cloud} {R : ℝ} {K : ℕ}
    {basis : Fin 21 → Cloud} (h : Replay Y R K basis) :
    GlobalMinimizer (ljEnergy 3 9) Y ∧
      ∀ X, GlobalMinimizer (ljEnergy 3 9) X ↔ congruent X Y :=
  global_optimality_and_uniqueness_of_stationary_gluing h.slices h.cert h.stationary h.free
    lj9_invariant h.upper canonical (canonical Y) h.excluded h.partition h.exclude
    (attain h.bounds) (fun X hf _ => lj9_diff X hf) h.glue

end
end LJ9GlobalMin
