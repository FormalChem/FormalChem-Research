module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Growth

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters
namespace Pure3DLJ7
noncomputable section

/-- All minimizers with the five diagonals put in canonical order have
the same entire labelled distance matrix. -/
theorem same_distances {X Y : Config 7} (hx : Minimizer X) (rx : Region X)
    (hy : Minimizer Y) (ry : Region Y) (i j : Fin 7) :
    sqDist X i j = sqDist Y i j := by
  obtain ⟨W,hw,ew,sw,nw⟩ := align hx rx
  obtain ⟨Z,hz,ez,sz,nz⟩ := align hy ry
  rw [← ew,← ez,aligned_unique hw hz nw nz sw sz]

theorem lj3d_n7_global_minimizer_unique {X Y : Config 7} (hx : Minimizer X) (hy : Minimizer Y) :
    ∃ (σ : Equiv.Perm (Fin 7)) (f : Space ≃ᵃⁱ[ℝ] Space), ∀ i, f (point X i) = point Y (σ i) := by
  obtain ⟨σ,hx',rx⟩ := classify hx
  obtain ⟨τ,hy',ry⟩ := classify hy
  refine ⟨σ.symm.trans τ, ?_⟩
  change ∃ f : Space ≃ᵃⁱ[ℝ] Space, ∀ i, f (point X i) = point (Y ∘ (σ.symm.trans τ)) i
  apply rigid_of_congruent
  apply Congruent.of_dist_eq
  intro i j
  have e := same_distances hx' rx hy' ry (σ.symm i) (σ.symm j)
  change sqDist X (σ (σ.symm i)) (σ (σ.symm j)) = sqDist Y (τ (σ.symm i)) (τ (σ.symm j)) at e
  rw [σ.apply_symm_apply,σ.apply_symm_apply] at e
  simp only [point,EuclideanSpace.dist_eq,Real.dist_eq,sq_abs]
  exact congrArg Real.sqrt e

theorem perm_min {X : Config 7} (h : Minimizer X) (σ : Perm) : Minimizer (X ∘ σ) :=
  ⟨fun _ _ ne => h.1 _ _ (σ.injective.ne ne),fun Z hz =>
    (Pure3DLJ6.energy_perm X σ).trans_le (h.2 Z hz)⟩

/-- Distances are squared. The cyclic order on the equator is 0,1,3,4,2.
Rows 5 and 6 are the two poles. -/
structure Table (X : Config 7) (b c d a : ℝ) : Prop where
  q01 : sqDist X 0 1 = b
  q02 : sqDist X 0 2 = b
  q03 : sqDist X 0 3 = d
  q04 : sqDist X 0 4 = d
  q05 : sqDist X 0 5 = c
  q06 : sqDist X 0 6 = c
  q12 : sqDist X 1 2 = d
  q13 : sqDist X 1 3 = b
  q14 : sqDist X 1 4 = d
  q15 : sqDist X 1 5 = c
  q16 : sqDist X 1 6 = c
  q23 : sqDist X 2 3 = d
  q24 : sqDist X 2 4 = b
  q25 : sqDist X 2 5 = c
  q26 : sqDist X 2 6 = c
  q34 : sqDist X 3 4 = b
  q35 : sqDist X 3 5 = c
  q36 : sqDist X 3 6 = c
  q45 : sqDist X 4 5 = c
  q46 : sqDist X 4 6 = c
  q56 : sqDist X 5 6 = a

def spin : Perm where
  toFun := ![1, 3, 0, 4, 2, 5, 6]
  invFun := ![2, 0, 4, 1, 3, 5, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem spin_region {X : Config 7} (r : Region X) : Region (X ∘ spin) := by
  constructor
  · exact r.b7
  · change Replay.Range 73000 140000 (sqDist X 1 0)
    rw [sq_symm]; exact r.b0
  · exact r.b8
  · exact r.b6
  · exact r.b9
  · exact r.b10
  · change Replay.Range 196000 600000 (sqDist X 3 0)
    rw [sq_symm]; exact r.b2
  · exact r.b15
  · change Replay.Range 196000 600000 (sqDist X 3 2)
    rw [sq_symm]; exact r.b11
  · exact r.b16
  · exact r.b17
  · exact r.b3
  · exact r.b1
  · exact r.b4
  · exact r.b5
  · change Replay.Range 73000 140000 (sqDist X 4 2)
    rw [sq_symm]; exact r.b12
  · exact r.b18
  · exact r.b19
  · exact r.b13
  · exact r.b14
  · exact r.b20

def swapPoles : Perm where
  toFun := ![0, 1, 2, 3, 4, 6, 5]
  invFun := ![0, 1, 2, 3, 4, 6, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem swapPoles_region {X : Config 7} (r : Region X) : Region (X ∘ swapPoles) := by
  constructor
  · exact r.b0
  · exact r.b1
  · exact r.b2
  · exact r.b3
  · exact r.b5
  · exact r.b4
  · exact r.b6
  · exact r.b7
  · exact r.b8
  · exact r.b10
  · exact r.b9
  · exact r.b11
  · exact r.b12
  · exact r.b14
  · exact r.b13
  · exact r.b15
  · exact r.b17
  · exact r.b16
  · exact r.b19
  · exact r.b18
  · change Replay.Range 73000 140000 (sqDist X 6 5)
    rw [sq_symm]; exact r.b20

set_option maxHeartbeats 3500000 in
theorem table_of_region {X : Config 7} (h : Minimizer X) (r : Region X) :
    Table X (sqDist X 0 1) (sqDist X 0 5) (sqDist X 0 3) (sqDist X 5 6) := by
  have t := same_distances h r (perm_min h spin) (spin_region r)
  have f := same_distances h r (perm_min h swapPoles) (swapPoles_region r)
  have t01 : sqDist X 0 1 = sqDist X 1 3 := t 0 1
  have t02 : sqDist X 0 2 = sqDist X 0 1 := (t 0 2).trans (sq_symm X 1 0)
  have t03 : sqDist X 0 3 = sqDist X 1 4 := t 0 3
  have t04 : sqDist X 0 4 = sqDist X 1 2 := t 0 4
  have t05 : sqDist X 0 5 = sqDist X 1 5 := t 0 5
  have f0 : sqDist X 0 5 = sqDist X 0 6 := f 0 5
  have t12 : sqDist X 1 2 = sqDist X 0 3 := (t 1 2).trans (sq_symm X 3 0)
  have t13 : sqDist X 1 3 = sqDist X 3 4 := t 1 3
  have t14 : sqDist X 1 4 = sqDist X 2 3 := (t 1 4).trans (sq_symm X 3 2)
  have t15 : sqDist X 1 5 = sqDist X 3 5 := t 1 5
  have f1 : sqDist X 1 5 = sqDist X 1 6 := f 1 5
  have t23 : sqDist X 2 3 = sqDist X 0 4 := t 2 3
  have t24 : sqDist X 2 4 = sqDist X 0 2 := t 2 4
  have t25 : sqDist X 2 5 = sqDist X 0 5 := t 2 5
  have f2 : sqDist X 2 5 = sqDist X 2 6 := f 2 5
  have t34 : sqDist X 3 4 = sqDist X 2 4 := (t 3 4).trans (sq_symm X 4 2)
  have t35 : sqDist X 3 5 = sqDist X 4 5 := t 3 5
  have f3 : sqDist X 3 5 = sqDist X 3 6 := f 3 5
  have t45 : sqDist X 4 5 = sqDist X 2 5 := t 4 5
  have f4 : sqDist X 4 5 = sqDist X 4 6 := f 4 5
  constructor
  · exact rfl
  · exact t02
  · exact rfl
  · exact (t04).trans t12
  · exact rfl
  · exact f0.symm
  · exact t12
  · exact (((t13).trans t34).trans t24).trans t02
  · exact (((t14).trans t23).trans t04).trans t12
  · exact (((t15).trans t35).trans t45).trans t25
  · exact ((((f1.symm).trans t15).trans t35).trans t45).trans t25
  · exact ((t23).trans t04).trans t12
  · exact (t24).trans t02
  · exact t25
  · exact (f2.symm).trans t25
  · exact ((t34).trans t24).trans t02
  · exact ((t35).trans t45).trans t25
  · exact (((f3.symm).trans t35).trans t45).trans t25
  · exact (t45).trans t25
  · exact ((f4.symm).trans t45).trans t25
  · exact rfl

end
end Pure3DLJ7
