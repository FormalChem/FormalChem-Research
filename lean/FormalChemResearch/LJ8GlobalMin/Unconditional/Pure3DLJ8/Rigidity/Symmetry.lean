module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Rigidity.Glue

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel LJ8RigidityUniqueness Matrix Finset
namespace Pure3DLJ8
noncomputable section
set_option maxHeartbeats 30000000

/-- The nonidentity symmetry exchanges the two pairs on opposite sides
of the mirror and fixes particles 3, 5, 6 and 7. -/
def mirror : Equiv.Perm (Fin 8) where
  toFun := ![1,0,4,3,2,5,6,7]
  invFun := ![1,0,4,3,2,5,6,7]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem mirror_ref (e : Edge 8) :
    |sqDist V2.reference (mirror e.val.1) (mirror e.val.2) - V2.ref e| ≤ 1/10^6 := by
  have he := mem_univ e
  rw [V2.edges8] at he
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [V2.ref,distVector,sqDist,mirror,V2.reference,Fin.sum_univ_three,abs_le]

theorem dist_error {Y : Points 8} (hy : Certified Y) (i j : Fin 8) :
    |sqDist Y i j - sqDist V2.reference i j| ≤ 1/10^6 := by
  have h (a b : Fin 8) (lt : a < b) :
      |sqDist Y a b - sqDist V2.reference a b| ≤ 1/10^6 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    exact (single_le_sum (f := fun p => (distVector Y p - V2.ref p)^2)
      (fun _ _ => sq_nonneg _) (mem_univ (⟨(a,b),lt⟩ : Edge 8))).trans
      (hy.error.trans (by norm_num [V2.errorSq]))
  rcases lt_trichotomy i j with t|t|t
  · exact h i j t
  · subst j; norm_num [sqDist]
  · rw [Pure3DSubclusters.sq_symm Y,Pure3DSubclusters.sq_symm V2.reference]
    exact h j i t

theorem Certified.mirror_isometry {Y : Points 8} (hy : Certified Y) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q * Qᵀ = 1 ∧
      LJ8RigidityUniqueness.relabel mirror Y * Q = Y := by
  let X := LJ8RigidityUniqueness.relabel mirror Y
  have hx : LJ8RigidityUniqueness.centered X := fun a =>
    (Equiv.sum_comp mirror (fun i => Y i a)).trans (hy.centered a)
  refine hy.equal_after_rotation X hx ?_ (Pure3DLJ6.energy_perm Y mirror).le
  have he (e : Edge 8) : (distVector X e - V2.ref e)^2 ≤ (2/10^6:ℝ)^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    apply (abs_sub_le _ (sqDist V2.reference (mirror e.val.1) (mirror e.val.2)) _).trans
    exact (add_le_add (dist_error hy _ _) (mirror_ref e)).trans (by norm_num)
  exact (sum_le_sum fun e _ => he e).trans (by
    rw [sum_const,nsmul_eq_mul,show (univ : Finset (Edge 8)).card = 28 by decide +kernel]
    norm_num [V2.cutoff])

def adj (i j : Fin 8) : Bool :=
  if i = j then false else (153240326:ℕ).testBit (edgeIndex i j)

def degree (i : Fin 8) := ∑ j, (adj i j).toNat

theorem graph_perm (σ : Equiv.Perm (Fin 8)) (h : ∀ i j, adj (σ i) (σ j) = adj i j) :
    σ = Equiv.refl _ ∨ σ = mirror := by
  have d (i : Fin 8) : degree (σ i) = degree i := by
    unfold degree
    rw [← Equiv.sum_comp σ (fun j => (adj (σ i) j).toNat)]
    simp only [h]
  have d2 : ∀ i : Fin 8, degree i = 2 → i = 0 ∨ i = 1 := by decide +kernel
  have h0 := d2 (σ 0) ((d 0).trans (by decide +kernel))
  have h1 := d2 (σ 1) ((d 1).trans (by decide +kernel))
  have id (i j : Fin 8) (hd : degree j = degree i) (a : j = 0 ↔ i = 0)
      (b : adj j 0 = adj i 0) (c : adj j 1 = adj i 1) : j = i := by
    revert i j
    decide +kernel
  have flip (i j : Fin 8) (hd : degree j = degree i) (a : j = 1 ↔ i = 0)
      (b : adj j 1 = adj i 0) (c : adj j 0 = adj i 1) : j = mirror i := by
    revert i j
    decide +kernel
  have ne := σ.injective.ne (show (0:Fin 8) ≠ 1 by decide)
  rcases h0 with h0|h0
  · have h1 := h1.resolve_left (fun t => ne (h0.trans t.symm))
    left
    apply Equiv.ext
    intro i
    exact id i (σ i) (d i) (by simpa only [h0] using (σ.apply_eq_iff_eq (x := i) (y := 0)))
      (by simpa only [h0] using h i 0) (by simpa only [h1] using h i 1)
  · have h1 := h1.resolve_right (fun t => ne (h0.trans t.symm))
    right
    apply Equiv.ext
    intro i
    exact flip i (σ i) (d i) (by simpa only [h0] using (σ.apply_eq_iff_eq (x := i) (y := 0)))
      (by simpa only [h0] using h i 0) (by simpa only [h1] using h i 1)

/-- Exact distance automorphism group of the certified stationary point. -/
theorem Certified.cs {Y : Points 8} (hy : Certified Y) (σ : Equiv.Perm (Fin 8)) :
    (∀ i j, sqDist Y (σ i) (σ j) = sqDist Y i j) ↔ σ = Equiv.refl _ ∨ σ = mirror := by
  constructor
  · intro he
    apply graph_perm
    intro i j
    by_cases h : i = j
    · simp [adj,h]
    simp only [adj,σ.injective.ne h,h,ite_false]
    apply Bool.eq_iff_iff.mpr
    rw [← hy.mask _ _ (σ.injective.ne h),← hy.mask _ _ h]
    unfold Weak
    rw [he]
  · rintro (rfl|rfl)
    · intro i j; rfl
    · obtain ⟨Q,hQ,h⟩ := hy.mirror_isometry
      intro i j
      exact (rotate_dist _ _ hQ i j).symm.trans (congrArg (fun Z => sqDist Z i j) h)

end
end Pure3DLJ8
