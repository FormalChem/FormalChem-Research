module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.ContactForce

@[expose] public section
set_option warningAsError false

/-! Full stationary separation. An axis with small length requires one deep
contact at each end. The first field estimate places the other four particles
between them in axial projection. Force balance at the two extreme particles
then sharpens the second field estimate enough to exclude the axis. -/

open LJ8SoundnessKernel Pure3DSubclusters Finset
namespace Pure3DLJ8
noncomputable section

theorem other_exists : ∀ k : Fin 8, k ≠ 0 → k ≠ 1 → ∃ i, other i = k := by decide

theorem opposite {X : Config 8} (hs : Stationary X) (hf : CollisionFree X)
    (he : ljEnergy X ≤ U8) (hm : Shortest X) (hd : axis X ≤ (9013/10000)^2) :
    ∃ l, Deep (axis X) (rightQ X l) (leftQ X l) := by
  have h10 : sqDist X 1 0 = axis X := sq_symm X 1 0
  obtain ⟨k,h1,h0,h,_⟩ := deep_opposite hs hf he 1 0 (by decide)
    (fun i j ne => h10.le.trans (hm i j ne)) (h10.le.trans hd)
  obtain ⟨l,rfl⟩ := other_exists k h0 h1
  rw [h10] at h
  exact ⟨l,h⟩

theorem third_bound (f : Fin 6 → ℝ) (k l j : Fin 6) (kl : k ≠ l) (jk : j ≠ k)
    (jl : j ≠ l) (hk : -135/100 ≤ f k) (hl : -135/100 ≤ f l) (hj : -182/100 ≤ f j)
    (all : ∀ i, -312/100 ≤ f i) : -1388/100 ≤ ∑ i, f i := by
  have h := sum_le_sum (s := (univ : Finset (Fin 6))) (g := f)
    (f := fun i => -312/100 + (if i = k then 177/100 else 0) +
      (if i = l then 177/100 else 0) + (if i = j then 130/100 else 0)) (by
      intro i _
      by_cases a : i = k
      · subst i; simp only [kl,jk.symm,↓reduceIte]; linarith only [hk]
      by_cases b : i = l
      · subst i; simp only [kl.symm,jl.symm,↓reduceIte]; linarith only [hl]
      by_cases c : i = j
      · subst i; simp only [jk,jl,↓reduceIte]; linarith only [hj]
      simpa [a,b,c] using all i)
  norm_num [sum_add_distrib] at h ⊢
  exact h

theorem interior {X : Config 8} (hs : Stationary X) (hf : CollisionFree X)
    (he : ljEnergy X ≤ U8) (hm : Shortest X) (hd : axis X ≤ (9013/10000)^2)
    {k l : Fin 6} (hk : Deep (axis X) (leftQ X k) (rightQ X k))
    (hl : Deep (axis X) (rightQ X l) (leftQ X l)) (kl : k ≠ l)
    (j : Fin 6) (jk : j ≠ k) (jl : j ≠ l) :
    -(28/100)*axis X ≤ proj (axis X) (leftQ X j) (rightQ X j) ∧
    -(28/100)*axis X ≤ proj (axis X) (rightQ X j) (leftQ X j) := by
  have ht := Triangle.of_axis X hf he hm
  have ha := shortest_gt_078 hs hf he hm
  let f := fun i => field (axis X) (leftQ X i) (rightQ X i)
  have hk' := (deep_bounds (ht k) ha hk).1
  have hl' : -135/100 ≤ f l := by
    simpa only [f,field,add_comm] using (deep_bounds (ht l).swap ha hl).1
  have hj : f j < -182/100 := by
    by_contra! hn
    have hsum := third_bound f k l j kl jk jl hk' hl' hn (fun i => field_lower (ht i) hd)
    have e := (hs.two_center hf 2 (5/2) (by norm_num)).trans he
    have u : 18654/10000 ≤ (axis X)⁻¹^3 :=
      le_trans (by norm_num) (inv_cube (hf 0 1 (by decide)) hd)
    unfold f field at hsum
    unfold U8 shift vir at e
    linarith only [e,hsum,u,sq_nonneg ((axis X)⁻¹^3-18654/10000)]
  constructor
  · exact le_of_not_gt fun h => hj.not_ge (outside_lower (ht j) ha h.le)
  · apply le_of_not_gt; intro hh
    apply hj.not_ge
    simpa only [f,field,add_comm] using outside_lower (ht j).swap ha hh.le

theorem contact_middle {d a b : ℝ} (t : Triangle d a b) (hd : 78/100 < d)
    (h : Deep d a b) (hforce : -force d a b + force d b a ≤ 105/100) :
    -13 ≤ middle d a b := by
  have e := (deep_bounds t hd h).2
  unfold adjusted bond at e
  unfold middle bond
  linarith only [e,hforce]

theorem two_sum (f : Fin 6 → ℝ) (k l : Fin 6) (kl : k ≠ l)
    (hk : -13 ≤ f k) (hl : -13 ≤ f l) (ho : ∀ j, j ≠ k → j ≠ l → -491/100 ≤ f j) :
    -4564/100 ≤ ∑ i, f i := by
  have h := sum_le_sum (s := (univ : Finset (Fin 6))) (g := f)
    (f := fun i => -491/100 + (if i = k then -809/100 else 0) +
      (if i = l then -809/100 else 0)) (by
      intro i _
      by_cases a : i = k
      · subst i; simp only [kl,↓reduceIte]; linarith only [hk]
      by_cases b : i = l
      · subst i; simp only [kl.symm,↓reduceIte]; linarith only [hl]
      simpa [a,b] using ho i a b)
  norm_num [sum_add_distrib] at h ⊢
  exact h

set_option maxHeartbeats 1000000 in
theorem shortest_separation {X : Config 8} (hs : Stationary X) (hf : CollisionFree X)
    (he : ljEnergy X ≤ U8) (hm : Shortest X) : (9013/10000 : ℝ)^2 < axis X := by
  by_contra! hd
  obtain ⟨k,hk,_⟩ := deep_contact hs hf he hm hd
  obtain ⟨l,hl⟩ := opposite hs hf he hm hd
  have ht := Triangle.of_axis X hf he hm
  have ha := shortest_gt_078 hs hf he hm
  have hk' : proj (axis X) (leftQ X k) (rightQ X k) ≤ -(28/100)*axis X :=
    hk.2.trans (by linarith only [(ht k).da])
  have hl' : proj (axis X) (rightQ X l) (leftQ X l) ≤ -(28/100)*axis X :=
    hl.2.trans (by linarith only [(ht l).db])
  have kl : k ≠ l := by
    rintro rfl
    unfold proj at hk' hl'
    linarith only [ha,hk',hl']
  have mid := interior hs hf he hm hd hk hl kl
  have ek (j : Fin 6) : height X 0 1 (other k) ≤ height X 0 1 (other j) := by
    change proj (axis X) (leftQ X k) (rightQ X k) ≤ proj (axis X) (leftQ X j) (rightQ X j)
    by_cases jk : j = k
    · exact jk ▸ le_rfl
    by_cases jl : j = l
    · subst j; unfold proj at hk' hl' ⊢; linarith only [ha,hk',hl']
    exact hk'.trans (mid j jk jl).1
  have el (j : Fin 6) : height X 1 0 (other l) ≤ height X 1 0 (other j) := by
    unfold height
    rw [sq_symm X 1 0]
    change proj (axis X) (rightQ X l) (leftQ X l) ≤ proj (axis X) (rightQ X j) (leftQ X j)
    by_cases jl : j = l
    · exact jl ▸ le_rfl
    by_cases jk : j = k
    · subst j; unfold proj at hk' hl' ⊢; linarith only [ha,hk',hl']
    exact hl'.trans (mid j jk jl).2
  have fk := contact_force hs hf 0 1 (.inl ⟨rfl,rfl⟩) hd k ek
  have fl := contact_force hs hf 1 0 (.inr ⟨rfl,rfl⟩) (by rw [sq_symm]; exact hd) l el
  rw [sq_symm X 1 0] at fl
  have hsum := two_sum (fun i => middle (axis X) (leftQ X i) (rightQ X i)) k l kl
    (contact_middle (ht k) ha hk fk)
    (by simpa only [middle,add_comm] using contact_middle (ht l).swap ha hl fl)
    (fun j jk jl => middle_lower (ht j) ha hd (mid j jk jl).1 (mid j jk jl).2)
  have e := (hs.two_center hf 2 (25/2) (by norm_num)).trans he
  have u : 18654/10000 ≤ (axis X)⁻¹^3 :=
    le_trans (by norm_num) (inv_cube (hf 0 1 (by decide)) hd)
  unfold middle at hsum
  unfold U8 shift vir at e
  linarith only [e,hsum,u,sq_nonneg ((axis X)⁻¹^3-18654/10000)]

theorem lj8_stationary_rmin_9013 (X : Config 8) (hf : CollisionFree X) (hs : Stationary X)
    (he : ljEnergy X ≤ U8) (i j : Fin 8) (hne : i ≠ j) :
    (9013/10000 : ℝ)^2 < sqDist X i j := by
  obtain ⟨a,b,hab,hm⟩ := shortest_pair X
  obtain ⟨σ,ha,hb⟩ := relabel a b hab
  have eq (u v : Fin 8) : sqDist (X ∘ σ) u v = sqDist X (σ u) (σ v) := rfl
  have h := shortest_separation (hs.perm σ) (fun _ _ ne => hf _ _ (σ.injective.ne ne))
    ((Pure3DLJ6.energy_perm X σ).le.trans he) (by
      intro c d ne
      rw [axis,eq,ha,hb,eq]
      exact hm _ _ (σ.injective.ne ne))
  rw [axis,eq,ha,hb] at h
  exact h.trans_le (hm i j hne)

theorem lj8_minimizer_rmin_9013 {X : Config 8} (hm : Minimizer X)
    (i j : Fin 8) (hne : i ≠ j) : (9013/10000 : ℝ)^2 < sqDist X i j :=
  lj8_stationary_rmin_9013 X hm.1 (stationary_of_minimizer hm)
    ((hm.2 LJ8UpperAndSeparation.csConfig LJ8UpperAndSeparation.lj8_Cs_witness_upper_bound.1).trans
      LJ8UpperAndSeparation.lj8_Cs_witness_upper_bound.2.le) i j hne

end
end Pure3DLJ8
