module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Separation

@[expose] public section
set_option warningAsError false

/-! A deletion bound forces a long edge opposite each end of a short axis. -/

open LJ8SoundnessKernel LJ8UpperAndSeparation Finset
namespace Pure3DLJ8
noncomputable section

theorem star_bond {d a b : ℝ} (t : Triangle d a b) (h : 78/100 < d)
    (he : ¬ (a ≤ 95/100 ∧ proj d a b ≤ -(28/100)*a)) :
    -3 ≤ bond 2 11 d a b := by
  rcases le_total 1 a with h1|h1
  · have e := rowCheck_sound (d := d) (a := a) (b := b) (l := 1) (h := 7) (p := 1/2)
      (w := 11) (g := -3) (by push_cast; exact h1) (by push_cast; exact t.capA)
      (.inr (by norm_num)) t.db (by decide +kernel)
    push_cast at e
    exact e
  rcases le_total (95/100) a with h2|h2
  · have e := rowCheck_sound (d := d) (a := a) (b := b) (l := 95/100) (h := 1) (p := -1)
      (w := 11) (g := -3) (by push_cast; exact h2) (by push_cast; exact h1)
      (.inl (by simpa using t.projection.1)) t.db (by decide +kernel)
    push_cast at e
    exact e
  have hp : -(28/100)*a < proj d a b := lt_of_not_ge (fun hn => he ⟨h2,hn⟩)
  have e := rowCheck_sound (d := d) (a := a) (b := b) (l := 78/100) (h := 1) (p := -28/100)
    (w := 11) (g := -3) (by push_cast; exact h.le.trans t.da) (by push_cast; exact h1)
    (.inl (by push_cast; linarith)) t.db (by decide +kernel)
  push_cast at e
  exact e

def Deep (d a b : ℝ) : Prop := a ≤ 95/100 ∧ proj d a b ≤ -(28/100)*a

theorem deep_contact {X : Config 8} (hs : Stationary X) (hf : CollisionFree X)
    (he : ljEnergy X ≤ U8) (hm : Shortest X) (hd : axis X ≤ (9013/10000)^2) :
    ∃ k, Deep (axis X) (leftQ X k) (rightQ X k) ∧ 199/100 < rightQ X k := by
  have h := shortest_gt_078 hs hf he hm
  by_contra! hn
  have hsum := sum_le_sum (s := (univ : Finset (Fin 6)))
    (f := fun _ => (-3:ℝ)) (g := fun k => bond 2 11 (axis X) (leftQ X k) (rightQ X k)) (by
      intro k _
      have t := Triangle.of_axis X hf he hm k
      apply star_bond t h
      rintro ⟨ha,hp⟩
      have hc : Deep (axis X) (leftQ X k) (rightQ X k) := ⟨ha,hp⟩
      unfold proj at hp
      linarith only [hn k hc,h,t.da,hp])
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hsum
  have e := (hs.deletion hf 2 11 (by norm_num)).trans he
  have u : 18654/10000 ≤ (axis X)⁻¹^3 :=
    le_trans (by norm_num) (inv_cube (hf 0 1 (by decide)) hd)
  unfold U8 shift vir at e
  linarith only [hsum,e,u,sq_nonneg ((axis X)⁻¹^3-18654/10000)]

theorem deep_opposite {X : Config 8} (hs : Stationary X) (hf : CollisionFree X)
    (he : ljEnergy X ≤ U8) (i j : Fin 8) (hne : i ≠ j)
    (hm : ∀ a b, a ≠ b → sqDist X i j ≤ sqDist X a b)
    (hd : sqDist X i j ≤ (9013/10000)^2) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ Deep (sqDist X i j) (sqDist X i k) (sqDist X j k) ∧
      199/100 < sqDist X j k := by
  obtain ⟨σ,ha,hb⟩ := relabel i j hne
  have eq (a b : Fin 8) : sqDist (X ∘ σ) a b = sqDist X (σ a) (σ b) := rfl
  have hm' : Shortest (X ∘ σ) := by
    intro a b ne
    rw [axis,eq,ha,hb,eq]
    exact hm _ _ (σ.injective.ne ne)
  obtain ⟨k,hk⟩ := deep_contact (hs.perm σ)
    (fun _ _ ne => hf _ _ (σ.injective.ne ne)) ((Pure3DLJ6.energy_perm X σ).le.trans he) hm'
    (by rw [axis,eq,ha,hb]; exact hd)
  simp only [axis,leftQ,rightQ,eq,ha,hb] at hk
  exact ⟨σ (other k), ha ▸ σ.injective.ne (show other k ≠ 0 by fin_cases k <;> decide),
    hb ▸ σ.injective.ne (show other k ≠ 1 by fin_cases k <;> decide), hk⟩

theorem shortest_pair (X : Config 8) :
    ∃ i j, i ≠ j ∧ ∀ a b, a ≠ b → sqDist X i j ≤ sqDist X a b := by
  obtain ⟨p,hp,h⟩ := exists_min_image (unorderedPairs 8) (fun p => sqDist X p.1 p.2)
    ⟨(0,1),by decide⟩
  refine ⟨p.1,p.2,(mem_filter.mp hp).2.ne,?_⟩
  intro a b ne
  rcases lt_or_gt_of_ne ne with hab|hab
  · exact h (a,b) (mem_filter.mpr ⟨mem_univ _,hab⟩)
  rw [Pure3DSubclusters.sq_symm X a b]
  exact h (b,a) (mem_filter.mpr ⟨mem_univ _,hab⟩)

theorem lj8_stationary_rmin_078 {X : Config 8} (hs : Stationary X) (hf : CollisionFree X)
    (he : ljEnergy X ≤ U8) (a b : Fin 8) (hne : a ≠ b) : 78/100 < sqDist X a b := by
  obtain ⟨i,j,hij,hm⟩ := shortest_pair X
  obtain ⟨σ,ha,hb⟩ := relabel i j hij
  have eq (a b : Fin 8) : sqDist (X ∘ σ) a b = sqDist X (σ a) (σ b) := rfl
  have h := shortest_gt_078 (hs.perm σ) (fun _ _ ne => hf _ _ (σ.injective.ne ne))
    ((Pure3DLJ6.energy_perm X σ).le.trans he) (by
      intro c d ne
      rw [axis,eq,ha,hb,eq]
      exact hm _ _ (σ.injective.ne ne))
  rw [axis,eq,ha,hb] at h
  exact h.trans_le (hm a b hne)

end
end Pure3DLJ8
