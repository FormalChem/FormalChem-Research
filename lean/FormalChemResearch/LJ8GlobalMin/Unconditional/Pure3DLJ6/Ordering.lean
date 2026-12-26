module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ6.Stress

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters Finset
namespace Pure3DLJ6
noncomputable section

structure Low (X : Config 6) : Prop where
  free : CollisionFree X
  budget : ∑ p ∈ unorderedPairs 6, loss (q X p) ≤ 286/125

structure Ordered (X : Config 6) : Prop where
  first : ∀ p ∈ unorderedPairs 6, q X p ≤ q X (0,1)
  second : ∀ p ∈ unorderedPairs 6, 2 ≤ p.1 → q X p ≤ q X (2,3)

def move (a b i j : Fin 6) : Equiv.Perm (Fin 6) :=
  let τ := Equiv.swap a i
  (Equiv.swap b (τ.symm j)).trans τ

theorem move_pair (a b i j : Fin 6) (hab : a ≠ b) (hij : i ≠ j) :
    move a b i j a = i ∧ move a b i j b = j := by
  let τ := Equiv.swap a i
  have hj : τ.symm j ≠ a := by
    rw [Ne, Equiv.symm_apply_eq]
    simpa [τ] using hij.symm
  constructor
  · change τ (Equiv.swap b (τ.symm j) a) = i
    rw [Equiv.swap_apply_of_ne_of_ne hab hj.symm]
    simp [τ]
  · simp [move]

theorem order_axes (X : Config 6) :
    ∃ σ : Equiv.Perm (Fin 6), Ordered (X ∘ σ) := by
  obtain ⟨⟨i,j⟩,hij,h1⟩ := exists_max_image (unorderedPairs 6) (q X) ⟨(0,1),by decide⟩
  let τ := move 0 1 i j
  have hτ : τ 0 = i ∧ τ 1 = j := move_pair _ _ _ _ (by decide) (mem_filter.mp hij).2.ne
  let S := (unorderedPairs 6).filter (fun p => 2 ≤ p.1)
  obtain ⟨⟨k,l⟩,hkl,h2⟩ := exists_max_image S (q (X ∘ τ)) ⟨(2,3),by decide⟩
  let ρ := move 2 3 k l
  have hk : 2 ≤ k := (mem_filter.mp hkl).2
  have hl : k < l := (mem_filter.mp (mem_filter.mp hkl).1).2
  have hρ : ρ 2 = k ∧ ρ 3 = l := move_pair _ _ _ _ (by decide) hl.ne
  have hfix : ρ 0 = 0 ∧ ρ 1 = 1 := by
    exact (by decide : ∀ i j : Fin 6, 2 ≤ i → i < j →
      move 2 3 i j 0 = 0 ∧ move 2 3 i j 1 = 1) k l hk hl
  have htail (i : Fin 6) (hi : 2 ≤ i) : 2 ≤ ρ i := by
    have hn := ρ.injective.ne (show i ≠ 0 by omega)
    have hm := ρ.injective.ne (show i ≠ 1 by omega)
    rw [hfix.1] at hn
    rw [hfix.2] at hm
    omega
  refine ⟨ρ.trans τ,?_,?_⟩
  · rintro ⟨a,b⟩ hp
    have hn := τ.injective.ne (ρ.injective.ne (show a ≠ b from (mem_filter.mp hp).2.ne))
    change sqDist X (τ (ρ a)) (τ (ρ b)) ≤ sqDist X (τ (ρ 0)) (τ (ρ 1))
    rw [hfix.1,hfix.2,hτ.1,hτ.2]
    rcases lt_or_gt_of_ne hn with h|h
    · exact h1 (_,_) (mem_filter.mpr ⟨mem_univ _,h⟩)
    · rw [sq_symm]; exact h1 (_,_) (mem_filter.mpr ⟨mem_univ _,h⟩)
  · rintro ⟨a,b⟩ hp ha
    have hab : a < b := (mem_filter.mp hp).2
    change sqDist (X ∘ τ) (ρ a) (ρ b) ≤ sqDist (X ∘ τ) (ρ 2) (ρ 3)
    rw [hρ.1,hρ.2]
    rcases lt_or_gt_of_ne (ρ.injective.ne hab.ne) with h|h
    · exact h2 (_,_) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,htail _ ha⟩)
    · rw [sq_symm]
      exact h2 (_,_) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,htail _ (ha.trans hab.le)⟩)

variable {X : Config 6}

theorem Low.pos (h : Low X) {p : Pair} (hp : p ∈ unorderedPairs 6) : 0 < q X p :=
  h.free _ _ (mem_filter.mp hp).2.ne

def omitPoint (X : Config 6) (i : Fin 6) : Config 5 := X ∘ i.succAbove

theorem Low.omit (h : Low X) (i : Fin 6) : CollisionFree (omitPoint X i) :=
  fun _ _ hn => h.free _ _ ((Fin.strictMono_succAbove i).injective.ne hn)

def star (i : Fin 6) := (unorderedPairs 6).filter fun p => p.1 = i ∨ p.2 = i

theorem Low.split (h : Low X) (i : Fin 6) :
    (∑ p ∈ star i, loss (q X p)) +
      (∑ p ∈ unorderedPairs 5, loss (Pure3DSubclusters.q (omitPoint X i) p)) ≤ 286/125 := by
  let f : Pure3DSubclusters.Pair ↪ Pair :=
    ⟨fun p => (i.succAbove p.1, i.succAbove p.2), fun _ _ e => Prod.ext
      ((Fin.strictMono_succAbove i).injective (congrArg Prod.fst e))
      ((Fin.strictMono_succAbove i).injective (congrArg Prod.snd e))⟩
  let S := (unorderedPairs 5).map f
  have hn : Disjoint (star i) S := by
    apply disjoint_left.mpr
    intro p hp h'
    obtain ⟨r,_,rfl⟩ := mem_map.mp h'
    exact (mem_filter.mp hp).2.elim (i.succAbove_ne r.1) (i.succAbove_ne r.2)
  have hs : star i ∪ S ⊆ unorderedPairs 6 := by
    intro p hp
    rcases mem_union.mp hp with hm|hm
    · exact (mem_filter.mp hm).1
    obtain ⟨r,hr,rfl⟩ := mem_map.mp hm
    exact mem_filter.mpr ⟨mem_univ _,Fin.strictMono_succAbove i (mem_filter.mp hr).2⟩
  have hh := (sum_le_sum_of_subset_of_nonneg (f := fun p => loss (q X p)) hs
    (fun _ _ _ => sq_nonneg _)).trans h.budget
  rw [sum_union hn, sum_map] at hh
  exact hh

theorem Low.adjacent (h : Low X) {p r : Pair} (i : Fin 6)
    (hp : p ∈ star i) (hr : r ∈ star i) (hn : p ≠ r) :
    loss (q X p) + loss (q X r) ≤ 174/125 := by
  have hs : ({p,r} : Finset Pair) ⊆ star i := insert_subset hp (singleton_subset_iff.mpr hr)
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun p => loss (q X p)) hs
    (fun _ _ _ => sq_nonneg _)
  rw [sum_pair hn] at hh
  have he := h.split i
  rw [loss_sum] at he
  linarith only [hh,he,lj3d_n5_energy_lower_bound _ (h.omit i)]

end
end Pure3DLJ6
