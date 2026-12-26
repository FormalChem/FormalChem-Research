module

public import FormalChemResearch.Morse8GlobalMin.Full.Deletion

@[expose] public section


namespace Morse8
open GeneralSoundnessKernel MorseSeparationAndTransition

abbrev Vtx := Fin 8

section
variable {n : ℕ}

def others (i j : Fin n) := (Finset.univ.erase i).erase j

theorem others_card {i j : Fin n} (h : i ≠ j) : (others i j).card = n-2 := by
  rw [others,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp [Nat.sub_sub]

theorem dist_eq (X : Config 3 n) (i j : Fin n) : morseDistance X i j = morseDistance X j i := by
  unfold morseDistance sqDist
  congr 1
  exact Finset.sum_congr rfl fun _ _ => sub_sq_comm _ _

theorem dist_sq (X : Config 3 n) (i j : Fin n) : morseDistance X i j ^ 2 = sqDist X i j :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem dist_triangle (X : Config 3 n) (i j k : Fin n) :
    morseDistance X i k ≤ morseDistance X i j + morseDistance X j k := by
  let u := fun a => X i a-X j a
  let v := fun a => X j a-X k a
  have he : sqDist X i k = sqDist X i j + sqDist X j k + 2*∑ a, u a*v a := by
    simp only [sqDist,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by dsimp [u,v]; ring
  have hc : (∑ a, u a*v a)^2 ≤ sqDist X i j * sqDist X j k :=
    Finset.sum_mul_sq_le_sq_mul_sq _ u v
  rw [← dist_sq,← dist_sq,← mul_pow] at hc
  have hm : ∑ a, u a*v a ≤ morseDistance X i j * morseDistance X j k :=
    le_of_sq_le_sq hc (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_⟩
  nlinarith only [he,hm,dist_sq X i j,dist_sq X j k]

noncomputable def kept (f : Fin n → Fin n → ℝ) (s : Finset (Fin n)) :=
  ∑ p ∈ retainedPairs s, f p.1 p.2

private theorem remove_vertex (f : Fin n → Fin n → ℝ) (hs : ∀ a b, f a b = f b a)
    (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
    kept f s = kept f (insert i s) + ∑ j ∈ sᶜ.erase i, f i j := by
  classical
  let P := fun e : Fin n × Fin n => e.1 ≠ i ∧ e.2 ≠ i
  have he : (retainedPairs s).filter P = retainedPairs (insert i s) := by
    ext e
    simp only [P,retainedPairs,Finset.mem_filter,Finset.mem_insert,not_or]
    tauto
  unfold kept
  rw [← Finset.sum_filter_add_sum_filter_not (retainedPairs s) P,he]
  congr 1
  symm
  let edge (j : Fin n) := if i < j then (i,j) else (j,i)
  let other (p : Fin n × Fin n) := if p.1 = i then p.2 else p.1
  have hmem (p : Fin n × Fin n) : p ∈ (retainedPairs s).filter (fun e => ¬ P e) ↔
      (p.1 < p.2 ∧ p.1 ∉ s ∧ p.2 ∉ s) ∧ (p.1 = i ∨ p.2 = i) := by
    simp [P,retainedPairs,unorderedPairs]
    tauto
  refine Finset.sum_bij' (fun j _ => edge j) (fun p _ => other p) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hj
    have hk := Finset.mem_compl.mp hm
    rcases lt_or_gt_of_ne hn with h|h
    · simp [edge,not_lt_of_gt h,hmem,h,hi,hk]
    · simp [edge,hmem,h,hi,hk]
  · intro p hp
    rcases (hmem p).mp hp with ⟨⟨hlt,h₁,h₂⟩,h|h⟩
    · simp [other,h,ne_of_gt (show i < p.2 from h ▸ hlt),h₂]
    · have hn : p.1 ≠ i := ne_of_lt (h ▸ hlt)
      simp [other,hn,h₁]
  · intro j hj
    have hn := Finset.ne_of_mem_erase hj
    by_cases h : i < j <;> simp [edge,other,h,hn]
  · rintro ⟨a,b⟩ hp
    rcases (hmem (a,b)).mp hp with ⟨⟨hlt,_,_⟩,h|h⟩
    · change a = i at h
      subst a
      simp [edge,other,hlt]
    · change b = i at h
      subst b
      change a < i at hlt
      simp [edge,other,not_lt_of_gt hlt,ne_of_lt hlt]
  · intro j _
    by_cases h : i < j <;> simp [edge,h,hs i j]

theorem split_retained (f : Fin n → Fin n → ℝ) (hs : ∀ a b, f a b = f b a)
    {i j : Fin n} (hij : i ≠ j) :
    kept f {j} = kept f {i,j} + ∑ k ∈ others i j, f i k := by
  have he : ({j} : Finset (Fin n))ᶜ.erase i = others i j := by
    ext k
    simp [others,and_comm]
  rw [remove_vertex f hs {j} i (by simpa),he]

theorem split_all (f : Fin n → Fin n → ℝ) (hs : ∀ a b, f a b = f b a)
    {i j : Fin n} (hij : i ≠ j) :
    (∑ p ∈ unorderedPairs n, f p.1 p.2) =
    kept f {i,j} + f i j + ∑ k ∈ others i j, (f i k + f j k) := by
  have h := remove_vertex f hs ∅ j (by simp)
  have he : retainedPairs (∅ : Finset (Fin n)) = unorderedPairs n := by
    ext p; simp [retainedPairs]
  have h' : kept f ∅ = ∑ p ∈ unorderedPairs n, f p.1 p.2 := by rw [kept,he]
  rw [h',Finset.compl_empty,Finset.insert_empty,split_retained f hs hij,
    ← Finset.sum_erase_add _ (f j) (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩),
    Finset.erase_right_comm,hs j i] at h
  rw [h,others,Finset.sum_add_distrib]
  ring

end

def SevenFloor : Prop := ∀ (X : Shape), CollisionFree X → ∀ i,
  (-4388240251:ℝ)/250000000 ≤ retainedEnergy (morsePair 3) X {i}

theorem SmallerClusters.seven (h : SmallerClusters) : SevenFloor := by
  intro X hf i
  simpa [retainedFloor] using h X {i} hf (by simp) (by simp)

end Morse8
