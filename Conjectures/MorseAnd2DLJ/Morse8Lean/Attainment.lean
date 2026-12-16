import Conjectures.MorseAnd2DLJ.Morse8Lean.Shell

/-! Attainment requires no induction bounds. Compress coordinate gaps while
preserving every coordinate difference smaller than one. A shortened
pair still has distance at least one, where the potential is increasing. -/

namespace Morse8
open GeneralSoundnessKernel MorseSeparationAndTransition GeneralRigidityUniqueness

private noncomputable def below (x : Fin 8 → ℝ) (i : Fin 8) := Finset.univ.filter fun j => x j < x i

private theorem compress_axis (x : Fin 8 → ℝ) :
    ∃ y : Fin 8 → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 8) ∧
    ∀ i j, x i ≤ x j → min 1 (x j - x i) ≤ y j - y i ∧ y j - y i ≤ x j - x i := by
  let r (i : Fin 8) : ℝ := (below x i).card
  have H (j : Fin 8) : ∃ k, x k ≤ x j ∧ ∀ l, x l ≤ x j → r k - x k ≤ r l - x l := by
    obtain ⟨k,hk,h⟩ := Finset.exists_min_image (Finset.univ.filter fun k => x k ≤ x j)
      (fun k => r k - x k) ⟨j,by simp⟩
    exact ⟨k,(Finset.mem_filter.mp hk).2,fun l hl => h _ (by simp [hl])⟩
  choose k hk hmin using H
  refine ⟨fun j => x j + (r (k j)-x (k j)), ?_, ?_⟩
  · intro j
    have hl : 0 ≤ r (k j) := Nat.cast_nonneg _
    have hu : r j ≤ 8 := by
      have ha := Finset.card_le_univ (below x j)
      rw [Fintype.card_fin] at ha
      unfold r
      exact_mod_cast ha
    constructor <;> linarith [hk j,hmin j j le_rfl]
  · intro i j hij
    constructor
    · by_cases h : x (k j) ≤ x i
      · linarith [hmin i (k j) h, min_le_right 1 (x j - x i)]
      · have hlt : below x i ⊂ below x (k j) := by
          have hsub : below x i ⊆ below x (k j) := by
            intro t ht
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_trans (Finset.mem_filter.mp ht).2
              (lt_of_not_ge h)⟩
          exact (Finset.ssubset_iff_of_subset hsub).mpr ⟨i,by simp [below,lt_of_not_ge h],by simp [below]⟩
        have hc : r i + 1 ≤ r (k j) := by
          unfold r
          exact_mod_cast Nat.succ_le_of_lt (Finset.card_lt_card hlt)
        linarith [min_le_left 1 (x j - x i),hmin i i le_rfl,hk j]
    · linarith [hmin j (k i) ((hk i).trans hij)]

theorem compact_representative (X : Shape) : ∃ Y : Shape,
    Y ∈ Set.Icc (fun _ _ => 0) (fun _ _ => 8) ∧ E Y ≤ E X := by
  choose y hy hc using fun a : Fin 3 => compress_axis (fun i => X i a)
  let Y : Shape := fun i a => y a i
  refine ⟨Y, ⟨fun i a => (hy a i).1,fun i a => (hy a i).2⟩, ?_⟩
  have hcoord (i j : Fin 8) (a : Fin 3) :
      (Y i a - Y j a)^2 ≤ (X i a - X j a)^2 ∧
      ((Y i a - Y j a)^2 = (X i a - X j a)^2 ∨ 1 ≤ (Y i a - Y j a)^2) := by
    have aux (s t : ℝ) (hs : 0 ≤ s) (h : min 1 s ≤ t ∧ t ≤ s) :
        t^2 ≤ s^2 ∧ (t^2 = s^2 ∨ 1 ≤ t^2) := by
      refine ⟨pow_le_pow_left₀ ((le_min zero_le_one hs).trans h.1) h.2 2, ?_⟩
      rcases min_le_iff.mp h.1 with h'|h'
      · right
        nlinarith
      · left
        rw [le_antisymm h.2 h']
    rcases le_total (X j a) (X i a) with h | h
    · exact aux _ _ (sub_nonneg.mpr h) (hc a j i h)
    · rw [sub_sq_comm (Y i a),sub_sq_comm (X i a)]
      exact aux _ _ (sub_nonneg.mpr h) (hc a i j h)
  unfold E morseEnergy energy
  apply Finset.sum_le_sum
  rintro ⟨i,j⟩ _
  change morsePair 3 (Real.sqrt (sqDist Y i j)) ≤ morsePair 3 (Real.sqrt (sqDist X i j))
  have hd : sqDist Y i j ≤ sqDist X i j := Finset.sum_le_sum fun a _ => (hcoord i j a).1
  by_cases he : ∀ a, (Y i a - Y j a)^2 = (X i a - X j a)^2
  · rw [show sqDist Y i j = sqDist X i j from Finset.sum_congr rfl (fun a _ => he a)]
  · push Not at he
    obtain ⟨a,ha⟩ := he
    have hr : 1 ≤ Real.sqrt (sqDist Y i j) := by
      apply Real.le_sqrt_of_sq_le
      rw [one_pow]
      exact ((hcoord i j a).2.resolve_left ha).trans
        (Finset.single_le_sum (f := fun b => (Y i b - Y j b)^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
    exact (morsePair_strictMonoOn (by norm_num : (0:ℝ) < 3)).monotoneOn
      hr (hr.trans (Real.sqrt_le_sqrt hd)) (Real.sqrt_le_sqrt hd)

theorem collision_free (X : Shape) (h : E X ≤ -22) : CollisionFree X := by
  have hp (p : Pair) (hm : p ∈ unorderedPairs 8) : 0 < sqDist X p.1 p.2 := by
    by_contra! hn
    have hz := le_antisymm hn (show 0 ≤ sqDist X p.1 p.2 from Finset.sum_nonneg fun _ _ => sq_nonneg _)
    let f := GeneralSoundnessKernel.pairEnergy (morsePair 3) X
    have hl : 8 ≤ f p := by
      unfold f GeneralSoundnessKernel.pairEnergy morsePair morseU
      rw [hz,Real.sqrt_zero,sub_zero,mul_one]
      nlinarith [Real.add_one_le_exp 3]
    have hc : ((unorderedPairs 8).erase p).card = 27 := by
      have hc' := Finset.card_erase_add_one hm
      rw [unordered_pairs_card,show Nat.choose 8 2 = 28 by decide] at hc'
      omega
    have hr : (-27:ℝ) ≤ ∑ q ∈ (unorderedPairs 8).erase p, f q := by
      simpa [hc] using Finset.sum_le_sum (s := (unorderedPairs 8).erase p)
        (f := fun _ => (-1:ℝ)) (g := f) (fun _ _ => morsePair_ge_neg_one _ _)
    change (∑ q ∈ unorderedPairs 8, f q) ≤ -22 at h
    rw [← Finset.sum_erase_add _ _ hm] at h
    linarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hp (i,j) (by simp [unorderedPairs,hlt])
  · have he : sqDist X i j = sqDist X j i :=
      Finset.sum_congr rfl (fun _ _ => sub_sq_comm _ _)
    rw [he]
    exact hp (j,i) (by simp [unorderedPairs,hgt])

theorem attained : ∃ X, GlobalMinimizer E X := by
  let S : Set Shape := Set.Icc (fun _ _ => 0) (fun _ _ => 8)
  have hc : Continuous E := by
    unfold E morseEnergy energy GeneralSoundnessKernel.pairEnergy morsePair morseU sqDist
    fun_prop
  have hn : S.Nonempty := ⟨fun _ _ => 0, le_rfl, fun _ _ => by norm_num⟩
  obtain ⟨X,_,hx⟩ := (show IsCompact S from isCompact_Icc).exists_isMinOn hn hc.continuousOn
  have hg (Z : Shape) : E X ≤ E Z := by
    obtain ⟨Y,hy,hle⟩ := compact_representative Z
    exact (hx hy).trans hle
  exact ⟨X,collision_free X ((hg Y_D2d_3).trans (by
    linarith only [morse8_rho3_D2d_upper_bound])),fun Z _ => hg Z⟩

theorem differentiable (X : Points 3 8) (h : CollisionFree X) : DifferentiableAt ℝ E X := by
  unfold E morseEnergy energy
  apply DifferentiableAt.fun_sum
  intro p hp
  have hq : DifferentiableAt ℝ (fun Z : Shape => sqDist Z p.1 p.2) X := by
    unfold sqDist
    fun_prop
  have hr := hq.sqrt (ne_of_gt (h _ _ (ne_of_lt (Finset.mem_filter.mp hp).2)))
  unfold GeneralSoundnessKernel.pairEnergy morsePair morseU
  fun_prop

theorem invariant : SymmetryInvariant E := by
  have he : E = GeneralRigidityUniqueness.pairEnergy (d := 3) (N := 8)
      (fun q => morsePair 3 (Real.sqrt q)) := by
    funext X
    let f (i j : Fin 8) := morsePair 3 (Real.sqrt (sqDist X i j))
    have hsymm (i j : Fin 8) : f i j = f j i := by
      have heq : sqDist X i j = sqDist X j i := Finset.sum_congr rfl (fun _ _ => sub_sq_comm _ _)
      simp [f,heq]
    have hs (i j : Fin 8) : (if i = j then (0:ℝ) else f i j) =
        (if i < j then f i j else 0) + (if j < i then f j i else 0) := by
      rcases lt_trichotomy i j with h | h | h
      · simp [h,not_lt_of_ge h.le,h.ne]
      · simp [h]
      · simp [h,not_lt_of_ge h.le,h.ne',hsymm i j]
    unfold E morseEnergy energy unorderedPairs GeneralRigidityUniqueness.pairEnergy
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    change (∑ i, ∑ j, if i < j then f i j else 0) =
      (1/2:ℝ) * ∑ i, ∑ j, if i = j then 0 else f i j
    simp only [hs, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => if j < i then f j i else 0)]
    ring
  rw [he]
  exact pairEnergy_symmetryInvariant _

end Morse8
