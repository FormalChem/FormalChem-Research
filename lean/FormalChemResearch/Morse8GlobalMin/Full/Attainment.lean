module

public import FormalChemResearch.Morse8GlobalMin.Full.Shell

@[expose] public section


/-! Attainment requires no induction bounds. Compress coordinate gaps while
preserving every coordinate difference smaller than one. A shortened
pair still has distance at least one, where the potential is increasing. -/

namespace Morse8
open GeneralSoundnessKernel MorseSeparationAndTransition GeneralRigidityUniqueness

section
variable {n : ℕ}

private noncomputable def below (x : Fin n → ℝ) (i : Fin n) := Finset.univ.filter fun j => x j < x i

private theorem compress_axis (x : Fin n → ℝ) :
    ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ n) ∧
    ∀ i j, x i ≤ x j → min 1 (x j - x i) ≤ y j - y i ∧ y j - y i ≤ x j - x i := by
  let r (i : Fin n) : ℝ := (below x i).card
  have H (j : Fin n) : ∃ k, x k ≤ x j ∧ ∀ l, x l ≤ x j → r k - x k ≤ r l - x l := by
    obtain ⟨k,hk,h⟩ := Finset.exists_min_image (Finset.univ.filter fun k => x k ≤ x j)
      (fun k => r k - x k) ⟨j,by simp⟩
    exact ⟨k,(Finset.mem_filter.mp hk).2,fun l hl => h _ (by simp [hl])⟩
  choose k hk hmin using H
  refine ⟨fun j => x j + (r (k j)-x (k j)), ?_, ?_⟩
  · intro j
    have hl : 0 ≤ r (k j) := Nat.cast_nonneg _
    have hu : r j ≤ n := by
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

theorem compact_cluster (X : Config 3 n) : ∃ Y : Config 3 n,
    Y ∈ Set.Icc (fun _ _ => 0) (fun _ _ => (n:ℝ)) ∧ morseEnergy 3 3 n Y ≤ morseEnergy 3 3 n X := by
  choose y hy hc using fun a : Fin 3 => compress_axis (fun i => X i a)
  let Y : Config 3 n := fun i a => y a i
  refine ⟨Y, ⟨fun i a => (hy a i).1,fun i a => (hy a i).2⟩, ?_⟩
  have hcoord (i j : Fin n) (a : Fin 3) :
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
  unfold morseEnergy energy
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

theorem cluster_minimum (n : ℕ) : ∃ X : Config 3 n,
    ∀ Y : Config 3 n, morseEnergy 3 3 n X ≤ morseEnergy 3 3 n Y := by
  let S : Set (Config 3 n) := Set.Icc (fun _ _ => 0) (fun _ _ => (n:ℝ))
  have hc : Continuous (morseEnergy 3 3 n) := by
    unfold morseEnergy energy GeneralSoundnessKernel.pairEnergy morsePair morseU sqDist
    fun_prop
  have hn : S.Nonempty := ⟨fun _ _ => 0, le_rfl, fun _ _ => Nat.cast_nonneg _⟩
  obtain ⟨X,_,hx⟩ := (show IsCompact S from isCompact_Icc).exists_isMinOn hn hc.continuousOn
  refine ⟨X,fun Z => ?_⟩
  obtain ⟨Y,hy,hle⟩ := compact_cluster Z
  exact (hx hy).trans hle

end

theorem compact_representative (X : Shape) : ∃ Y : Shape,
    Y ∈ Set.Icc (fun _ _ => 0) (fun _ _ => 8) ∧ E Y ≤ E X := by
  simpa only [Nat.cast_ofNat] using compact_cluster X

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
  obtain ⟨X,hg⟩ := cluster_minimum 8
  exact ⟨X,collision_free X ((hg Y_D2d_3).trans (by
    linarith only [morse8_rho3_D2d_upper_bound])),fun Z _ => hg Z⟩

theorem cluster_differentiable {n : ℕ} (X : Points 3 n) (h : CollisionFree X) : DifferentiableAt ℝ (morseEnergy 3 3 n) X := by
  unfold morseEnergy energy
  apply DifferentiableAt.fun_sum
  intro p hp
  have hq : DifferentiableAt ℝ (fun Z : Config 3 n => sqDist Z p.1 p.2) X := by
    unfold sqDist
    fun_prop
  have hr := hq.sqrt (ne_of_gt (h _ _ (ne_of_lt (Finset.mem_filter.mp hp).2)))
  unfold GeneralSoundnessKernel.pairEnergy morsePair morseU
  fun_prop

theorem differentiable (X : Points 3 8) (h : CollisionFree X) : DifferentiableAt ℝ E X :=
  cluster_differentiable X h

theorem cluster_invariant (n : ℕ) : SymmetryInvariant (morseEnergy 3 3 n) := by
  have he : morseEnergy 3 3 n = GeneralRigidityUniqueness.pairEnergy (d := 3) (N := n)
      (fun q => morsePair 3 (Real.sqrt q)) := by
    funext X
    let f (i j : Fin n) := morsePair 3 (Real.sqrt (sqDist X i j))
    have hsymm (i j : Fin n) : f i j = f j i := by
      have heq : sqDist X i j = sqDist X j i := Finset.sum_congr rfl (fun _ _ => sub_sq_comm _ _)
      simp [f,heq]
    have hs (i j : Fin n) : (if i = j then (0:ℝ) else f i j) =
        (if i < j then f i j else 0) + (if j < i then f j i else 0) := by
      rcases lt_trichotomy i j with h | h | h
      · simp [h,not_lt_of_ge h.le,h.ne]
      · simp [h]
      · simp [h,not_lt_of_ge h.le,h.ne',hsymm i j]
    unfold morseEnergy energy unorderedPairs GeneralRigidityUniqueness.pairEnergy
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    change (∑ i, ∑ j, if i < j then f i j else 0) =
      (1/2:ℝ) * ∑ i, ∑ j, if i = j then 0 else f i j
    simp only [hs, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => if j < i then f j i else 0)]
    ring
  rw [he]
  exact pairEnergy_symmetryInvariant _

theorem invariant : SymmetryInvariant E := cluster_invariant 8

end Morse8
