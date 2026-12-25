module

public import FormalChemResearch.FancherHorowitz.Cycles

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Matrix Chemlib.Foundations.MatrixTree
open scoped Classical

variable {V E : Type} (G : Graph V E) [Fintype E] [Fintype V]

def Aligned (v : V → ℝ) (d : E → ℝ) : Prop :=
  ∀ S, Cycle G S → ∀ e ∈ S, ∀ i ∈ S.image G.tail, 0 ≤ (v (G.tail e) - v i) * d e

omit [Fintype E] [Fintype V] in
theorem aligned_neg {v : V → ℝ} {d : E → ℝ} (h : Aligned G v d) :
    Aligned G (-v) (-d) := by
  intro S hs e he i hi
  simp only [Pi.neg_apply, neg_sub_neg, ← neg_sub (v (G.tail e)) (v i), neg_mul_neg]
  exact h S hs e he i hi

omit [Fintype V] in
theorem delta_neg (q : E → ℝ) (v : V → ℝ) (C : Set V) :
    delta G q (-v) C = -delta G q v C := by
  simp only [delta, dotProduct, ← sum_neg_distrib]
  apply sum_congr rfl
  intro e _
  simp only [gap, dropAcross, Pi.neg_apply]
  ring

private theorem positive_exits (q : E → ℝ) (hq : Circulation G q)
    (v : V → ℝ) (d : E → ℝ) (hd : Aligned G v d) (C : Set V)
    (hp : ∀ e, G.tail e ∈ C → G.head e ∉ C → 0 < d e) : 0 ≤ delta G q v C := by
  apply cycles_suffice G _ _ q hq
  intro S hs
  obtain ⟨a, ha, hm⟩ := exists_max_image (S.image G.tail) v (hs.nonempty.image _)
  let u (i : V) := floorCost C i * (v i - v a)
  conv_rhs => rw [← sub_zero (∑ e ∈ S, _), ← cycle_telescope G hs u, ← sum_sub_distrib]
  apply sum_nonneg
  intro e he
  have hh := hm (G.head e) (by rw [hs.same]; exact mem_image_of_mem _ he)
  by_cases ht : G.tail e ∈ C
  · by_cases hb : G.head e ∈ C
    · simp [gap, dropAcross, u, floorCost, exitCost, ht, hb]
    have hl := nonneg_of_mul_nonneg_left (hd S hs e he a ha) (hp e ht hb)
    simp [gap, dropAcross, u, floorCost, exitCost, ht, hb]
    linarith
  by_cases hb : G.head e ∈ C <;>
    simp [gap, dropAcross, u, floorCost, exitCost, ht, hb]
  linarith

omit [Fintype V] in
private theorem reduce_positive (v : V → ℝ) (d : E → ℝ) (hd : Aligned G v d)
    (C : Set V) (hz : ∀ e ∈ zeros d, G.tail e ∈ C → G.head e ∈ C)
    (hp : ∃ e, G.tail e ∈ C ∧ G.head e ∉ C ∧ 0 < d e) :
    ∃ t : ℝ, 0 < t ∧ Aligned G v (d - t • exitCost G C) ∧
      zeros d ⊂ zeros (d - t • exitCost G C) := by
  let L := univ.filter fun e => G.tail e ∈ C ∧ G.head e ∉ C ∧ 0 < d e
  obtain ⟨e, he⟩ := hp
  obtain ⟨f, hf, hm⟩ := exists_min_image L d ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  obtain ⟨ha, hb, ht⟩ := (mem_filter.mp hf).2
  refine ⟨d f, ht, ?_, ?_, ?_⟩
  · intro S hs i hi a hS
    have h := hd S hs i hi a hS
    by_cases h' : G.tail i ∈ C ∧ G.head i ∉ C
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, exitCost, ite_eq_left h', mul_one]
      rcases lt_trichotomy (d i) 0 with hn | hn | hn
      · have hle : v (G.tail i) - v a ≤ 0 := le_of_not_gt fun hgt =>
          (not_lt.mpr h) (mul_neg_of_pos_of_neg hgt hn)
        exact mul_nonneg_of_nonpos_of_nonpos hle (sub_nonpos.mpr (hn.trans ht).le)
      · exact (h'.2 (hz i (by simp [zeros, hn]) h'.1)).elim
      exact mul_nonneg (nonneg_of_mul_nonneg_left h hn)
        (sub_nonneg.mpr (hm i (mem_filter.mpr ⟨mem_univ _, h'.1, h'.2, hn⟩)))
    simpa [exitCost, h'] using h
  · intro i hi
    have h : ¬(G.tail i ∈ C ∧ G.head i ∉ C) := fun h => h.2 (hz i hi h.1)
    simp [zeros, exitCost, h, (mem_filter.mp hi).2]
  intro hn
  exact hb (hz f (hn (by simp [zeros, exitCost, ha, hb])) ha)

theorem aligned_shift (hs : Strong G) (q : E → ℝ) (hq : Circulation G q)
    (v : V → ℝ) (d : E → ℝ) (hd : Aligned G v d)
    (C : Set V) (hc : C.Nonempty) (hr : ∃ r, r ∉ C)
    (hz : ∀ e ∈ zeros d, G.tail e ∈ C → G.head e ∈ C) :
    ∃ t : ℝ, 0 ≤ t * delta G q v C ∧ Aligned G v (d - t • exitCost G C) ∧
      zeros d ⊂ zeros (d - t • exitCost G C) := by
  have he (e : E) (ha : G.tail e ∈ C) (hb : G.head e ∉ C) : d e ≠ 0 :=
    fun h => hb (hz e (by simp [zeros, h]) ha)
  have hz' (x : E → ℝ) : zeros (-x) = zeros x := by ext; simp [zeros]
  have neg (hn : ∃ e, G.tail e ∈ C ∧ G.head e ∉ C ∧ d e < 0)
      (hl : delta G q v C ≤ 0) :
      ∃ t : ℝ, 0 ≤ t * delta G q v C ∧ Aligned G v (d - t • exitCost G C) ∧
        zeros d ⊂ zeros (d - t • exitCost G C) := by
    obtain ⟨t, ht, ha, hb⟩ := reduce_positive G (-v) (-d) (aligned_neg G hd) C
      (by rw [hz']; exact hz) (by simpa using hn)
    refine ⟨-t, mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht.le) hl, ?_, ?_⟩
    · simpa [neg_smul, sub_eq_add_neg, add_comm] using aligned_neg G ha
    rw [hz', show -d - t • exitCost G C = -(d - -t • exitCost G C) by
      rw [neg_smul]; abel, hz'] at hb
    exact hb
  by_cases hp : ∃ e, G.tail e ∈ C ∧ G.head e ∉ C ∧ 0 < d e
  · by_cases hl : 0 ≤ delta G q v C
    · obtain ⟨t, ht, ha⟩ := reduce_positive G v d hd C hz hp
      exact ⟨t, mul_nonneg ht.le hl, ha⟩
    apply neg _ (le_of_not_ge hl)
    by_contra! hn
    exact hl (positive_exits G q hq v d hd C fun e a b =>
      lt_of_le_of_ne (hn e a b) (he e a b).symm)
  push Not at hp
  obtain ⟨r, hr⟩ := hr
  obtain ⟨e, _, ha, hb⟩ := drains_univ G hs r C hc hr
  have hn (f : E) (a : G.tail f ∈ C) (b : G.head f ∉ C) :=
    lt_of_le_of_ne (hp f a b) (he f a b)
  apply neg ⟨e, ha, hb, hn e ha hb⟩
  have hh := positive_exits G q hq (-v) (-d) (aligned_neg G hd) C
    (fun f a b => neg_pos.mpr (hn f a b))
  rwa [delta_neg, neg_nonneg] at hh

theorem multilevel [Nonempty V] (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (v b : V → ℝ) (d : E → ℝ) (hd : Aligned G v (d - b ∘ G.tail)) :
    Mixed G (fun F : Family G => gap G v d (factors F.val d)) := by
  apply (reverse_minimax G hs _).mp
  intro q hq
  have base (x : E → ℝ) (hx : Aligned G v x) :
      0 ≤ q ⬝ᵥ (fun e => dropAcross G v e * x e) := by
    apply cycles_suffice G _ _ q hq
    intro S hS
    exact sum_nonneg fun e he => hx S hS e he _ (by rw [hS.same]; exact mem_image_of_mem _ he)
  obtain ⟨w, _, _, h⟩ := sink_optimizer G hs q v (Aligned G v) base
    (aligned_shift G hs q hq v) _ hd
  obtain ⟨F, hf⟩ := unique_optimum G hs w
  exact ⟨F, (h F.val hf).trans_eq (translate G hl q hq v b d F)⟩

end FormalChemResearch.FancherHorowitz
