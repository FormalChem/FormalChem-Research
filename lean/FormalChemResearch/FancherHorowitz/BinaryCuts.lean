module

public import FormalChemResearch.FancherHorowitz.Shift
public import FormalChemResearch.FancherHorowitz.Circulation

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Chemlib.Foundations.MatrixTree
open scoped Classical

variable {V E : Type} (G : Graph V E) [Fintype E] [Fintype V]

def factors (F : V → Finset E) (d : E → ℝ) (r : V) := cost d (F r)

def energy (q : E → ℝ) (v : V → ℝ) (d : E → ℝ) (F : V → Finset E) :=
  q ⬝ᵥ gap G v d (factors F d)

omit [Fintype V] in
private theorem shift_identity (q : E → ℝ) (v : V → ℝ) (d : E → ℝ)
    (F : V → Finset E) (C : Set V) (t : ℝ)
    (he : ∀ r, cost (exitCost G C) (F r) = floorCost C r) :
    energy G q v d F = energy G q v (d - t • exitCost G C) F + t * delta G q v C := by
  have h (r : V) : factors F (d - t • exitCost G C) r =
      factors F d r - t * floorCost C r := by
    rw [← he r]
    simp [factors, cost, sum_sub_distrib, mul_sum]
  unfold energy delta
  simp only [dotProduct, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [gap, h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Induct on the number of nonzero edges. The optimizer is selected only after
the induction, so no tie-breaking assumption enters the exit argument. -/
theorem sink_optimizer (hs : Strong G) (q : E → ℝ) (v : V → ℝ)
    (P : (E → ℝ) → Prop)
    (base : ∀ d, P d → 0 ≤ q ⬝ᵥ (fun e => dropAcross G v e * d e))
    (step : ∀ d, P d → ∀ C : Set V, C.Nonempty → (∃ r, r ∉ C) →
      (∀ e ∈ zeros d, G.tail e ∈ C → G.head e ∈ C) →
      ∃ t : ℝ, 0 ≤ t * delta G q v C ∧ P (d - t • exitCost G C) ∧
        zeros d ⊂ zeros (d - t • exitCost G C)) (d : E → ℝ) (hd : P d) :
    ∃ w : E → ℝ, (∀ e, 0 ≤ w e) ∧ (∀ e ∈ zeros d, w e = 0) ∧
      ∀ F : V → Finset E, (∀ r, Optimal G w r (F r)) → 0 ≤ energy G q v d F := by
  by_cases h : ∀ r, Drains G r (zeros d)
  · let w (e : E) : ℝ := |d e|
    have hn (e : E) : 0 ≤ w e := abs_nonneg _
    have hz (e : E) (he : e ∈ zeros d) : w e = 0 := by simp [w, (mem_filter.mp he).2]
    refine ⟨w, hn, hz, fun F hf => ?_⟩
    have hf0 (r : V) : factors F d r = 0 := by
      obtain ⟨U, hu, ht⟩ := prune G (h r)
      have le := (hf r).2 U ht
      have eq : cost w U = 0 := sum_eq_zero fun e he => hz e (hu he)
      apply sum_eq_zero
      intro e he
      exact abs_eq_zero.mp (le_antisymm
        ((single_le_sum (f := w) (fun i _ => hn i) he).trans (le.trans eq.le)) (hn e))
    simpa only [energy, dotProduct, gap, hf0, zero_add] using base d hd
  obtain ⟨C, hc, hr, hi, hz⟩ := sink G _ h
  obtain ⟨t, ht, hd', hlt⟩ := step d hd C hc hr hz
  obtain ⟨w, hw, hwz, ih⟩ := sink_optimizer hs q v P base step _ hd'
  refine ⟨w + exitCost G C, fun e => add_nonneg (hw e) ?_, ?_, fun F hf => ?_⟩
  · unfold exitCost
    split <;> norm_num
  · intro e he
    have hn : ¬(G.tail e ∈ C ∧ G.head e ∉ C) := fun a => a.2 (hz e he a.1)
    simp [exitCost, hn, hwz e (hlt.1 he)]
  · have hp (r : V) := penalty G hs hc hi hw (fun e he => hwz e (hlt.1 he)) (hf r)
    rw [shift_identity G q v d F C t (fun r => (hp r).2)]
    exact add_nonneg (ih F fun r => (hp r).1) ht
termination_by Fintype.card E - (zeros d).card
decreasing_by
  have := card_lt_card hlt
  have := card_le_univ (zeros (d - t • exitCost G C))
  omega

theorem signed_optimizer (hs : Strong G) (q : E → ℝ) (hq : Circulation G q)
    (v : V → ℝ) (hv : ∀ a, v a = 0 ∨ v a = 1) (d : E → ℝ) (hd : Signed G v d) :
    ∃ w : E → ℝ, (∀ e, 0 ≤ w e) ∧ (∀ e ∈ zeros d, w e = 0) ∧
      ∀ F : V → Finset E, (∀ r, Optimal G w r (F r)) → 0 ≤ energy G q v d F := by
  apply sink_optimizer G hs q v (Signed G v) _ (choose_shift G hs q hq v hv) d hd
  intro d hd
  apply sum_nonneg
  intro e _
  apply mul_nonneg (hq.1 e)
  simp only [dropAcross]
  rcases hv (G.tail e) with ht | ht
  · apply mul_nonneg_of_nonpos_of_nonpos _ ((hd e).2 ht)
    rcases hv (G.head e) with hh | hh <;> norm_num [ht, hh]
  · apply mul_nonneg _ ((hd e).1 ht)
    rcases hv (G.head e) with hh | hh <;> norm_num [ht, hh]

omit [Fintype E] in
theorem row_cost (hl : ∀ e, G.tail e ≠ G.head e) {T : Finset E} {r : V}
    (ht : Tree G r T) (b : V → ℝ) :
    cost (b ∘ G.tail) T = ∑ a, b a - b r := by
  have row (a : V) : ∑ e ∈ T, (if G.tail e = a then b a else 0) =
      if r = a then 0 else b a := by
    have hi : Inside G {a} ∅ := by
      intro B h hn hne
      exact (hne (Set.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨hn, fun _ hx => h hx⟩)).elim
    obtain ⟨U, hu, hs, hr, ho⟩ := repair G ht.1 hi
    have sub := ht.2 U (fun e he => (hs e he).resolve_right (notMem_empty _)) hu.1
    have out (e : E) (he : G.tail e = a) : G.head e ∉ ({a} : Set V) :=
      fun h => hl e (he.trans (Eq.symm h))
    split
    · rename_i h
      exact sum_eq_zero fun e he => ite_eq_right fun hh => hr e (sub he) hh (out e hh) h
    · rename_i h
      obtain ⟨e, he, ha, hb⟩ := ht.1 {a} (Set.singleton_nonempty _) h
      rw [sum_eq_single_of_mem e he]
      · exact ite_eq_left ha
      · exact fun f hf hn => ite_eq_right fun hh =>
          hn (ho f (sub hf) hh (out f hh) e (sub he) ha hb)
  calc
    _ = ∑ e ∈ T, ∑ a, if G.tail e = a then b a else 0 := by simp [cost]
    _ = _ := by
      rw [sum_comm]
      simp_rw [row]
      rw [← sum_erase_eq_sub (mem_univ r)]
      rw [← add_zero (∑ a ∈ univ.erase r, b a), ← sum_erase_add _ _ (mem_univ r)]
      congr 1
      · exact sum_congr rfl fun a ha => ite_eq_right (mem_erase.mp ha).1.symm
      · simp

theorem translate (hl : ∀ e, G.tail e ≠ G.head e) (q : E → ℝ) (hq : Circulation G q)
    (v b : V → ℝ) (d : E → ℝ) (F : Family G) :
    energy G q v (d - b ∘ G.tail) F.val = energy G q v d F.val := by
  have he (a : V) : factors F.val (d - b ∘ G.tail) a =
      factors F.val d a - (∑ i, b i - b a) := by
    rw [← row_cost G hl (F.property.1 a)]
    simp only [factors, cost, Pi.sub_apply, sum_sub_distrib]
  have eq : energy G q v (d - b ∘ G.tail) F.val =
      energy G q v d F.val - (∑ i, b i) * (q ⬝ᵥ dropAcross G v) := by
    unfold energy
    rw [dotProduct, dotProduct, dotProduct, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    simp only [gap, he, Pi.sub_apply, Function.comp_apply]
    ring
  rw [eq, hq.2, mul_zero, sub_zero]

theorem binary_cuts [Nonempty V] (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (v : V → ℝ) (hv : ∀ a, v a = 0 ∨ v a = 1) (d : E → ℝ) :
    Mixed G (fun F : Family G => gap G v d (factors F.val d)) := by
  apply (reverse_minimax G hs _).mp
  intro q hq
  have row (a : V) : ∃ b : ℝ, ∀ e, G.tail e = a →
      (v a = 1 → b ≤ d e) ∧ (v a = 0 → d e ≤ b) := by
    let R := univ.filter fun e => G.tail e = a
    by_cases h : R.Nonempty
    · rcases hv a with he | he
      · obtain ⟨e, _, hm⟩ := exists_max_image R d h
        exact ⟨d e, fun f hf => ⟨by simp [he], fun _ => hm _ (mem_filter.mpr ⟨mem_univ _, hf⟩)⟩⟩
      obtain ⟨e, _, hm⟩ := exists_min_image R d h
      exact ⟨d e, fun f hf => ⟨fun _ => hm _ (mem_filter.mpr ⟨mem_univ _, hf⟩), by simp [he]⟩⟩
    exact ⟨0, fun e he => (h ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩⟩).elim⟩
  choose b hb using row
  have hd : Signed G v (d - b ∘ G.tail) := fun e =>
    ⟨fun h => sub_nonneg.mpr ((hb _ e rfl).1 h), fun h => sub_nonpos.mpr ((hb _ e rfl).2 h)⟩
  obtain ⟨w, _, _, h⟩ := signed_optimizer G hs q hq v hv _ hd
  obtain ⟨F, hf⟩ := unique_optimum G hs w
  exact ⟨F, (h F.val hf).trans_eq (translate G hl q hq v b d F)⟩

end FormalChemResearch.FancherHorowitz
