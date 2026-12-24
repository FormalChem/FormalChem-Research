import Conjectures.FancherHorowitz.BipartiteGate2.FiniteCover3.TightExit

/-!
For a tree family with the minimum number of exits from C, adding t to all
exit costs changes its energy by t times a scalar independent of the trees.
Two choices of telescoping potential control the sign of this scalar when
the exits all start on the same side of the bipartition.
-/

open Relation
namespace FancherHorowitz.BipartiteGate2.FiniteCover3
noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop} {S C : Finset (Fin N)}
    {q d : MatrixData N}

def slopeCost (S C : Finset (Fin N)) : MatrixData N :=
  fun e => (cutIndicator S e.1 - cutIndicator S e.2) * (floorAt C e.1 + exitArc C e)

def slope (S C : Finset (Fin N)) (q : MatrixData N) : ℝ :=
  ∑ e, q e * slopeCost S C e

theorem energy_shift (α : TreeFamily G)
    (ht : ∀ r, G_factor (exitArc C) α r = floorAt C r) (t : ℝ) :
    energy S d q α = energy S (d - t • exitArc C) q α + t * slope S C q := by
  have lin (r) : G_factor (d - t • exitArc C) α r =
      G_factor d α r - t * floorAt C r := by
    rw [← ht r]
    simp only [G_factor,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [energy,energy,slope,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [cost,lin,slopeCost,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

private theorem slope_nonpos (hq : Flow G q)
    (hn : ∀ x y, G x y → x ∈ C → y ∉ C → x ∉ S) : slope S C q ≤ 0 := by
  let p x := if x ∈ C then 0 else cutIndicator S x
  rw [← hq.telescopes p]
  apply Finset.sum_le_sum
  rintro ⟨x,y⟩ _
  by_cases he : G x y
  · apply mul_le_mul_of_nonneg_left _ (hq.nonneg _)
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
    · simp [p,slopeCost,floorAt,exitArc,hx,hy]
    · simp [p,slopeCost,floorAt,exitArc,hx,hy,cutIndicator,hn x y he hx hy]
    · by_cases hs : y ∈ S <;> simp [p,slopeCost,floorAt,exitArc,hx,hy,cutIndicator,hs]
    · simp [p,slopeCost,floorAt,exitArc,hx,hy]
  · simp [hq.supported x y he]

private theorem slope_nonneg (hq : Flow G q)
    (hn : ∀ x y, G x y → x ∈ C → y ∉ C → x ∈ S) : 0 ≤ slope S C q := by
  let p x := if x ∈ C then 0 else cutIndicator S x - 1
  rw [← hq.telescopes p]
  apply Finset.sum_le_sum
  rintro ⟨x,y⟩ _
  by_cases he : G x y
  · apply mul_le_mul_of_nonneg_left _ (hq.nonneg _)
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
    · simp [p,slopeCost,floorAt,exitArc,hx,hy]
    · simp [p,slopeCost,floorAt,exitArc,hx,hy,cutIndicator,hn x y he hx hy]
    · by_cases hs : y ∈ S <;> simp [p,slopeCost,floorAt,exitArc,hx,hy,cutIndicator,hs]
    · simp [p,slopeCost,floorAt,exitArc,hx,hy]
  · simp [hq.supported x y he]

def Signed (G : Fin N → Fin N → Prop) (S : Finset (Fin N)) (d : MatrixData N) : Prop :=
  ∀ x y, G x y → (x ∈ S → 0 ≤ d (x,y)) ∧ (x ∉ S → d (x,y) ≤ 0)

def ZeroGraph (G : Fin N → Fin N → Prop) (d : MatrixData N) (x y : Fin N) : Prop :=
  G x y ∧ d (x,y) = 0

theorem Sink.preserve (hc : Sink (ZeroGraph G d) C) (t : ℝ) (x y)
    (h : ZeroGraph G d x y) : ZeroGraph G (d - t • exitArc C) x y := by
  have hz : ¬ (x ∈ C ∧ y ∉ C) := fun he => he.2 (hc.closed x he.1 y h)
  exact ⟨h.1,by simp [exitArc,hz,h.2]⟩

/-- Move to an endpoint of the interval of sign-preserving shifts.
If both endpoints exist, use the sign of the slope to choose between them. -/
theorem choose_shift (hq : Flow G q) (hd : Signed G S d)
    (h : ∃ x ∈ C, ∃ y ∉ C, G x y) :
    ∃ t : ℝ, 0 ≤ t * slope S C q ∧ Signed G S (d - t • exitArc C) ∧
      ∃ x ∈ C, ∃ y ∉ C, ZeroGraph G (d - t • exitArc C) x y := by
  classical
  let E := Finset.univ.filter fun e : Fin N × Fin N => G e.1 e.2 ∧ e.1 ∈ C ∧ e.2 ∉ C
  let L := E.filter fun e => e.1 ∈ S
  let R := E.filter fun e => e.1 ∉ S
  have mem (x y) : (x,y) ∈ E ↔ G x y ∧ x ∈ C ∧ y ∉ C := by simp [E]
  have goal (e : Fin N × Fin N) (he : e ∈ E)
      (hl : ∀ f ∈ L, d e ≤ d f) (hr : ∀ f ∈ R, d f ≤ d e) :
      Signed G S (d - d e • exitArc C) ∧
        ∃ x ∈ C, ∃ y ∉ C, ZeroGraph G (d - d e • exitArc C) x y := by
    obtain ⟨hg,hx,hy⟩ := (mem e.1 e.2).mp he
    refine ⟨?_,e.1,hx,e.2,hy,hg,by simp [exitArc,hx,hy]⟩
    intro a b hab
    by_cases ho : a ∈ C ∧ b ∉ C
    · have hm := (mem a b).mpr ⟨hab,ho⟩
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,exitArc,ite_eq_left ho,mul_one]
      exact ⟨fun ha => sub_nonneg.mpr (hl _ (Finset.mem_filter.mpr ⟨hm,ha⟩)),
        fun ha => sub_nonpos.mpr (hr _ (Finset.mem_filter.mpr ⟨hm,ha⟩))⟩
    · simpa [exitArc,ho] using hd a b hab
  have side : (L.Nonempty ∧ 0 ≤ slope S C q) ∨ (R.Nonempty ∧ slope S C q ≤ 0) := by
    by_cases hL : L.Nonempty
    · rcases le_or_gt 0 (slope S C q) with hle|hlt
      · exact .inl ⟨hL,hle⟩
      refine .inr ⟨?_,hlt.le⟩
      by_contra hn
      exact hlt.not_ge (slope_nonneg hq (fun x y hg hx hy => by
        by_contra hs
        exact hn ⟨(x,y),Finset.mem_filter.mpr ⟨(mem x y).mpr ⟨hg,hx,hy⟩,hs⟩⟩))
    have none (x y) (hg : G x y) (hx : x ∈ C) (hy : y ∉ C) : x ∉ S :=
      fun hs => hL ⟨(x,y),Finset.mem_filter.mpr ⟨(mem x y).mpr ⟨hg,hx,hy⟩,hs⟩⟩
    obtain ⟨x,hx,y,hy,hg⟩ := h
    exact .inr ⟨⟨(x,y),Finset.mem_filter.mpr
      ⟨(mem x y).mpr ⟨hg,hx,hy⟩,none x y hg hx hy⟩⟩,slope_nonpos hq none⟩
  have pos (e) (he : e ∈ L) : 0 ≤ d e := by
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp he
    exact (hd _ _ ((mem _ _).mp hm).1).1 hs
  have neg (e) (he : e ∈ R) : d e ≤ 0 := by
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp he
    exact (hd _ _ ((mem _ _).mp hm).1).2 hs
  rcases side with ⟨hl,hs⟩|⟨hr,hs⟩
  · obtain ⟨e,he,hmin⟩ := Finset.exists_min_image L d hl
    have ht := mul_nonneg (pos e he) hs
    exact ⟨d e,ht,goal e (Finset.mem_filter.mp he).1 hmin
      (fun f hf => (neg f hf).trans (pos e he))⟩
  · obtain ⟨e,he,hmax⟩ := Finset.exists_max_image R d hr
    have ht := mul_nonneg_of_nonpos_of_nonpos (neg e he) hs
    exact ⟨d e,ht,goal e (Finset.mem_filter.mp he).1
      (fun f hf => (neg e he).trans (pos f hf)) hmax⟩

end
end FancherHorowitz.BipartiteGate2.FiniteCover3
