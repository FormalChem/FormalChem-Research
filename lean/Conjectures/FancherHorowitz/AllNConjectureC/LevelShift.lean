import Conjectures.FancherHorowitz.BipartiteGate2.FiniteCover3.Shift
import Conjectures.FancherHorowitz.FixedWDAndSI1.QAdaptive

/-! A signed exit can be chosen using extrema on individual simple cycles.
The signs are attached to arcs, so the same tail can have both signs. -/

open Relation Finset
namespace FancherHorowitz.AllNConjectureC
open BipartiteGate2 BipartiteGate2.FiniteCover3 FixedWDAndSI1
noncomputable section
variable {N : ℕ} {G : Fin N → Fin N → Prop} {v : Fin N → ℝ}
    {d : MatrixData N} {q : Fin N → Fin N → ℝ} {S : Finset (Fin N)}

/-- Positive residuals leave a maximum of each cycle using the arc.
Negative residuals leave a minimum. Zeros impose no condition. -/
def CycleAligned (G : Fin N → Fin N → Prop) (v : Fin N → ℝ) (d : MatrixData N) : Prop :=
  ∀ C : SimpleDirectedCycle G, ∀ i j : ↥C.vertices,
    0 ≤ (v i - v j) * d (i, C.next i)

def delta (v : Fin N → ℝ) (S : Finset (Fin N)) (q : Fin N → Fin N → ℝ) : ℝ :=
  ∑ a, ∑ b, q a b * ((v a - v b) * (floorAt S a + exitArc S (a,b)))

/-- The slope is the negative of the contribution from the arcs internal to S.
In particular changing the potential only outside S has no effect on it. -/
theorem delta_eq_internal (hq : Circulation G q) (v : Fin N → ℝ) (S : Finset (Fin N)) :
    delta v S q = ∑ a ∈ S, ∑ b ∈ S, q a b * (v b - v a) := by
  have flow : Flow G (fun e => q e.1 e.2) :=
    ⟨fun _ => hq.nonneg _ _,hq.support,hq.balance⟩
  have hzero := flow.telescopes v
  rw [Fintype.sum_prod_type] at hzero
  rw [← sub_zero (delta v S q),← hzero,delta,← sum_sub_distrib]
  have splitS (f : Fin N → ℝ) :
      (∑ a ∈ S, f a) = ∑ a, if a ∈ S then f a else 0 := by rw [← sum_filter]; simp
  rw [splitS]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_sub_distrib,splitS]
  conv_rhs => arg 3; rw [← sum_const_zero (s := univ (α := Fin N))]
  rw [← sum_ite_irrel]
  refine sum_congr rfl fun b _ => ?_
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp [ha,hb,exitArc,floorAt]
  ring

theorem shift_identity {α : TreeFamily G}
    (ht : ∀ a, G_factor (exitArc S) α a = floorAt S a) (t : ℝ) :
    circulationEnergy q v d α =
      circulationEnergy q v (d - t • exitArc S) α + t * delta v S q := by
  have lin (a) : G_factor (d - t • exitArc S) α a = G_factor d α a - t * floorAt S a := by
    rw [← ht a]
    simp only [G_factor,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  simp only [circulationEnergy,delta,mul_sum,← sum_add_distrib,lin,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem delta_nonneg (hq : Circulation G q) (hd : CycleAligned G v d)
    (h : ∀ a b, G a b → a ∈ S → b ∉ S → 0 < d (a,b)) :
    0 ≤ delta v S q := by
  unfold delta
  apply circulation_sum_nonneg_of_cycles G _ _ hq.nonneg hq.support hq.balance
  intro C
  obtain ⟨a,ha⟩ := C.nonempty
  obtain ⟨m,_,hm⟩ := exists_max_image univ (fun i : ↥C.vertices => v i)
    ⟨⟨a,ha⟩,mem_univ _⟩
  let p (i : ↥C.vertices) := if i.val ∈ S then 0 else v i - v m
  have hz : (∑ i, (p i - p (C.next i))) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp C.next p,sub_self]
  rw [← hz]
  apply sum_le_sum
  intro i _
  by_cases hi : i.val ∈ S <;> by_cases hj : (C.next i).val ∈ S
  · simp [p,hi,hj,exitArc,floorAt]
  · have hle := nonneg_of_mul_nonneg_left (hd C i m) (h _ _ (C.edge i) hi hj)
    simp [p,hi,hj,exitArc,floorAt]
    linarith
  · have hle := hm (C.next i) (mem_univ _)
    simp [p,hi,hj,exitArc,floorAt]
    linarith
  · simp [p,hi,hj,exitArc,floorAt]

private theorem neg_aligned (hd : CycleAligned G v d) : CycleAligned G (-v) (-d) := by
  intro C i j
  simp only [Pi.neg_apply]
  rw [show -v i - -v j = -(v i - v j) by ring,neg_mul_neg]
  exact hd C i j

private theorem neg_delta (v : Fin N → ℝ) : delta (-v) S q = -delta v S q := by
  simp only [delta,Pi.neg_apply,← sum_neg_distrib]
  simp only [← mul_neg]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem positive_step (hd : CycleAligned G v d)
    (hs : Sink (ZeroGraph G d) S)
    (h : ∃ a ∈ S, ∃ b ∉ S, G a b ∧ 0 < d (a,b)) :
    ∃ t : ℝ, 0 < t ∧ CycleAligned G v (d - t • exitArc S) ∧
      ∃ a ∈ S, ∃ b ∉ S, ZeroGraph G (d - t • exitArc S) a b := by
  classical
  let L := univ.filter fun e : Fin N × Fin N =>
    G e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∉ S ∧ 0 < d e
  obtain ⟨a,ha,b,hb,hg,hpos⟩ := h
  obtain ⟨e,he,hm⟩ := exists_min_image L d
    ⟨(a,b),mem_filter.mpr ⟨mem_univ _,hg,ha,hb,hpos⟩⟩
  obtain ⟨heG,he1,he2,hde⟩ := (mem_filter.mp he).2
  refine ⟨d e,hde,?_,e.1,he1,e.2,he2,heG,by simp [exitArc,he1,he2]⟩
  intro C i j
  have hi := hd C i j
  by_cases hout : i.val ∈ S ∧ (C.next i).val ∉ S
  · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,exitArc,ite_eq_left hout,mul_one]
    rcases lt_trichotomy 0 (d (i,C.next i)) with hp|hz|hn
    · exact mul_nonneg (nonneg_of_mul_nonneg_left hi hp)
        (sub_nonneg.mpr (hm (i,C.next i) (mem_filter.mpr
          ⟨mem_univ _,C.edge i,hout.1,hout.2,hp⟩)))
    · exact (hout.2 (hs.closed _ hout.1 _ ⟨C.edge i,hz.symm⟩)).elim
    · exact mul_nonneg_of_nonpos_of_nonpos (nonpos_of_mul_nonneg_left hi hn)
        (sub_nonpos.mpr (hn.le.trans hde.le))
  simpa [exitArc,hout] using hi

theorem aligned_step (hq : Circulation G q) (hd : CycleAligned G v d)
    (hs : Sink (ZeroGraph G d) S) (he : ∃ a ∈ S, ∃ b ∉ S, G a b) :
    ∃ t : ℝ, 0 ≤ t * delta v S q ∧ CycleAligned G v (d - t • exitArc S) ∧
      ∃ a ∈ S, ∃ b ∉ S, ZeroGraph G (d - t • exitArc S) a b := by
  have hn (a b) (hg : G a b) (ha : a ∈ S) (hb : b ∉ S) : d (a,b) ≠ 0 :=
    fun h => hb (hs.closed a ha b ⟨hg,h⟩)
  have pos : (∃ a ∈ S, ∃ b ∉ S, G a b ∧ 0 < d (a,b)) ∧ 0 ≤ delta v S q ∨
      (∃ a ∈ S, ∃ b ∉ S, G a b ∧ 0 < (-d) (a,b)) ∧ 0 ≤ delta (-v) S q := by
    by_cases h : ∃ a ∈ S, ∃ b ∉ S, G a b ∧ 0 < d (a,b)
    · by_cases h' : 0 ≤ delta v S q
      · exact .inl ⟨h,h'⟩
      refine .inr ⟨?_,by rw [neg_delta]; exact neg_nonneg.mpr (le_of_not_ge h')⟩
      by_contra hneg
      apply h' (delta_nonneg hq hd ?_)
      intro a b hg ha hb
      exact lt_of_le_of_ne (le_of_not_gt fun hlt =>
        hneg ⟨a,ha,b,hb,hg,neg_pos.mpr hlt⟩) (hn a b hg ha hb).symm
    have hneg (a b) (hg : G a b) (ha : a ∈ S) (hb : b ∉ S) : 0 < (-d) (a,b) :=
      neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt fun hlt =>
        h ⟨a,ha,b,hb,hg,hlt⟩) (hn a b hg ha hb))
    obtain ⟨a,ha,b,hb,hg⟩ := he
    exact .inr ⟨⟨a,ha,b,hb,hg,hneg a b hg ha hb⟩,delta_nonneg hq (neg_aligned hd) hneg⟩
  rcases pos with ⟨h,hdlt⟩|⟨h,hdlt⟩
  · obtain ⟨t,ht,hu⟩ := positive_step hd hs h
    exact ⟨t,mul_nonneg ht.le hdlt,hu⟩
  have hz : ZeroGraph G (-d) = ZeroGraph G d := by ext; simp [ZeroGraph]
  obtain ⟨t,ht,hu,a,ha,b,hb,hg,h0⟩ := positive_step (neg_aligned hd) (hz ▸ hs) h
  refine ⟨-t,?_,?_,a,ha,b,hb,hg,?_⟩
  · rw [neg_delta] at hdlt
    rw [neg_mul,← mul_neg]
    exact mul_nonneg ht.le hdlt
  · simpa only [neg_neg,neg_sub,neg_smul,sub_neg_eq_add,add_comm] using neg_aligned hu
  · simp only [Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul] at h0 ⊢
    linarith

end
end FancherHorowitz.AllNConjectureC
