import TailProjection
import TailRange

namespace RefinedBMV.Phase7H.Newton.Sweep
open Code
set_option maxHeartbeats 1800000

private theorem smul_list (l : List ℝ) (x : ℝ) :
    l.sum * x = (l.map (· * x)).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [add_mul,ih]

theorem pivot_eq {s : Table} {q : Chart} {k : BoundaryIndex}
    (h : matchesRow s q (number k) = true)
    (M a b c : ℝ) (xs ys : List Rate) (i j : ℕ) :
    pivot (xs.map (rateValue M)) (ys.map (rateValue M))
      (atomList (source q k (51+M) a b c)) i j =
    (s.map fun m => sliceVal M xs ys i j m.2 * gap ⟨51+M,a,b,c⟩ m.1).sum := by
  rw [observe_pivot, ← table_eq h ⟨51+M,a,b,c⟩]
  unfold tableVal
  congr 1
  apply List.map_congr_left
  intro m _
  unfold sliceVal
  rw [smul_list]
  simp only [List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro y _
  unfold lineVal
  rw [smul_list,smul_list]
  simp only [List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [termVal]
  ring

def ValidGrid (f : Format) (r : Record) :=
  r.xs.all bounded && r.ys.all bounded &&
  ordered (r.xs.map (rate f.base)) && ordered (r.ys.map (rate f.base)) &&
  10 + r.xs.length + r.ys.length ≤ f.stride && 0 < f.height &&
  2 * (2^39 * (52^10 * 1024^(r.xs.length-1) * 1024^(r.ys.length-1))) < f.base

def Stripe (f : Format) (r : Record) (skip : ℕ → ℕ) (s : Slice) : Prop :=
  ∃ a, Segment f.base (r.xs.map (rate f.base)) s a ∧
    Range (fun i => verifyColumn f (r.ys.map (rate f.base)) skip a i = true) 4 r.xs.length

theorem stripe_nonneg {f : Format} {r : Record} {skip : ℕ → ℕ} {s : Slice}
    (h : Stripe f r skip s) (hg : ValidGrid f r = true)
    (hs : ∀ y ∈ s, y.1 < 140 ∧ ∀ x ∈ y.2, x.1 < 108 ∧ x.2.length ≤ 10)
    (hw : sliceMass s < 2^39) {i j : ℕ} (hi : i < r.xs.length) (hj : j < r.ys.length)
    (hl : 4 ≤ i) (hskip : skip i / 2^j % 2 ≠ 1) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ sliceVal M r.xs r.ys i j s := by
  obtain ⟨a,⟨hx,rfl⟩,hy⟩ := h
  simp only [ValidGrid, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨hxs,hys⟩,ho⟩,hp⟩,hd⟩,ht⟩,hb⟩ := hg
  refine direct_nonneg (f:=f) hxs hys ho hp hi hj hx hs (by omega) ht
    (lt_of_le_of_lt ?_ hb) (hy i hl hi) hskip hM
  gcongr <;> omega

def flagged (skip : ℕ → ℕ) (i j : ℕ) := skip i / 2^j % 2 = 1

def flaggedMoves (skip : ℕ → ℕ) (d : Donor) : Bool :=
  skip (d.k-1) / 2^d.leftY % 2 == 1 && skip (d.k+1) / 2^d.rightY % 2 == 1 &&
    skip d.k / 2^d.l % 2 == 1

theorem residual_eq {skip : ℕ → ℕ} {i j : ℕ} {ds : List Donor}
    (h : ds.all (flaggedMoves skip) = true) (hn : ¬flagged skip i j)
    (xs ys : List ℝ) (l : List Atom) (M a b c : ℝ) :
    residual xs ys l ds M a b c i j = pivot xs ys l i j := by
  suffices (ds.map fun q => q.charge M a b c i j).sum = 0 by
    rw [residual,this,sub_zero]
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hd := h.1
    simp only [flaggedMoves, Bool.and_eq_true, beq_iff_eq] at hd
    have he (x y : ℕ) (hxy : skip x / 2^y % 2 = 1) (v : ℝ) : delta x y v i j = 0 := by
      have hn' : ¬ (i = x ∧ j = y) := by
        rintro ⟨rfl,rfl⟩
        exact hn hxy
      exact ite_eq_right hn'
    rw [List.map_cons,List.sum_cons,ih h.2,Donor.charge,he _ _ hd.1.1,he _ _ hd.1.2,
      he _ _ hd.2,zero_add,sub_zero,add_zero]

theorem weight_ge {t : Table} {p : ℕ × Slice} (hp : p ∈ t) : sliceMass p.2 ≤ weight t := by
  induction t with
  | nil => simp at hp
  | cons a t ih =>
    change sliceMass p.2 ≤ ((a :: t).map fun m => sliceMass m.2).sum
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hp with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem regular_nonneg {q : Chart} {k : BoundaryIndex} {t : Table}
    {f : Format} {r : Record} {skip : ℕ → ℕ} {i j : ℕ}
    (h : matchesRow t q (number k) = true)
    (hw : weight t < 2^39) (hg : ValidGrid f r = true)
    (hm : r.moves.all (flaggedMoves skip) = true)
    (ht : ∀ m ∈ t, Stripe f r skip m.2)
    (hi : i < r.xs.length) (hj : j < r.ys.length) (hl : 4 ≤ i) (hn : ¬flagged skip i j)
    {M a b c : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ residual (r.xs.map (rateValue M)) (r.ys.map (rateValue M))
      (atomList (source q k (51+M) a b c)) r.moves M a b c i j := by
  rw [residual_eq hm hn,pivot_eq h]
  have hs : small t = true := by
    simp only [matchesRow,Bool.and_eq_true] at h
    exact h.1.1.2
  simp only [small,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hs
  apply List.sum_nonneg
  intro z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  have hs' := (hs p hp).2
  exact mul_nonneg
    (stripe_nonneg (ht p hp) hg hs' (lt_of_le_of_lt (weight_ge hp) hw) hi hj hl hn hM)
    (mul_nonneg (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)) (pow_nonneg hc _))

end RefinedBMV.Phase7H.Newton.Sweep
