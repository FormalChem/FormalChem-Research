import TailCompletion

namespace RefinedBMV.Phase7H.Newton.Sweep
open Tile

def batch (q : Chart) (k : BoundaryIndex) (f : Format) (r : Record)
    (l : Lines) (i : ℕ) (ps : List (ℕ × Plan)) :=
  let s := scan (r.ys.map (rate f.base)) i l
  ps.all fun t => verifyAt f r.moves i s t.1 (rescale q k i t.1) t.2

theorem batch_done {q : Chart} {k : BoundaryIndex} {f : Format} {r : Record}
    {l : Lines} {i : ℕ} (ps : List (ℕ × Plan)) (h : batch q k f r l i ps = true) :
    ∀ j ∈ ps.map Prod.fst, EntryDone q k f r l i j := by
  intro j hj
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
  exact ⟨p.2,List.all_eq_true.mp h p hp⟩

theorem append_done {p : ℕ → Prop} {l r : List ℕ}
    (hl : ∀ j ∈ l, p j) (hr : ∀ j ∈ r, p j) : ∀ j ∈ l ++ r, p j := by
  intro j hj
  exact (List.mem_append.mp hj).elim (hl j) (hr j)

open Code

theorem close_dense {q : Chart} {k : BoundaryIndex} {f : Format} {r : Record}
    {t : Table} {l : Lines} {mask : ℕ}
    (eq : r = selectRecord (tables q k) 51)
    (h : matchesRow t q (number k) = true) (hw : weight t < 2^39)
    (hg : ValidGrid f r = true) (hf : fitsY f.base (r.ys.map (rate f.base)) t = true)
    (hl : Link f.base (r.xs.map (rate f.base)) t l)
    (hr : Range (Done q k f r l (fun _ => mask)) 4 r.xs.length)
    (hm : ((List.range' 4 (r.ys.length-4)).all fun j => mask / 2^j % 2 == 1) = true) :
    Closed q k := by
  unfold Closed
  rw [← eq]
  dsimp only
  intro i hi j hj li lj
  have hg' := List.all_eq_true.mp hm j (by simp; omega)
  obtain ⟨_,hp⟩ := hr i li hi j hj lj (beq_iff_eq.mp hg')
  exact verified h hw hg hf hl hi hj hp

theorem close_simple {q : Chart} {k : BoundaryIndex} {f : Format} {r : Record}
    {t : Table} (eq : r = selectRecord (tables q k) 51)
    (h : matchesRow t q (number k) = true) (hw : weight t < 2^39)
    (hg : ValidGrid f r = true) (hm : r.moves.all (flaggedMoves (fun _ => 0)) = true)
    (ht : ∀ m ∈ t, Stripe f r (fun _ => 0) m.2) : Closed q k := by
  unfold Closed
  rw [← eq]
  dsimp only
  intro i hi j hj li _ M hM a b c ha hb hc x y z
  have hn : 0 ≤ 51+M := by positivity
  exact regular_nonneg h hw hg hm ht hi hj li (by simp [flagged]) hM
    (mul_nonneg (pow_nonneg hn _) ha) (mul_nonneg (pow_nonneg hn _) hb)
    (mul_nonneg (pow_nonneg hn _) hc)

end RefinedBMV.Phase7H.Newton.Sweep
