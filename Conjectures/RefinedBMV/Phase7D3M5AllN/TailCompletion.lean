import TailEndpoint
import AxisBoundary

namespace RefinedBMV.Phase7H.Newton.Sweep
open Code Tile

def EntryDone (q : Chart) (k : BoundaryIndex) (f : Format) (r : Record)
    (l : Lines) (i j : ℕ) :=
  ∃ p, verifyAt f r.moves i (scan (r.ys.map (rate f.base)) i l) j (rescale q k i j) p = true

def Done (q : Chart) (k : BoundaryIndex) (f : Format) (r : Record)
    (l : Lines) (skip : ℕ → ℕ) (i : ℕ) :=
  ∀ j < r.ys.length, 4 ≤ j → flagged skip i j → EntryDone q k f r l i j

theorem finishRow {q : Chart} {k : BoundaryIndex} {f : Format} {r : Record}
    {l : Lines} {skip : ℕ → ℕ} {i : ℕ} (js : List ℕ)
    (h : ((List.range' 4 (r.ys.length-4)).filter
        (fun j => skip i / 2^j % 2 == 1)) = js)
    (hp : ∀ j ∈ js, EntryDone q k f r l i j) :
    Range (Done q k f r l skip) i (i+1) := by
  intro x lo hi
  have : x = i := by omega
  subst x
  intro j hj hj' he
  apply hp
  rw [← h,List.mem_filter]
  exact ⟨by simp; omega,beq_iff_eq.mpr he⟩

theorem consDone {p : ℕ → Prop} {j : ℕ} {l : List ℕ}
    (hj : p j) (hl : ∀ x ∈ l, p x) : ∀ x ∈ j::l, p x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h
  · exact hj
  · exact hl x h

theorem nilDone {p : ℕ → Prop} : ∀ x ∈ ([] : List ℕ), p x := by simp

def Closed (q : Chart) (k : BoundaryIndex) :=
  let r := selectRecord (tables q k) 51
  ∀ i < r.xs.length, ∀ j < r.ys.length, 4 ≤ i → 4 ≤ j → Positive q k r i j (rescale q k i j)

theorem close_chart {q : Chart} {k : BoundaryIndex} {f : Format} {r : Record}
    {t : Table} {l : Lines} {skip : ℕ → ℕ}
    (eq : r = selectRecord (tables q k) 51)
    (h : matchesRow t q (number k) = true) (hw : weight t < 2^39)
    (hg : ValidGrid f r = true) (hf : fitsY f.base (r.ys.map (rate f.base)) t = true)
    (hl : Link f.base (r.xs.map (rate f.base)) t l)
    (hr : Range (Done q k f r l skip) 4 r.xs.length)
    (hd : ∀ {i j : ℕ}, i < r.xs.length → j < r.ys.length → 4 ≤ i →
      ¬flagged skip i j → ∀ {M a b c : ℝ}, 0 ≤ M → 0 ≤ a → 0 ≤ b → 0 ≤ c →
      0 ≤ residual (r.xs.map (rateValue M)) (r.ys.map (rateValue M))
        (atomList (source q k (51+M) a b c)) r.moves M a b c i j) : Closed q k := by
  unfold Closed
  rw [← eq]
  dsimp only
  intro i hi j hj li lj
  by_cases hn : flagged skip i j
  · obtain ⟨_,hp⟩ := hr i li hi j hj lj hn
    exact verified h hw hg hf hl hi hj hp
  intro M hM a b c ha hb hc x y z
  have hn' : 0 ≤ 51+M := by positivity
  exact hd hi hj li hn hM (mul_nonneg (pow_nonneg hn' _) ha) (mul_nonneg (pow_nonneg hn' _) hb)
    (mul_nonneg (pow_nonneg hn' _) hc)

theorem stage_of_closed (h : ∀ q k, Closed q k) (M : ℝ) (hM : 0 ≤ M) :
    Stage 51 (51+M) M := by
  have hs : 51 ∈ stages := by decide
  intro q k
  refine ⟨fun a b c _ _ _ => covered hs q k M a b c, ?_⟩
  intro i hi j hj e a b c ha hb hc
  by_cases he : i < 4 ∨ j < 4
  · exact le_of_eq (residual_zero hs q k _ _ _ _ _ he).symm
  rw [List.length_map] at hi hj
  exact h q k i hi j hj (by omega) (by omega) M hM a b c ha hb hc

end RefinedBMV.Phase7H.Newton.Sweep
