import Stage7CClosure.FactoredLeaves
import Stage7CClosure.SignedBridge

noncomputable section
namespace Stage7C.Factored
open PerdewSunSchurPSD6 Dyad

def masks (a b c d : ℕ) : List Cell → Bool
  | [] => true
  | _ :: xs =>
    (limb a 144 0 != 0 || limb b 144 0 != 0 || limb c 144 0 != 0 || limb d 144 0 != 0) &&
    masks (a >>> 144) (b >>> 144) (c >>> 144) (d >>> 144) xs

theorem select_head {a lo l r : ℕ} {x : Cell} {xs : List Cell} (h : limb a 144 0 ≠ 0) :
    box (scale l) (scale r) lo x ∈ select true l r lo a (x::xs) := by
  simp [select,h]

theorem select_tail {a lo l r : ℕ} {x : Cell} {xs : List Cell} {z : S6Box}
    (h : z ∈ select true l r x.hi (a >>> 144) xs) :
    z ∈ select true l r lo a (x::xs) := by
  rw [select]; split
  · exact List.mem_cons_of_mem _ h
  · exact h

theorem mask_cover {a b c d lo l r : ℕ} {xs : List Cell} (h : masks a b c d xs = true)
    {z : S6Box} (hz : z ∈ boxes (scale l) (scale r) lo xs) :
    z ∈ select true l r lo a xs ∨ z ∈ select true l r lo b xs ∨
    z ∈ select true l r lo c xs ∨ z ∈ select true l r lo d xs := by
  induction xs generalizing a b c d lo with
  | nil => simp [boxes] at hz
  | cons x xs ih =>
    simp only [masks,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at h
    rw [boxes,List.mem_cons] at hz
    rcases hz with rfl | hz
    · rcases h.1 with ((ha | hb) | hc) | hd
      · exact .inl (select_head ha)
      · exact .inr (.inl (select_head hb))
      · exact .inr (.inr (.inl (select_head hc)))
      · exact .inr (.inr (.inr (select_head hd)))
    · rcases ih h.2 hz with ha | hb | hc | hd
      · exact .inl (select_tail ha)
      · exact .inr (.inl (select_tail hb))
      · exact .inr (.inr (.inl (select_tail hc)))
      · exact .inr (.inr (.inr (select_tail hd)))

abbrev Completed := Signed.RowPlan × Row

def covers (x : Completed) :=
  masks x.1.1.1.2 x.1.1.2.code x.1.2.code x.2.2.code x.1.1.1.1.cells

def Done (x : Completed) : Prop :=
  x.1.1 = x.2.1 ∧ covers x = true ∧ verified x.2 = true

theorem done_cons {x : Completed} {xs : List Completed}
    (h : Done x) (hs : ∀ y ∈ xs, Done y) : ∀ y ∈ x::xs, Done y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h
  · exact hs _ hy

theorem complete {p : Signed.RowPlan} {r : Row} (hd : Done (p,r))
    (hp : p.1 ∈ refinedRows) (hs : ∀ z ∈ Signed.picked p, LeafBound z) :
    ∀ z ∈ (band p.1.1.1).boxes, LeafBound z := by
  have hw : p.1.1 ∈ checkedRows := rows_eq ▸ List.mem_map_of_mem hp
  have hr : r.1 ∈ refinedRows := (show p.1 = r.1 from hd.1) ▸ hp
  have hx : r.1.1 ∈ checkedRows := rows_eq ▸ List.mem_map_of_mem hr
  have hc := row_sound (p := r) hx (List.all_eq_true.mp refined_all _ hr) hd.2.2
  intro z hz
  have h : masks p.1.1.2 p.1.2.code p.2.code r.2.code p.1.1.1.cells = true := hd.2.1
  rcases mask_cover (l := p.1.1.1.left) (r := p.1.1.1.right) (lo := 0) h hz with ha | hb | ho | hn
  · exact certified_interior _ hw z ha
  · exact refined_interior _ hp z hb
  · exact hs z ho
  · rw [show p.1 = r.1 from hd.1] at hn
    exact hc z hn

end Stage7C.Factored
