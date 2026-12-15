import PackedQuintic

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 2400000

/-- The two binary orientations and the three cyclic orders for the
bivariate patches are all represented in the original gap coordinates. -/
inductive Orientation
  | original | swap | cycle | reverse

def Orientation.reindex (o : Orientation) (a : Powers) : Powers :=
  match o with
  | .original => a
  | .swap => ⟨a.v,a.s,a.w⟩
  | .cycle => ⟨a.w,a.s,a.v⟩
  | .reverse => ⟨a.v,a.w,a.s⟩

def entries (o : Orientation) (g : Grid) : List Entry :=
  [⟨o.reindex ⟨0,0,5⟩, g.a.a⟩,
   ⟨o.reindex ⟨0,1,4⟩, g.a.b⟩,
   ⟨o.reindex ⟨0,2,3⟩, g.a.c⟩,
   ⟨o.reindex ⟨0,3,2⟩, g.a.d⟩,
   ⟨o.reindex ⟨0,4,1⟩, g.a.e⟩,
   ⟨o.reindex ⟨0,5,0⟩, g.a.f⟩,
   ⟨o.reindex ⟨1,0,4⟩, g.b.a⟩,
   ⟨o.reindex ⟨1,1,3⟩, g.b.b⟩,
   ⟨o.reindex ⟨1,2,2⟩, g.b.c⟩,
   ⟨o.reindex ⟨1,3,1⟩, g.b.d⟩,
   ⟨o.reindex ⟨1,4,0⟩, g.b.e⟩,
   ⟨o.reindex ⟨2,0,3⟩, g.c.a⟩,
   ⟨o.reindex ⟨2,1,2⟩, g.c.b⟩,
   ⟨o.reindex ⟨2,2,1⟩, g.c.c⟩,
   ⟨o.reindex ⟨2,3,0⟩, g.c.d⟩,
   ⟨o.reindex ⟨3,0,2⟩, g.d.a⟩,
   ⟨o.reindex ⟨3,1,1⟩, g.d.b⟩,
   ⟨o.reindex ⟨3,2,0⟩, g.d.c⟩,
   ⟨o.reindex ⟨4,0,1⟩, g.e.a⟩,
   ⟨o.reindex ⟨4,1,0⟩, g.e.b⟩,
   ⟨o.reindex ⟨5,0,0⟩, g.f.a⟩]

structure Piece where
  orientation : Orientation
  format : Format
  grid : Grid
  program : Program

def Piece.check (p : Piece) := checkSlot p.format p.grid p.program

def Piece.list (p : Piece) := entries p.orientation p.grid

theorem Piece.nonneg (p : Piece) (h : p.check = true) (f : Format)
    {M s v w : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ value f M s v w p.list := by
  have ht := slot_sound p.format ⟨M,0⟩ ⟨hM, le_rfl⟩ p.grid p.program h
  have eq (a : Form) : a.val p.format ⟨M,0⟩ = a.val f ⟨M,0⟩ := by
    induction a <;> simp [Form.val, *]
  rw [Piece.list]
  cases p.orientation
  · convert ht _ _ _ hs hv hw using 1
    simp only [value, entries, Entry.value, Powers.eval, Orientation.reindex, quintic,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eq]
    ring
  · convert ht _ _ _ hv hs hw using 1
    simp only [value, entries, Entry.value, Powers.eval, Orientation.reindex, quintic,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eq]
    ring
  · convert ht _ _ _ hv hw hs using 1
    simp only [value, entries, Entry.value, Powers.eval, Orientation.reindex, quintic,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eq]
    ring
  · convert ht _ _ _ hw hs hv using 1
    simp only [value, entries, Entry.value, Powers.eval, Orientation.reindex, quintic,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eq]
    ring

theorem pieces_nonneg {ps : List Piece} (hp : ps.all Piece.check = true)
    (f : Format) {M s v w : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ value f M s v w (ps.flatMap Piece.list) := by
  induction ps with
  | nil => exact le_rfl
  | cons p l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hp
    rw [List.flatMap_cons, value_append]
    exact add_nonneg (p.nonneg hp.1 f hM hs hv hw) (ih hp.2)

structure Certificate where
  format : Format
  pieces : List Piece

def Certificate.check (c : Certificate) (l : List Entry) :=
  c.pieces.all Piece.check &&
    zeroCheck c.format (l ++ (c.pieces.flatMap Piece.list).map Entry.neg)

theorem Certificate.nonneg (c : Certificate) (l : List Entry) (h : c.check l = true)
    {M s v w : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ value c.format M s v w l := by
  simp only [check, Bool.and_eq_true] at h
  have he := zeroCheck_sound c.format M s v w h.2
  rw [value_append, value_neg, ← sub_eq_add_neg, sub_eq_zero] at he
  rw [he]
  exact pieces_nonneg h.1 _ hM hs hv hw

end RefinedBMV.Phase7H.Newton.Code
