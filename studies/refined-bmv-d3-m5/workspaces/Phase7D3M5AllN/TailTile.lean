import TailCell

namespace RefinedBMV.Phase7H.Newton.Sweep.Tile
set_option maxHeartbeats 4000000

abbrev Row := Six Cell
abbrev Matrix := Six Row

def high (u : Row) : Row :=
  ⟨(Cell.add (Cell.add (Cell.add (Cell.add (Cell.add u.a u.b) u.c) u.d) u.e) u.f),
   (Cell.add (Cell.add (Cell.add (Cell.add u.b (Cell.times 2 u.c)) (Cell.times 3 u.d)) (Cell.times 4 u.e)) (Cell.times 5 u.f)),
   (Cell.add (Cell.add (Cell.add u.c (Cell.times 3 u.d)) (Cell.times 6 u.e)) (Cell.times 10 u.f)),
   (Cell.add (Cell.add u.d (Cell.times 4 u.e)) (Cell.times 10 u.f)),
   (Cell.add u.e (Cell.times 5 u.f)),
   u.f⟩

def low (u : Row) : Row :=
  ⟨u.a,
   (Cell.add (Cell.times 5 u.a) u.b),
   (Cell.add (Cell.add (Cell.times 10 u.a) (Cell.times 4 u.b)) u.c),
   (Cell.add (Cell.add (Cell.add (Cell.times 10 u.a) (Cell.times 6 u.b)) (Cell.times 3 u.c)) u.d),
   (Cell.add (Cell.add (Cell.add (Cell.add (Cell.times 5 u.a) (Cell.times 4 u.b)) (Cell.times 3 u.c)) (Cell.times 2 u.d)) u.e),
   (Cell.add (Cell.add (Cell.add (Cell.add (Cell.add u.a u.b) u.c) u.d) u.e) u.f)⟩

def scaled (u : Row) (a b : Nat) : Row :=
  ⟨Cell.times (a^0*b^5) u.a,
   Cell.times (a^1*b^4) u.b,
   Cell.times (a^2*b^3) u.c,
   Cell.times (a^3*b^2) u.d,
   Cell.times (a^4*b^1) u.e,
   Cell.times (a^5*b^0) u.f⟩

def bp (f : Format) : Tree → Row → Bool
  | .leaf, u => u.a.check f &&
      u.b.check f &&
      u.c.check f &&
      u.d.check f &&
      u.e.check f &&
      u.f.check f
  | .fork r l, u => bp f r (high u) && bp f l (low u)

def checkRow (f : Format) (u : Row) : Hint → Bool
  | .direct => bp f .leaf u
  | .split a b t => Nat.ble 1 a && Nat.ble 1 b && bp f t (scaled u a b)

def transpose (g : Matrix) : Matrix :=
  ⟨⟨g.a.a, g.b.a, g.c.a, g.d.a, g.e.a, g.f.a⟩,
   ⟨g.a.b, g.b.b, g.c.b, g.d.b, g.e.b, g.f.b⟩,
   ⟨g.a.c, g.b.c, g.c.c, g.d.c, g.e.c, g.f.c⟩,
   ⟨g.a.d, g.b.d, g.c.d, g.d.d, g.e.d, g.f.d⟩,
   ⟨g.a.e, g.b.e, g.c.e, g.d.e, g.e.e, g.f.e⟩,
   ⟨g.a.f, g.b.f, g.c.f, g.d.f, g.e.f, g.f.f⟩⟩

def block (f : Format) (g : Matrix) (h : Six Hint) : Bool :=
  checkRow f g.a h.a &&
  checkRow f g.b h.b &&
  checkRow f g.c h.c &&
  checkRow f g.d h.d &&
  checkRow f g.e h.e &&
  checkRow f g.f h.f

def patches (f : Format) : Patch → Matrix → Bool
  | .leaf t, g => block f (transpose g) t
  | .fork r l, g => patches f r (g.map high) && patches f l (g.map low)

def liftMatrix (g : Matrix) : Factor → Matrix
  | .sum =>
    ⟨⟨g.a.a, g.a.b, g.a.c, g.a.d, g.a.e, g.a.f⟩,
     ⟨g.b.a, (Cell.add g.b.a g.b.b), (Cell.add g.b.b g.b.c), (Cell.add g.b.c g.b.d), (Cell.add g.b.d g.b.e), g.b.e⟩,
     ⟨g.c.a, (Cell.add (Cell.times 2 g.c.a) g.c.b), (Cell.add (Cell.add g.c.a (Cell.times 2 g.c.b)) g.c.c), (Cell.add (Cell.add g.c.b (Cell.times 2 g.c.c)) g.c.d), (Cell.add g.c.c (Cell.times 2 g.c.d)), g.c.d⟩,
     ⟨g.d.a, (Cell.add (Cell.times 3 g.d.a) g.d.b), (Cell.add (Cell.add (Cell.times 3 g.d.a) (Cell.times 3 g.d.b)) g.d.c), (Cell.add (Cell.add g.d.a (Cell.times 3 g.d.b)) (Cell.times 3 g.d.c)), (Cell.add g.d.b (Cell.times 3 g.d.c)), g.d.c⟩,
     ⟨g.e.a, (Cell.add (Cell.times 4 g.e.a) g.e.b), (Cell.add (Cell.times 6 g.e.a) (Cell.times 4 g.e.b)), (Cell.add (Cell.times 4 g.e.a) (Cell.times 6 g.e.b)), (Cell.add g.e.a (Cell.times 4 g.e.b)), g.e.b⟩,
     ⟨g.f.a, (Cell.times 5 g.f.a), (Cell.times 10 g.f.a), (Cell.times 10 g.f.a), (Cell.times 5 g.f.a), g.f.a⟩⟩
  | .right =>
    ⟨⟨g.a.a, g.a.b, g.a.c, g.a.d, g.a.e, g.a.f⟩,
     ⟨g.b.a, g.b.b, g.b.c, g.b.d, g.b.e, Cell.zero⟩,
     ⟨g.c.a, g.c.b, g.c.c, g.c.d, Cell.zero, Cell.zero⟩,
     ⟨g.d.a, g.d.b, g.d.c, Cell.zero, Cell.zero, Cell.zero⟩,
     ⟨g.e.a, g.e.b, Cell.zero, Cell.zero, Cell.zero, Cell.zero⟩,
     ⟨g.f.a, Cell.zero, Cell.zero, Cell.zero, Cell.zero, Cell.zero⟩⟩
  | .left =>
    ⟨⟨g.a.a, g.a.b, g.a.c, g.a.d, g.a.e, g.a.f⟩,
     ⟨Cell.zero, g.b.a, g.b.b, g.b.c, g.b.d, g.b.e⟩,
     ⟨Cell.zero, Cell.zero, g.c.a, g.c.b, g.c.c, g.c.d⟩,
     ⟨Cell.zero, Cell.zero, Cell.zero, g.d.a, g.d.b, g.d.c⟩,
     ⟨Cell.zero, Cell.zero, Cell.zero, Cell.zero, g.e.a, g.e.b⟩,
     ⟨Cell.zero, Cell.zero, Cell.zero, Cell.zero, Cell.zero, g.f.a⟩⟩

def checkSlot (f : Format) (g : Matrix) : Program → Bool
  | .binary h => block f (liftMatrix g .right) h
  | .patch u t => patches f t (liftMatrix g u)


abbrev RRow := Six ℝ
abbrev RMatrix := Six RRow

def Along {α β : Type} (p : α → β → Prop) (x : Six α) (y : Six β) :=
  p x.a y.a ∧ p x.b y.b ∧ p x.c y.c ∧ p x.d y.d ∧ p x.e y.e ∧ p x.f y.f

abbrev LineOK (f : Format) (M : ℝ) := Along (Cell.Valid f M)
abbrev GridOK (f : Format) (M : ℝ) := Along (LineOK f M)

variable {f : Format} {M : ℝ} {x : Row} {y : RRow} {g : Matrix} {z : RMatrix}

noncomputable def scale (a : ℕ) (x : ℝ) := a*x

noncomputable def realhigh (u : RRow) : RRow :=
  ⟨(HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd u.a u.b) u.c) u.d) u.e) u.f),
   (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd u.b (scale 2 u.c)) (scale 3 u.d)) (scale 4 u.e)) (scale 5 u.f)),
   (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd u.c (scale 3 u.d)) (scale 6 u.e)) (scale 10 u.f)),
   (HAdd.hAdd (HAdd.hAdd u.d (scale 4 u.e)) (scale 10 u.f)),
   (HAdd.hAdd u.e (scale 5 u.f)),
   u.f⟩

noncomputable def reallow (u : RRow) : RRow :=
  ⟨u.a,
   (HAdd.hAdd (scale 5 u.a) u.b),
   (HAdd.hAdd (HAdd.hAdd (scale 10 u.a) (scale 4 u.b)) u.c),
   (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (scale 10 u.a) (scale 6 u.b)) (scale 3 u.c)) u.d),
   (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (scale 5 u.a) (scale 4 u.b)) (scale 3 u.c)) (scale 2 u.d)) u.e),
   (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd u.a u.b) u.c) u.d) u.e) u.f)⟩

noncomputable def realscaled (u : RRow) (a b : Nat) : RRow :=
  ⟨scale (a^0*b^5) u.a,
   scale (a^1*b^4) u.b,
   scale (a^2*b^3) u.c,
   scale (a^3*b^2) u.d,
   scale (a^4*b^1) u.e,
   scale (a^5*b^0) u.f⟩

noncomputable def realtranspose (g : RMatrix) : RMatrix :=
  ⟨⟨g.a.a, g.b.a, g.c.a, g.d.a, g.e.a, g.f.a⟩,
   ⟨g.a.b, g.b.b, g.c.b, g.d.b, g.e.b, g.f.b⟩,
   ⟨g.a.c, g.b.c, g.c.c, g.d.c, g.e.c, g.f.c⟩,
   ⟨g.a.d, g.b.d, g.c.d, g.d.d, g.e.d, g.f.d⟩,
   ⟨g.a.e, g.b.e, g.c.e, g.d.e, g.e.e, g.f.e⟩,
   ⟨g.a.f, g.b.f, g.c.f, g.d.f, g.e.f, g.f.f⟩⟩

noncomputable def realliftGrid (g : RMatrix) : Factor → RMatrix
  | .sum =>
    ⟨⟨g.a.a, g.a.b, g.a.c, g.a.d, g.a.e, g.a.f⟩,
     ⟨g.b.a, (HAdd.hAdd g.b.a g.b.b), (HAdd.hAdd g.b.b g.b.c), (HAdd.hAdd g.b.c g.b.d), (HAdd.hAdd g.b.d g.b.e), g.b.e⟩,
     ⟨g.c.a, (HAdd.hAdd (scale 2 g.c.a) g.c.b), (HAdd.hAdd (HAdd.hAdd g.c.a (scale 2 g.c.b)) g.c.c), (HAdd.hAdd (HAdd.hAdd g.c.b (scale 2 g.c.c)) g.c.d), (HAdd.hAdd g.c.c (scale 2 g.c.d)), g.c.d⟩,
     ⟨g.d.a, (HAdd.hAdd (scale 3 g.d.a) g.d.b), (HAdd.hAdd (HAdd.hAdd (scale 3 g.d.a) (scale 3 g.d.b)) g.d.c), (HAdd.hAdd (HAdd.hAdd g.d.a (scale 3 g.d.b)) (scale 3 g.d.c)), (HAdd.hAdd g.d.b (scale 3 g.d.c)), g.d.c⟩,
     ⟨g.e.a, (HAdd.hAdd (scale 4 g.e.a) g.e.b), (HAdd.hAdd (scale 6 g.e.a) (scale 4 g.e.b)), (HAdd.hAdd (scale 4 g.e.a) (scale 6 g.e.b)), (HAdd.hAdd g.e.a (scale 4 g.e.b)), g.e.b⟩,
     ⟨g.f.a, (scale 5 g.f.a), (scale 10 g.f.a), (scale 10 g.f.a), (scale 5 g.f.a), g.f.a⟩⟩
  | .right =>
    ⟨⟨g.a.a, g.a.b, g.a.c, g.a.d, g.a.e, g.a.f⟩,
     ⟨g.b.a, g.b.b, g.b.c, g.b.d, g.b.e, 0⟩,
     ⟨g.c.a, g.c.b, g.c.c, g.c.d, 0, 0⟩,
     ⟨g.d.a, g.d.b, g.d.c, 0, 0, 0⟩,
     ⟨g.e.a, g.e.b, 0, 0, 0, 0⟩,
     ⟨g.f.a, 0, 0, 0, 0, 0⟩⟩
  | .left =>
    ⟨⟨g.a.a, g.a.b, g.a.c, g.a.d, g.a.e, g.a.f⟩,
     ⟨0, g.b.a, g.b.b, g.b.c, g.b.d, g.b.e⟩,
     ⟨0, 0, g.c.a, g.c.b, g.c.c, g.c.d⟩,
     ⟨0, 0, 0, g.d.a, g.d.b, g.d.c⟩,
     ⟨0, 0, 0, 0, g.e.a, g.e.b⟩,
     ⟨0, 0, 0, 0, 0, g.f.a⟩⟩

theorem high_ok (h : LineOK f M x y) :
    LineOK f M (high x) (realhigh y) := by
  unfold LineOK Along at h
  rcases h with ⟨ha,hb,hc,hd,he,hf⟩
  simp only [LineOK, Along, high, realhigh]
  repeat' first | apply And.intro | assumption | apply Cell.Valid.add | apply Cell.Valid.times

theorem low_ok (h : LineOK f M x y) :
    LineOK f M (low x) (reallow y) := by
  unfold LineOK Along at h
  rcases h with ⟨ha,hb,hc,hd,he,hf⟩
  simp only [LineOK, Along, low, reallow]
  repeat' first | apply And.intro | assumption | apply Cell.Valid.add | apply Cell.Valid.times

theorem scaled_ok (h : LineOK f M x y) (a b : ℕ) :
    LineOK f M (scaled x a b) (realscaled y a b) := by
  unfold LineOK Along at h
  rcases h with ⟨ha,hb,hc,hd,he,hf⟩
  simp only [LineOK, Along, scaled, realscaled]
  repeat' first | apply And.intro | assumption | apply Cell.Valid.times

theorem transpose_ok (h : GridOK f M g z) :
    GridOK f M (transpose g) (realtranspose z) := by
  simp only [GridOK, LineOK, Along] at h
  rcases h with ⟨⟨haa,hab,hac,had,hae,haf⟩,⟨hba,hbb,hbc,hbd,hbe,hbf⟩,⟨hca,hcb,hcc,hcd,hce,hcf⟩,⟨hda,hdb,hdc,hdd,hde,hdf⟩,⟨hea,heb,hec,hed,hee,hef⟩,⟨hfa,hfb,hfc,hfd,hfe,hff⟩⟩
  simp only [GridOK, LineOK, Along, transpose, realtranspose]
  repeat' first | apply And.intro | assumption

theorem liftMatrix_ok (h : GridOK f M g z) (u : Factor) :
    GridOK f M (liftMatrix g u) (realliftGrid z u) := by
  simp only [GridOK, LineOK, Along] at h
  rcases h with ⟨⟨haa,hab,hac,had,hae,haf⟩,⟨hba,hbb,hbc,hbd,hbe,hbf⟩,⟨hca,hcb,hcc,hcd,hce,hcf⟩,⟨hda,hdb,hdc,hdd,hde,hdf⟩,⟨hea,heb,hec,hed,hee,hef⟩,⟨hfa,hfb,hfc,hfd,hfe,hff⟩⟩
  cases u
  all_goals
    simp only [GridOK, LineOK, Along, liftMatrix, realliftGrid]
    repeat' first | apply And.intro | assumption | apply Cell.Valid.zero | apply Cell.Valid.add | apply Cell.Valid.times


theorem map_ok {a : Row → Row} {b : RRow → RRow}
    (h : GridOK f M g z) (p : ∀ {x y}, LineOK f M x y → LineOK f M (a x) (b y)) :
    GridOK f M (g.map a) (z.map b) := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
  exact ⟨p ha,p hb,p hc,p hd,p he,p hf⟩

end RefinedBMV.Phase7H.Newton.Sweep.Tile
