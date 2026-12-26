module

public import FormalChemResearch.RefinedBMV.Stream.Decode

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Stream
open Newton Sweep Radix

def empty : Code := scale 0 unitCode
def totalCode {α : Type} (g : α → Code) : List α → Code
  | [] => empty
  | a::l => add (g a) (totalCode g l)

def source (t : Twist) (u : ℕ) := (table u).map (Sweep.shift t)
def linear (t : Twist) (z : ℤ × ℕ) :=
  scale z.1 (totalCode (encode t.n) (source t z.2))
def term (z : Slot) := totalCode (linear z.t) z.l
def checked (z : Slot) := z.l.all fun u => (source z.t u.2).all (valid z.t.n)

def group (p : Panel) (m : ℕ) := p.filter fun z => 6*z.s+z.v == m
def original (p : Panel) (m : ℕ) := totalCode term (group p m)

abbrev Line := List (ℕ × List ℤ)
abbrev MatrixData := List (ℕ × Line)

def polyCode : List ℤ → Code
  | [] => empty
  | a::l => add (scale a unitCode) (shift 1 (polyCode l))

def lineCode (l : Line) := totalCode (fun z => shift (10*z.1) (polyCode z.2)) l
def packed (s : MatrixData) := totalCode (fun z => shift (1080*z.1) (lineCode z.2)) s
def bounded (s : MatrixData) :=
  s.all fun z => z.2.all fun a => decide (a.1 < 108 ∧ a.2.length ≤ 10)

def matchData (p : Panel) (m : ℕ) (s : MatrixData) :=
  let a := original p m
  let b := packed s
  (group p m).all checked && bounded s &&
    decide (a.mass+b.mass < 2^79) && (a.word == b.word)

noncomputable section

theorem At.emptyCode (f : ℕ → ℝ) (k : ℕ) : At f empty k 0 := by
  exact ⟨_,(origin f).scaled 0,by simp⟩

theorem At.sum {α : Type} {g : α → Code} {v : α → ℝ} {l : List α}
    {f : ℕ → ℝ} {k : ℕ} (h : ∀ a ∈ l, At f (g a) k (v a)) :
    At f (totalCode g l) k (l.map v).sum := by
  induction l with
  | nil => exact At.emptyCode _ _
  | cons a l ih =>
    rw [totalCode,List.map_cons,List.sum_cons]
    exact (h a (by simp)).plus (ih fun b hb => h b (by simp [hb]))

variable (M : ℝ) (xs ys : Axis) (i j : ℕ)

theorem decode_linear (t : Twist) (l : Linear)
    (h : ∀ u ∈ l, (source t u.2).all (valid t.n) = true) :
    At (lookup M xs ys i j) (totalCode (linear t) l) 0 (form (adjusted M xs ys i j t) l) := by
  induction l with
  | nil => exact At.emptyCode _ _
  | cons z l ih =>
    rcases z with ⟨c,u⟩
    rw [totalCode,form]
    apply At.plus _ (ih fun b hb => h b (by simp [hb]))
    apply At.scaled
    unfold adjusted weight
    rw [← List.sum_map_mul_left]
    exact At.sum (fun a ha => decode_block M xs ys i j t.n a
      (List.all_eq_true.mp (h (c,u) (by simp)) a ha))

def coefficient (p : Panel) (m : ℕ) :=
  ((group p m).map fun z => form (adjusted M xs ys i j z.t) z.l).sum

theorem decode_original (p : Panel) (m : ℕ) (h : (group p m).all checked = true) :
    At (lookup M xs ys i j) (original p m) 0 (coefficient M xs ys i j p m) :=
  At.sum fun z hz => decode_linear M xs ys i j z.t z.l
    (List.all_eq_true.mp (List.all_eq_true.mp h z hz))

def polynomial (N : ℝ) : List ℤ → ℝ
  | [] => 0
  | a::l => a + N * polynomial N l

def lineValue (l : Line) :=
  (l.map fun z => polynomial (51+M) z.2 * axisFn M xs i 18 z.1).sum

def sparseValue (s : MatrixData) :=
  (s.map fun z => lineValue M xs i z.2 * axisFn M ys j 14 z.1).sum

theorem decode_poly (N : ℝ) (X Y : ℕ → ℝ) (x y n : ℕ) (l : List ℤ)
    (hx : x < 108) (hn : n+l.length ≤ 10) :
    At (readKey N X Y) (polyCode l) (key n x y) (N^n * polynomial N l * X x * Y y) := by
  induction l generalizing n with
  | nil => simpa [polynomial,polyCode] using At.emptyCode (readKey N X Y) (key n x y)
  | cons a l ih =>
    rw [List.length_cons] at hn
    have h := ih (n+1) (by omega)
    rw [show key (n+1) x y = key n x y+1 by unfold key; omega] at h
    rw [polyCode,polynomial]
    convert ((read_key N X Y (n := n) (y := y) (by omega) hx).scaled a).plus
      (At.move (d := 1) h) using 1
    ring

theorem decode_line (y : ℕ) (l : Line) (hl : ∀ a ∈ l, a.1 < 108 ∧ a.2.length ≤ 10) :
    At (lookup M xs ys i j) (lineCode l) (1080*y)
      (lineValue M xs i l * axisFn M ys j 14 y) := by
  unfold lineValue
  rw [← List.sum_map_mul_right]
  apply At.sum
  intro a ha
  apply At.move
  have h := decode_poly (51+M) (axisFn M xs i 18) (axisFn M ys j 14) a.1 y 0 a.2
    (hl a ha).1 (by simpa using (hl a ha).2)
  simpa [lookup,key,add_comm] using h

theorem decode_data (s : MatrixData) (h : bounded s = true) :
    At (lookup M xs ys i j) (packed s) 0 (sparseValue M xs ys i j s) := by
  simp only [bounded,List.all_eq_true,decide_eq_true_eq] at h
  apply At.sum
  intro a ha
  apply At.move
  rw [zero_add]
  exact decode_line M xs ys i j _ _ (h a ha)

theorem match_sound {p : Panel} {m : ℕ} {s : MatrixData} (h : matchData p m s = true) :
    coefficient M xs ys i j p m = sparseValue M xs ys i j s := by
  simp only [matchData,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨u,hu,e⟩ := decode_original M xs ys i j p m h.1.1.1
  obtain ⟨v,hv,r⟩ := decode_data M xs ys i j s h.1.1.2
  exact e.symm.trans ((hu.unique hv h.2 h.1.2).trans r)

end
end FormalChemResearch.RefinedBMV.Stream
