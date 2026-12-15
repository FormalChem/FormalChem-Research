import SparseSpectrum
import PackedQuintic

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 1600000

def signedForm : ℤ → Form
  | .ofNat n => .lit n
  | .negSucc n => .neg (.lit (n+1))

theorem signedForm_val (f : Format) (z : Coord) (a : ℤ) :
    (signedForm a).val f z = a := by
  cases a <;> simp [signedForm, Form.val]

def degreeForm (j : ℕ) : Form := if j = 51 then 51 + Form.X else .lit j

def rateForm (r : Rate) : Form := .add (.times r.1 .X) (.lit r.2)

def product : List Form → Form
  | [] => 1
  | a :: as => a * product as

def falling (rs : List Rate) (a : Form) (k : ℕ) :=
  product ((rs.take k).map (fun r => a - rateForm r))

theorem product_val (f : Format) (i : Coord) (l : List Form) :
    (product l).val f i = (l.map (Form.val f i)).prod := by
  induction l with
  | nil => simp [product, Form.val]
  | cons a l ih =>
    rw [product, List.map_cons, List.prod_cons, ← ih]
    rfl

theorem falling_val (f : Format) (M : ℝ) (rs : List Rate) (a : Form) (k : ℕ) :
    (falling rs a k).val f ⟨M,0⟩ =
      factor (rs.map (rateValue M)) (a.val f ⟨M,0⟩) k := by
  simp only [falling, product_val, factor, ← List.map_take, List.map_map]
  simp only [Function.comp_def, sub_eq_add_neg]
  rfl

theorem degreeForm_val (f : Format) (M : ℝ) (j : ℕ) :
    (degreeForm j).val f ⟨M,0⟩ = order j M := by
  unfold degreeForm order
  split <;> simp [Form.val]

def combine (n : Form) (t b : ℕ) : Form :=
  .add (.times t n) (.lit (5*b))

def term (r : Record) (stage i j : ℕ) (a : Index) (z : ℤ) : Entry :=
  let n := degreeForm stage
  let x := falling r.xs (combine n a.x a.b) i
  let y := falling r.ys (combine n a.y a.c) j
  ⟨⟨a.s,a.v,a.deg-a.s-a.v⟩,signedForm z * n^a.n * x * y⟩

theorem term_val (f : Format) (M s v w : ℝ) (r : Record) (stage i j : ℕ)
    (a : Index) (z : ℤ) :
    Entry.value f M s v w (term r stage i j a z) =
      let n := order stage M
      (z:ℝ) * (a.weight ⟨n,s,v,w⟩ *
        (factor (r.xs.map (rateValue M)) (a.point n).1 i *
         factor (r.ys.map (rateValue M)) (a.point n).2 j)) := by
  have vm (x y : Form) : (x*y).val f ⟨M,0⟩ = x.val f ⟨M,0⟩ * y.val f ⟨M,0⟩ := rfl
  have vp (x : Form) (k : ℕ) : (x^k).val f ⟨M,0⟩ = x.val f ⟨M,0⟩ ^ k := rfl
  have vc (t b : ℕ) : (combine (degreeForm stage) t b).val f ⟨M,0⟩ =
      t * order stage M + 5 * (b:ℝ) := by
    simp [combine, Form.val, degreeForm_val]
  simp only [Entry.value, term, vm, vp, signedForm_val, degreeForm_val, falling_val, vc,
    Index.weight, Index.point, Powers.eval]
  ring

def projection (q : Chart) (k : BoundaryIndex) (stage i j : ℕ) :=
  let r := selectRecord (tables q k) stage
  (spectrumList q k).map (fun a =>
    term r stage i j (Index.read a.1) a.2)

theorem projection_val (q : Chart) (k : BoundaryIndex) (stage i j : ℕ)
    (f : Format) (M s v w : ℝ) :
    let r := selectRecord (tables q k) stage
    value f M s v w (projection q k stage i j) =
      pivot (r.xs.map (rateValue M)) (r.ys.map (rateValue M))
        (atomList (source q k (order stage M) s v w)) i j := by
  intro r
  let g := fun a : ℝ × ℝ =>
    factor (r.xs.map (rateValue M)) a.1 i * factor (r.ys.map (rateValue M)) a.2 j
  let z : Values := ⟨order stage M,s,v,w⟩
  rw [observe_pivot, ← spectrumList_eq q k z g]
  unfold value projection
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  exact fun a _ => term_val f M s v w r stage i j (Index.read a.1) a.2

end RefinedBMV.Phase7H.Newton.Code
