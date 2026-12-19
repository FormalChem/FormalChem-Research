import Stage8Universal.Core.LeafDefs

namespace Stage8Universal.Core.Rows
abbrev Row := List Int
abbrev Matrix := List Row

def tab (n : Nat) (f : Nat → Int) : Row := (List.range (n+1)).map f

def Models (n : Nat) (l : Row) (f : Nat → Int) : Prop :=
  l.length = n+1 ∧ ∀ i ≤ n, l[i]? = some (f i)

theorem tab_ok (n : Nat) (f : Nat → Int) : Models n (tab n f) f := by
  constructor
  · simp [tab]
  intro i hi
  rw [tab, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

def linearPass (n : Nat) (l r d : Int) (a : Row) : Row :=
  (List.zipWith Prod.mk (a ++ [0]) (0 :: a)).mapIdx fun k pair =>
    ((n+1-k : Nat)*l*pair.1 + (k:Int)*r*pair.2) / (((n+1:Nat):Int)*d)

theorem linearPass_ok {n : Nat} {a : Row} {f : Nat → Int} (h : Models n a f)
    (l r d : Int) : Models (n+1) (linearPass n l r d a) (linear n l r d f) := by
  obtain ⟨ha,hf⟩ := h
  constructor
  · simp [linearPass,ha]
  intro i hi
  have prev : (0 :: a)[i]? = some (atPrev f i) := by
    cases i with
    | zero => rfl
    | succ j => exact hf j (by omega)
  unfold linearPass
  rw [List.getElem?_mapIdx, List.getElem?_zipWith, prev]
  by_cases e : i = n+1
  · subst i
    rw [List.getElem?_append_right (by omega), ha, Nat.sub_self]
    simp only [List.getElem?_cons_zero, Option.map_some, linear,linearNum,Nat.sub_self,
      Int.natCast_zero, Int.zero_mul, Int.zero_add]
  · rw [List.getElem?_append_left (by omega), hf i (by omega)]
    rfl

def clear (n : Nat) (b : Box) (a : Row) : Nat → Row
  | 0 => a
  | k+1 => linearPass (n+k) b.u b.v b.v (clear n b a k)

theorem clear_ok {n : Nat} {a : Row} {f : Nat → Int} (h : Models n a f)
    (b : Box) (k : Nat) : Models (n+k) (clear n b a k) (clearDirect n b f k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact linearPass_ok ih _ _ _

def halfRow (a : Row) : Row := List.zipWith (fun x y => (x+y)/2) a a.tail

theorem halfRow_ok {n : Nat} {a : Row} {f : Nat → Int} (h : Models (n+1) a f) :
    Models n (halfRow a) (halve f) := by
  constructor
  · simp [halfRow,h.1]
  intro i hi
  rw [halfRow,List.getElem?_zipWith,List.getElem?_tail,h.2 i (by omega),h.2 (i+1) (by omega)]
  rfl

def edge (right : Bool) : Nat → Row → Row
  | 0, a => [a[0]?.getD 0]
  | n+1, a => (a[if right then n+1 else 0]?.getD 0) :: edge right n (halfRow a)

theorem midpoint_step (f : Nat → Int) (k : Nat) :
    midpoint (halve f) k = midpoint f (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg halve ih

theorem edge_ok (right : Bool) {n : Nat} {a : Row} {f : Nat → Int} (h : Models n a f) :
    Models n (edge right n a) (fun i => midpoint f i (if right then n-i else 0)) := by
  induction n generalizing a f with
  | zero =>
    refine ⟨rfl,?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    simp [edge,h.2 0 (by omega),midpoint]
  | succ n ih =>
    have ih' := ih (halfRow_ok h)
    constructor
    · rw [edge, List.length_cons, ih'.1]
    intro i hi
    rw [edge]
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, h.2 _ (by split <;> omega)]
      rfl
    | succ i =>
      rw [List.getElem?_cons_succ, ih'.2 i (by omega)]
      simp only [midpoint_step,Nat.succ_sub_succ]

def subdivide (n : Nat) (a : Row) (right : Bool) :=
  if right then (edge true n a).reverse else edge false n a

theorem subdivide_ok {n : Nat} {a : Row} {f : Nat → Int} (h : Models n a f)
    (right : Bool) : Models n (subdivide n a right) (Core.subdivide n f right) := by
  cases right with
  | false => exact edge_ok false h
  | true =>
    have e := edge_ok true h
    refine ⟨by simp [subdivide,e.1],?_⟩
    intro i hi
    simp only [subdivide, Core.subdivide, ↓reduceIte]
    rw [List.getElem?_reverse (by rw [e.1]; omega), e.1, Nat.add_sub_cancel,
      e.2 (n-i) (by omega)]
    simp only [↓reduceIte, Nat.sub_sub_self hi]

/-- Outside the tabulated range the original function gives the same
    extension as the analytic definitions. -/
def view (a : Row) (f : Nat → Int) (i : Nat) := a[i]?.getD (f i)

theorem view_eq {a : Row} {n : Nat} {f : Nat → Int} (h : Models n a f) : view a f = f := by
  funext i
  by_cases hi : i ≤ n
  · rw [view, h.2 i hi]; rfl
  · rw [view, List.getElem?_eq_none (by rw [h.1]; omega)]; rfl

def matrix (m n : Nat) (a : Table) : Matrix := (List.range (m+1)).map (fun i => tab n (a i))

def cache (m n : Nat) (a : Table) (i : Nat) :=
  view (((matrix m n a)[i]?).getD []) (a i)

theorem cache_eq (m n : Nat) (a : Table) : cache m n a = a := by
  funext i
  unfold cache matrix
  rw [List.getElem?_map]
  by_cases hi : i < m+1
  · rw [List.getElem?_range hi]
    exact view_eq (tab_ok n (a i))
  · rw [List.getElem?_eq_none (by simp; omega)]
    funext j
    simp [view]

def base (n err : Nat) (box : Box) (g : Table) : Table :=
  let h := cache n (n+1) fun j i => linear n (Q-(box.r:Int)) (Q-(box.t:Int)) Q
    (fun k => -(g k j + B + err)) i
  let f := cache (n+2) n fun i j =>
    linear (n+1) (Q+(box.r:Int)) (Q+(box.t:Int)) Q (h j) i
  cache (n+2) (n+1) fun i j =>
    let z := linearNum n (if box.inv then box.u else Q) (if box.inv then box.v else Q) (f i) j
    let q := (n+1)*Q
    let m := if box.inv then q else (n+1-j)*box.u+j*box.v
    (3*z + 2*(B:Int)*m) / (3*(q:Int))

theorem base_eq (n err : Nat) (box : Box) (g : Table) : base n err box g = Core.base n err box g := by
  unfold base
  simp only [cache_eq]
  rfl

def cut (n : Nat) (f : Nat → Int) (s : Bool) :=
  view (subdivide n (tab n f) s) (Core.subdivide n f s)

theorem cut_eq (n : Nat) (f : Nat → Int) (s : Bool) :
    cut n f s = Core.subdivide n f s :=
  view_eq (subdivide_ok (tab_ok n f) s)

def split (n : Nat) (a : Table) (v s : Bool) : Table :=
  cache (n+2) (n+1) (if v then fun i => cut (n+1) (a i) s
    else fun i j => cut (n+2) (fun k => a k j) s i)

theorem split_eq (n : Nat) (a : Table) (v s : Bool) : split n a v s = Core.split n a v s := by
  simp only [split, Core.split, cache_eq, cut_eq]

def nonnegative (m n : Nat) (a : Table) :=
  (matrix m n a).all fun row => row.all fun z => decide (0 ≤ z)

private theorem all_range (p : Nat → Bool) (n : Nat) :
    (List.range n).all p = every p n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, List.all_append, every, ih]

theorem nonnegative_eq (m n : Nat) (a : Table) :
    nonnegative m n a = Core.nonnegative m n a := by
  simp only [nonnegative, Core.nonnegative, matrix, tab, List.all_map, Function.comp_def, all_range]

def compareProfile (n : Nat) (b : Box) (a h : Table) : Bool :=
  let r := n+2
  let k := if b.inv then 0 else 8
  let s := n+1+k
  let d := if b.inv then 9 else 8
  let tmp := cache r d fun i j => elevateSum r 10 (fun l => h l j) i 11 / (binom r 10 : Int)
  let line (i : Nat) := view (clear (n+1) b (tab (n+1) (a i)) k) (clearDirect (n+1) b (a i) k)
  decide (10 ≤ r ∧ d ≤ s ∧ 0 < b.v) &&
    nonnegative r s (fun i j => line i j * (binom s d : Int) + elevateSum s d (tmp i) j (d+1))

theorem compareProfile_eq (n : Nat) (b : Box) (a h : Table) :
    compareProfile n b a h = Core.compareProfile n b a h := by
  have e (i k : Nat) : view (clear (n+1) b (tab (n+1) (a i)) k) (clearDirect (n+1) b (a i) k) =
      clearDirect (n+1) b (a i) k := view_eq (clear_ok (tab_ok _ _) b k)
  simp only [compareProfile, Core.compareProfile, cache_eq, nonnegative_eq, e]

end Stage8Universal.Core.Rows
