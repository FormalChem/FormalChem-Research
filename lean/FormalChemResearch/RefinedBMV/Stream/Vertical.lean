module

public import FormalChemResearch.RefinedBMV.Stream.Horizontal

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Stream
open Radix Newton

def deposit (y : ℕ) (w : ℤ) : List ℕ → List ℤ → List ℤ
  | a::rs, u::us => (w+u) :: if y == a then us else deposit y (w*((y:ℤ)-a)) rs us
  | _,ts => ts
def sweep (B : ℕ) (ys : List ℕ) : Slice → List ℤ
  | [] => List.replicate ys.length 0
  | (y,l)::s => if l == 0 then sweep B ys s else deposit (rate B (ix 14 y)) l ys (sweep B ys s)

theorem deposit_length (y : ℕ) (w : ℤ) (rs : List ℕ) (l : List ℤ) :
    (deposit y w rs l).length = l.length := by
  induction rs generalizing w l with
  | nil => cases l <;> rfl
  | cons a rs ih =>
    cases l with
    | nil => rfl
    | cons u us =>
      rw [deposit,List.length_cons,List.length_cons]
      split <;> simp [ih]

theorem sweep_length (B : ℕ) (ys : List ℕ) (s : Slice) :
    (sweep B ys s).length = ys.length := by
  induction s with
  | nil => exact List.length_replicate
  | cons a s ih =>
    rw [sweep]
    split <;> simp [deposit_length,ih]

def nth (l : List ℤ) (j : ℕ) := l[j]?.getD 0

theorem deposit_nth (y : ℕ) (w : ℤ) (rs : List ℕ) (l : List ℤ) (j : ℕ)
    (hl : l.length = rs.length) (hj : j < rs.length) :
    nth (deposit y w rs l) j = w * product y (rs.take j) + nth l j := by
  induction rs generalizing w l j with
  | nil => simp at hj
  | cons a rs ih =>
    cases l with
    | nil => simp at hl
    | cons u l =>
      cases j with
      | zero => simp [deposit,nth,product]
      | succ j =>
        simp only [List.length_cons, Nat.succ.injEq,Nat.succ_lt_succ_iff] at hl hj
        rw [deposit,List.take_succ_cons,product]
        split
        · simp [nth]
        · change nth (deposit y (w*((y:ℤ)-a)) rs l) j = _ + nth l j
          rw [ih _ _ _ hl hj,mul_assoc]

theorem sweep_step (B : ℕ) (rs : List ℕ) (s : Slice) (y : ℕ) (w : ℤ)
    (j : ℕ) (hj : j < rs.length) :
    nth (sweep B rs ((y,w)::s)) j =
      w * product (rate B (ix 14 y)) (rs.take j) + nth (sweep B rs s) j := by
  rw [sweep]
  split
  · rename_i h
    simp [eq_of_beq h]
  · exact deposit_nth _ _ _ _ _ (sweep_length _ _ _) hj

def stream (bits : ℕ) (ys : Axis) (s : Slice) :=
  sweep (base bits) (ys.map (rate (base bits))) s

theorem sweep_bound (f : Format) (M : ℝ) (xs ys : Axis) (i j : ℕ) (s : MatrixData)
    (hx : xs.all small = true) (hy : ys.all small = true) (hj : j < ys.length)
    (hs : ∀ z ∈ s, small (ix 14 z.1) = true ∧
      ∀ a ∈ z.2, small (ix 18 a.1) = true ∧ a.2.length ≤ 10) :
    Bound f M (nth (stream f.bits ys (row (base f.bits) (xs.take i) s)) j)
      (sparseValue M xs ys i j s) (i+10+j) (budget s * 1024^(i+j)) := by
  induction s with
  | nil =>
    have h : j < (ys.map (rate (base f.bits))).length := by simpa using hj
    simp only [stream,row,List.map_nil,sweep,nth,List.getElem?_replicate,h,ite_true,
      Option.getD_some,sparseValue,List.sum_nil]
    exact zero_bound _ _ _ _
  | cons a s ih =>
    obtain ⟨ha,hb⟩ := hs a (by simp)
    have ht : (ys.take j).all small = true := List.all_eq_true.mpr fun t h =>
      List.all_eq_true.mp hy t (List.mem_of_mem_take h)
    have g := (horizontal_bound f M xs i a.2 hx hb).mul (product_bound f M ha ht)
    have l : (ys.take j).length = j := List.length_take_of_le hj.le
    rw [l,mul_assoc,← pow_add] at g
    have res := g.add (ih fun z hz => hs z (by simp [hz]))
    simp only [stream,row,List.map_cons,sparseValue,List.sum_cons,budget,add_mul]
    rw [sweep_step _ _ _ _ _ _ (by simpa using hj),← List.map_take]
    simpa only [max_self,axisFn,pivot,← List.map_take,List.map_map,Function.comp_def,
      sparseValue,stream,budget,row] using res

end FormalChemResearch.RefinedBMV.Stream
