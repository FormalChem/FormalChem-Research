module

public import FormalChemResearch.RefinedBMV.Tail.Scale

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Radix

structure Cut where
  k : ℕ
  d : ℕ
  e : ℕ
  rotate : Bool

abbrev Builder := Format → Axis → Axis → List Piece

def inspect (f : Format) (s : Cut) (pieces : List Piece) :=
  (pieces.all fun z => accept f z.p) || box f s.k s.d s.e s.rotate pieces

def testArea (xs ys : Axis) (qs : List Allocation) (b : Builder) (f : Format)
    (plan : ℕ → ℕ → Cut) (r c m n : ℕ) :=
  (List.range m).all fun i => (List.range n).all fun j =>
    inspect f (plan (r+i) (c+j))
      (b f (xs.take (r+i)) (ys.take (c+j)) ++ qs.flatMap (account f (r+i) (c+j)))

def Area (xs ys : Axis) (p : Panel) (qs : List Allocation) (r c h w : ℕ) :=
  ∀ i, r ≤ i → i < h → ∀ j, c ≤ j → j < w → Interior xs ys p qs i j

variable {xs ys : Axis} {p : Panel} {qs : List Allocation} {r c h w : ℕ}

theorem area_sound {b : Builder} (hb : ∀ f x y, b f x y = bundle f x y p)
    {f : Format} {plan : ℕ → ℕ → Cut} {m n : ℕ} (ok : testArea xs ys qs b f plan r c m n = true) :
    Area xs ys p qs r c (r+m) (c+n) := by
  intro i hi he j hj hj'
  have e := List.all_eq_true.mp (List.all_eq_true.mp ok (i-r)
    (List.mem_range.mpr (by omega))) (j-c) (List.mem_range.mpr (by omega))
  simp only [Nat.add_sub_of_le hi,Nat.add_sub_of_le hj,hb,inspect,Bool.or_eq_true] at e
  rcases e with e|e
  · exact interior_direct (f := f) e
  · exact interior_box (f := f) (k := (plan i j).k) (d := (plan i j).d)
      (e := (plan i j).e) (rotate := (plan i j).rotate) e

theorem Area.horizontal {k : ℕ} (a : Area xs ys p qs r c h k) (b : Area xs ys p qs r k h w) :
    Area xs ys p qs r c h w := by
  intro i hi hi' j hj hj'
  rcases lt_or_ge j k with l|l
  · exact a i hi hi' j hj l
  · exact b i hi hi' j l hj'

theorem Area.vertical {k : ℕ} (a : Area xs ys p qs r c k w) (b : Area xs ys p qs k c h w) :
    Area xs ys p qs r c h w := by
  intro i hi hi' j hj hj'
  rcases lt_or_ge i k with l|l
  · exact a i hi l j hj hj'
  · exact b i l hi' j hj hj'

end FormalChemResearch.RefinedBMV.Sweep
