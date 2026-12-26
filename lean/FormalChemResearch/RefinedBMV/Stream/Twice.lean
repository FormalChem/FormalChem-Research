module

public import FormalChemResearch.RefinedBMV.Stream.Vertical
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Stream
open Radix Newton Sweep

def doubled (d b : ℕ) (z : ℤ) : Packed := ⟨2*z,2*b,d,0⟩

/-- Doubling gives even slack, which can be filled with two opposite constants. -/
theorem Bound.twice {f : Format} {M v : ℝ} {z : ℤ} {d b : ℕ} (h : Bound f M z v d b) :
    Represents f (doubled d b z) M 0 (2*v) := by
  obtain ⟨p,h,rfl,hd,hy,hb⟩ := h
  let k := b-p.mass
  have a := atom_rep f M 0 (k:ℤ) 0 0
  have c := atom_rep f M 0 (-(k:ℤ)) 0 0
  have e : Represents f (plus (plus p p) (plus (Radix.atom f k 0 0)
      (Radix.atom f (-(k:ℤ)) 0 0))) M 0 (2*v) := by
    simpa [two_mul] using (h.add h).add (a.add c)
  obtain ⟨ι,s,x,y,g,he,hr,hm,hv⟩ := e
  simp only [plus,Radix.atom,hy,max_self,Nat.max_zero,mul_zero,add_zero,pow_zero,
    mul_one,add_neg_cancel,Int.natAbs_neg,Int.natAbs_natCast] at he hr hm
  refine ⟨ι,s,x,y,g,fun i hi => ⟨(he i hi).1.trans hd,(he i hi).2⟩,?_,?_,hv⟩
  · simpa [doubled,two_mul] using hr
  · rw [← hm]
    simp only [doubled,k]
    omega

def width (xs ys : Axis) := 310 + 10 * (xs.length + ys.length)
def layout (xs ys : Axis) : Format := ⟨width xs ys, xs.length+ys.length+18, 1⟩
def loadAt (i j : ℕ) (z : ℤ) := doubled (i+10+j) (2^128*1024^(i+j)) z

def validRow (xs ys : Axis) (i : ℕ) (s : MatrixData) (l : Slice) :=
  row (base (width xs ys)) (xs.take i) s == l

def Projects (p : Panel) (xs ys : Axis) (i m : ℕ) (l : Slice) :=
  ∀ j < ys.length, ∀ M : ℝ, Represents (layout xs ys)
    (loadAt i j (nth (stream (width xs ys) ys l) j)) M 0 (2*coefficient M xs ys i j p m)

theorem project {p : Panel} {xs ys : Axis} {i m : ℕ} {s : MatrixData} {l : Slice}
    (hs : matchData p m s = true) (hx : xs.all small = true) (hy : ys.all small = true)
    (hc : safe s = true) (hl : validRow xs ys i s l = true) : Projects p xs ys i m l := by
  have he := eq_of_beq hl
  subst l
  simp only [safe,Bool.and_eq_true,List.all_eq_true,Nat.ble_eq] at hc
  intro j hj M
  rw [match_sound M xs ys i j hs]
  exact ((sweep_bound (layout xs ys) M xs ys i j s hx hy hj hc.1).mono le_rfl
    (Nat.mul_le_mul_right _ hc.2)).twice

end FormalChemResearch.RefinedBMV.Stream
