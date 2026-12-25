module

public import FormalChemResearch.RefinedBMV.Finite.Correction
public import FormalChemResearch.RefinedBMV.Finite.Transport

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Finite
open Radix Clearing
noncomputable section

def deltaCode (f : Format) (p : Packed) (m : ℕ) :=
  plus (encCode f p m true) (times (constant f (-1)) (encCode f p m false))

theorem delta_rep {f : Format} {p : Packed} {x y a : ℝ} (hp : Represents f p x y (a^5-1))
    (m : ℕ) : Represents f (deltaCode f p m) x y (width a m) := by
  simpa [width,deltaCode,sub_eq_add_neg] using
    (enc_rep hp m true).add ((const_rep f x y (-1)).mul (enc_rep hp m false))

def adjustedCode (f : Format) (n : ℕ) (i : Fin 6) (u : ℕ) :=
  let x := atom f 1 1 0
  let y := atom f 1 0 1
  let v := scaledCode f n u true
  if negative i u then plus v (times (times (constant f ((n+4).choose 4))
    (deltaCode f x (n*(u/10%10+u%10)))) (deltaCode f y (n*(u%10)))) else v

theorem adjusted_rep (f : Format) (n : ℕ) (i : Fin 6) (u : ℕ) (r z : ℝ) :
    Represents f (adjustedCode f n i u) (r^5-1) (z^5-1) (adjusted n r z i u) := by
  have hx : Represents f (atom f 1 1 0) (r^5-1) (z^5-1) (r^5-1) := by
    simpa using atom_rep f (r^5-1) (z^5-1) 1 1 0
  have hy : Represents f (atom f 1 0 1) (r^5-1) (z^5-1) (z^5-1) := by
    simpa using atom_rep f (r^5-1) (z^5-1) 1 0 1
  unfold adjustedCode adjusted
  dsimp only
  split
  · simpa only [Int.cast_natCast] using (scaled_rep f r z n u true).add
      (((const_rep f _ _ ((n+4).choose 4)).mul
        (delta_rep hx (n*(u/10%10+u%10)))).mul (delta_rep hy (n*(u%10))))
  · rw [add_zero]
    exact scaled_rep _ _ _ _ _ _

def reduced (f : Format) (n k : ℕ) (q : Fin 4) :=
  let b := plus (constant f 1) (atom f 1 1 0)
  let c := plus (constant f 1) (atom f 1 0 1)
  let y := power f c k
  let l := atom f 1 1 0
  let m := times b (atom f 1 0 1)
  let e := plus (times b c) (constant f (-1))
  let base := (times (times l (constant f n)) y,times (times m (constant f n)) y,times b c)
  match q with
  | 0 => base
  | 1 => base
  | 2 => (times (times l m) y,times (times m e) y,power f e 2)
  | 3 => (m,l,l)

theorem reduced_rep (f : Format) (n k : ℕ) (q : Fin 4) (r z : ℝ) :
    let P := reduced f n k q
    let a := factors q n (r^5) (z^5) ((z^5)^k)
    Represents f P.1 (r^5-1) (z^5-1) a.1 ∧ Represents f P.2.1 (r^5-1) (z^5-1) a.2.1 ∧
      Represents f P.2.2 (r^5-1) (z^5-1) a.2.2 := by
  have l : Represents f (atom f 1 1 0) (r^5-1) (z^5-1) (r^5-1) := by
    simpa using atom_rep f (r^5-1) (z^5-1) 1 1 0
  have d : Represents f (atom f 1 0 1) (r^5-1) (z^5-1) (z^5-1) := by
    simpa using atom_rep f (r^5-1) (z^5-1) 1 0 1
  have b := (const_rep f _ _ 1).add l
  have c := (const_rep f _ _ 1).add d
  simp only [Int.cast_one,add_sub_cancel] at b c
  have m := b.mul d
  have y := c.pow k
  have e := (b.mul c).add (const_rep f _ _ (-1))
  have h := const_rep f (r^5-1) (z^5-1) n
  simp only [Int.cast_neg,Int.cast_one,← sub_eq_add_neg] at e
  simp only [Int.cast_natCast] at h
  fin_cases q
  · exact ⟨(l.mul h).mul y,(m.mul h).mul y,b.mul c⟩
  · exact ⟨(l.mul h).mul y,(m.mul h).mul y,b.mul c⟩
  · exact ⟨(l.mul m).mul y,(m.mul e).mul y,e.pow 2⟩
  · exact ⟨m,l,l⟩

end
end FormalChemResearch.RefinedBMV.Finite
