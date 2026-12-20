import BoxFullCacheData
namespace RefinedBMV.AllNCubic.Interior
open Finset

structure BoxIndexedSource (s : List BoxAtom) where
  terms : List BoxAxisIndex
  beta : ℕ → BoxQLabel
  q : ℕ → BoxQLabel
  decodes : terms.map (fun a => a.decode beta q) = s
  rates : ∀ a ∈ terms, 0≤(beta a.beta).thirds ∧ 0≤(q a.q).thirds

def boxSparseDot (as : List BoxAxisIndex) (f : BoxAxisIndex → ℤ) (q : ℕ → ℤ) : ℤ :=
  ∑ j ∈ (as.map BoxAxisIndex.q).toFinset,
    let v := (as.map (fun a => if a.q=j then f a else 0)).sum
    if v=0 then 0 else v*q j

def BoxIndexedSource.wholeRow {s} (S : BoxIndexedSource s) (b : ℤ) (kb lb stride k : ℕ) : ℤ :=
  boxSparseDot S.terms (fun a => a.weight*b^a.eps*(S.beta a.beta).whole kb k b)
    (fun j => (S.q j).wholeQ lb stride b)

def BoxIndexedSource.wholeTotal {s} (S : BoxIndexedSource s) (kb lb kmax : ℕ) : ℤ :=
  boxSparseDot S.terms
    (fun a => |a.weight| * ∑ i ∈ range (kmax+1), (S.beta a.beta).whole kb i (-1))
    (fun j => (S.q j).wholeNorm lb)

end RefinedBMV.AllNCubic.Interior
