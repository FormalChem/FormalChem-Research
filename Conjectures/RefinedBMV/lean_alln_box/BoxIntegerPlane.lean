import BoxKernelData
namespace RefinedBMV.AllNCubic.Interior
open Finset

abbrev BoxScalarTable := ℕ → ℕ → ℤ
abbrev BoxIntegerTable := ℕ → ℕ → ℕ → ℤ

def boxScalarProduct (a b : BoxScalarTable) (k l : ℕ) : ℤ :=
  ∑ i ∈ range (k+1), ∑ j ∈ range (l+1), a i j*b (k-i) (l-j)

def boxScalarTriple (g h : BoxScalarTable) := boxScalarProduct (boxScalarProduct g g) h

def boxJetProduct (a b : BoxIntegerTable) (k l j : ℕ) : ℤ :=
  ∑ i ∈ range (k+1), ∑ z ∈ range (l+1), ∑ t ∈ range (j+1), a i z t * b (k-i) (l-z) (j-t)

def boxJetTriple (g h : BoxIntegerTable) := boxJetProduct (boxJetProduct g g) h

structure BoxInputNumbers where
  signed : BoxIntegerTable
  kept : BoxIntegerTable
  mass : BoxScalarTable
  norm : BoxScalarTable
  upperNorm : BoxScalarTable

def boxInputNumbers (s : List BoxAtom) (kb lb prec d : ℕ) (delta : BoxScalarTable) : BoxInputNumbers :=
  let signed := boxSeed s kb lb prec
  let norm := fun k l => ∑ j ∈ range (d+1), |signed k l j|
  ⟨signed,boxMajorSeed s kb lb prec,boxMassUpper s kb lb prec,norm,
    fun k l => norm k l+(d+1:ℕ)*delta k l⟩

def boxOutputJet (g h p q : BoxInputNumbers) (k l : ℕ) : ℕ → ℤ :=
  fun j => boxJetTriple g.signed h.signed k l j - boxJetTriple p.signed q.signed k l j

def boxOutputError (g h p q : BoxInputNumbers) (d k l : ℕ) : ℤ :=
  let norm (f : BoxInputNumbers → BoxScalarTable) :=
    boxScalarTriple (f g) (f h) k l+boxScalarTriple (f p) (f q) k l
  norm BoxInputNumbers.upperNorm - norm BoxInputNumbers.norm + norm BoxInputNumbers.mass -
    ∑ j ∈ range (d+1), (boxJetTriple g.kept h.kept k l j+boxJetTriple p.kept q.kept k l j)

end RefinedBMV.AllNCubic.Interior
