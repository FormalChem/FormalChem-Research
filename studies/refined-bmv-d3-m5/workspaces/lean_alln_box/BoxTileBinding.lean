import BoxPackedTile
import BoxNormRows

namespace RefinedBMV.AllNCubic.Interior
open Finset
noncomputable section

def boxTableFromRows (t : BoxIntegerTable) (kb lb d stride w : ℕ) (rows totals : Array ℤ)
    (h : ∀ k≤kb, rows[k]?.getD 0 = boxOuterEval stride ((1 <<< w:ℕ):ℤ) (boxIntegerOuter d lb t k))
    (hm : ∀ k≤kb, (∑ l ∈ range (lb+1), ∑ j ∈ range (d+1), |t k l j|) ≤ totals[k]?.getD 0) :
    BoxPackedTable t kb lb d stride w where
  rows := rows
  mass := ∑ k ∈ range (kb+1), totals[k]?.getD 0
  linked := h
  bounded := sum_le_sum fun k hk => hm k (by simpa using hk)

def boxCertifiedSigned (c : BoxSeedLayout) (s : List BoxAtom) (rows totals : Array ℤ)
    (hw : 0<c.sourceWidth) (hr : c.degree<c.sourceStride)
    (hd : ∀ a ∈ s, 2*c.degree+a.epsDegree<c.sourceStride)
    (hm : ∀ k≤c.betaCap, c.groupMass s k<c.sourceBase/2)
    (hv : ∀ k≤c.betaCap, c.makeRow s k=rows[k]?.getD 0)
    (hn : ∀ k≤c.betaCap, c.normRow s k 0 (fun _ _ => 0)=totals[k]?.getD 0) :
    BoxPackedTable (boxSeed s c.betaCap c.qCap c.precision) c.betaCap c.qCap c.degree c.jetStride c.jetWidth := by
  apply boxTableFromRows _ _ _ _ _ _ rows totals
  · intro k hk
    exact (hv k hk).symm.trans (box_signed_plane_input c s k hw hr hd (hm k hk))
  · intro k hk
    have h := box_norm_row_sound c s k 0 (fun _ _ => 0) hw hr hd (hm k hk)
    rw [hn k hk] at h
    exact le_of_eq (by simpa [box_horner_sum] using h.symm)

def boxCertifiedKept (c : BoxSeedLayout) (s : List BoxAtom) (rows totals : Array ℤ)
    (hw : 0<c.sourceWidth) (hr : c.degree<c.sourceStride)
    (hd : ∀ a ∈ s.map BoxAtom.majorSigned, 2*c.degree+a.epsDegree<c.sourceStride)
    (hm : ∀ k≤c.betaCap, c.groupMass (s.map BoxAtom.majorSigned) k<c.sourceBase/2)
    (hv : ∀ k≤c.betaCap, c.makeMajorRow s k=rows[k]?.getD 0)
    (hn : ∀ k≤c.betaCap, ({c with jetWidth := 0}:BoxSeedLayout).makeMajorRow s k=totals[k]?.getD 0)
    (hpos : ∀ k≤c.betaCap, ∀ l≤c.qCap, ∀ j≤c.degree, 0≤boxMajorSeed s c.betaCap c.qCap c.precision k l j) :
    BoxPackedTable (boxMajorSeed s c.betaCap c.qCap c.precision) c.betaCap c.qCap c.degree c.jetStride c.jetWidth := by
  apply boxTableFromRows _ _ _ _ _ _ rows totals
  · intro k hk
    exact (hv k hk).symm.trans (box_major_plane_input c s k hw hr hd (hm k hk))
  · intro k hk
    have h := box_make_major_row_sound ({c with jetWidth := 0}:BoxSeedLayout) s k hw hr hd (hm k hk)
    rw [hn k hk] at h
    simp only [Nat.shiftLeft_zero,Nat.cast_one,one_pow,box_horner_sum,mul_one] at h
    rw [h]
    apply sum_le_sum; intro l hl
    apply sum_le_sum; intro j hj
    rw [abs_of_nonneg (hpos k hk l (by simpa using hl) j (by simpa using hj))]

def boxLiftScalar (t : BoxScalarTable) : BoxIntegerTable := fun k l _ => t k l

theorem box_scalar_triple_zero (a b : BoxScalarTable) (k l : ℕ) :
    boxJetTriple (boxLiftScalar a) (boxLiftScalar b) k l 0 = boxScalarTriple a b k l := by
  simp [boxJetTriple,boxScalarTriple,boxJetProduct,boxScalarProduct,boxLiftScalar]

def boxCertifiedScalar (t : BoxScalarTable) (kb lb w : ℕ) (rows totals : Array ℤ)
    (hv : ∀ k≤kb, boxHorner ((1 <<< w:ℕ):ℤ) (lb+1) (t k)=rows[k]?.getD 0)
    (hn : ∀ k≤kb, (∑ l ∈ range (lb+1), |t k l|) ≤ totals[k]?.getD 0) :
    BoxPackedTable (boxLiftScalar t) kb lb 0 1 w := by
  apply boxTableFromRows _ _ _ _ _ _ rows totals
  · intro k hk
    rw [←hv k hk,box_integer_outer_eval]
    simp [boxLiftScalar,boxHorner] 
  · intro k hk
    simpa [boxLiftScalar] using hn k hk

end
end RefinedBMV.AllNCubic.Interior
