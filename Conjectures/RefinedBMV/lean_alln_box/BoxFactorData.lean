import BoxTileBinding
import BoxIntegerMass

namespace RefinedBMV.AllNCubic.Interior
open Finset
noncomputable section

structure BoxFactorData (s : List BoxAtom) (c : BoxSeedLayout) (charge : BoxScalarTable)
    (wk wn wu wm : ℕ) where
  signed : Array ℤ
  kept : Array ℤ
  norms : Array ℤ
  upper : Array ℤ
  masses : Array ℤ
  sumNorm : Array ℤ
  sumUpper : Array ℤ
  sumKept : Array ℤ
  sumMass : Array ℤ
  width : 0<c.sourceWidth
  stride : c.degree<c.sourceStride
  noOverlap : ∀ a ∈ s, 2*c.degree+a.epsDegree<c.sourceStride
  rates : ∀ a ∈ s, 0≤a.betaThirds ∧ 0≤a.qThirds
  raised : ∀ k l, 0≤charge k l
  checked : ∀ k≤c.betaCap,
    (c.groupMass s k < c.sourceBase/2 ∧ c.makeRow s k = signed[k]?.getD 0) ∧
    (c.normRow s k wn (fun _ _ => 0) = norms[k]?.getD 0 ∧
      c.normRow s k wu charge = upper[k]?.getD 0 ∧
      c.normRow s k 0 (fun _ _ => 0) = sumNorm[k]?.getD 0 ∧ c.normRow s k 0 charge = sumUpper[k]?.getD 0) ∧
    (({c with jetWidth := wk}:BoxSeedLayout).makeMajorRow s k = kept[k]?.getD 0 ∧
      ({c with jetWidth := 0}:BoxSeedLayout).makeMajorRow s k = sumKept[k]?.getD 0) ∧
    (boxHorner ((1 <<< wm:ℕ):ℤ) (c.qCap+1) (boxMassUpper s c.betaCap c.qCap c.precision k) = masses[k]?.getD 0 ∧
      boxHorner 1 (c.qCap+1) (boxMassUpper s c.betaCap c.qCap c.precision k) = sumMass[k]?.getD 0)

def BoxFactorData.signedTable {s c δ wk wn wu wm} (F : BoxFactorData s c δ wk wn wu wm) :
    BoxPackedTable (boxInputNumbers s c.betaCap c.qCap c.precision c.degree δ).signed
      c.betaCap c.qCap c.degree c.jetStride c.jetWidth :=
  boxCertifiedSigned c s F.signed F.sumNorm F.width F.stride F.noOverlap
    (fun k hk => (F.checked k hk).1.1) (fun k hk => (F.checked k hk).1.2)
    (fun k hk => (F.checked k hk).2.1.2.2.1)

def BoxFactorData.keptTable {s c δ wk wn wu wm} (F : BoxFactorData s c δ wk wn wu wm) :
    BoxPackedTable (boxInputNumbers s c.betaCap c.qCap c.precision c.degree δ).kept
      c.betaCap c.qCap c.degree c.jetStride wk := by
  let C : BoxSeedLayout := {c with jetWidth := wk}
  apply boxCertifiedKept C s F.kept F.sumKept F.width F.stride
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    exact F.noOverlap z hz
  · intro k hk
    rw [box_grouped_raw_mass,box_major_raw_mass]
    exact (box_grouped_raw_mass c s k) ▸ (F.checked k hk).1.1
  · exact fun k hk => (F.checked k hk).2.2.1.1
  · exact fun k hk => (F.checked k hk).2.2.1.2
  · intro k hk l hl j _
    exact box_integer_major_seed_nonneg s _ _ _ k l j hk hl F.rates

private def signedNorm (s : List BoxAtom) (c : BoxSeedLayout) (δ : BoxScalarTable) (k l : ℕ) : ℤ :=
  (∑ j ∈ range (c.degree+1), |boxSeed s c.betaCap c.qCap c.precision k l j|)+(c.degree+1:ℕ)*δ k l

private theorem norm_pos (s : List BoxAtom) (c : BoxSeedLayout) (δ : BoxScalarTable)
    (hd : ∀ k l, 0≤δ k l) (k l : ℕ) : 0 ≤ signedNorm s c δ k l := by
  unfold signedNorm
  exact add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (mul_nonneg (by positivity) (hd k l))

private def normTable {s c δ wk wn wu wm} (F : BoxFactorData s c δ wk wn wu wm)
    (charge : BoxScalarTable) (w : ℕ) (rows sums : Array ℤ) (hc : ∀ k l, 0≤charge k l)
    (hrow : ∀ k≤c.betaCap, c.normRow s k w charge=rows[k]?.getD 0)
    (hsum : ∀ k≤c.betaCap, c.normRow s k 0 charge=sums[k]?.getD 0) :
    BoxPackedTable (boxLiftScalar (signedNorm s c charge)) c.betaCap c.qCap 0 1 w := by
  apply boxCertifiedScalar _ _ _ _ rows sums
  · intro k hk
    exact (box_norm_row_sound c s k w charge F.width F.stride F.noOverlap (F.checked k hk).1.1).symm.trans (hrow k hk)
  · intro k hk
    have H := box_norm_row_sound c s k 0 charge F.width F.stride F.noOverlap (F.checked k hk).1.1
    rw [hsum k hk] at H
    change (∑ l ∈ range (c.qCap+1), |signedNorm s c charge k l|) ≤ _
    simp_rw [abs_of_nonneg (norm_pos s c charge hc k _)]
    exact (le_of_eq (by simpa [box_horner_sum,signedNorm] using H.symm))

def BoxFactorData.lowerTable {s c δ wk wn wu wm} (F : BoxFactorData s c δ wk wn wu wm) :
    BoxPackedTable (boxLiftScalar (boxInputNumbers s c.betaCap c.qCap c.precision c.degree δ).norm)
      c.betaCap c.qCap 0 1 wn := by
  have e : signedNorm s c (fun _ _ => 0) = (boxInputNumbers s c.betaCap c.qCap c.precision c.degree δ).norm := by
    funext k l; simp [signedNorm,boxInputNumbers]
  let T := normTable F (fun _ _ => 0) wn F.norms F.sumNorm (fun _ _ => le_refl _)
    (fun k hk => (F.checked k hk).2.1.1) (fun k hk => (F.checked k hk).2.1.2.2.1)
  refine ⟨F.norms,∑ i ∈ range (c.betaCap+1), F.sumNorm[i]?.getD 0,?_,?_⟩
  · intro k hk; rw [←e]; exact T.linked k hk
  · rw [←e]; exact T.bounded

def BoxFactorData.upperTable {s c δ wk wn wu wm} (F : BoxFactorData s c δ wk wn wu wm) :
    BoxPackedTable (boxLiftScalar (boxInputNumbers s c.betaCap c.qCap c.precision c.degree δ).upperNorm)
      c.betaCap c.qCap 0 1 wu :=
  normTable F δ wu F.upper F.sumUpper F.raised (fun k hk => (F.checked k hk).2.1.2.1)
    (fun k hk => (F.checked k hk).2.1.2.2.2)

def BoxFactorData.massTable {s c δ wk wn wu wm} (F : BoxFactorData s c δ wk wn wu wm) :
    BoxPackedTable (boxLiftScalar (boxInputNumbers s c.betaCap c.qCap c.precision c.degree δ).mass)
      c.betaCap c.qCap 0 1 wm := by
  apply boxCertifiedScalar _ _ _ _ F.masses F.sumMass
  · intro k hk
    have H := (F.checked k hk).2.2.2.1
    simpa only [boxInputNumbers] using H
  · intro k hk
    have H := (F.checked k hk).2.2.2.2
    simp only [box_horner_sum,one_pow,mul_one] at H
    simpa [boxInputNumbers,abs_of_nonneg (box_integer_mass_upper_nonneg s _ _ _ k _ F.rates)] using H.le

end
end RefinedBMV.AllNCubic.Interior
