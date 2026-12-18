import BoxNormRows
import BoxJetInputRows
import BoxHardQErrorSources

namespace RefinedBMV.AllNCubic.Interior
open Finset

private theorem beta_zero (cap k i : ℕ) (hk : k≠0) : boxAxisInt 0 cap k 0 0 i=0 := by
  cases i with
  | zero => simp [boxAxisInt,boxStepPower,zero_pow hk,hk]
  | succ i =>
    by_cases h : i+1≤k <;> simp [boxAxisInt,boxStepPower,h]

theorem box_q_zero_mass (c : BoxSeedLayout) (k : ℕ) (hk : k≠0) : c.groupMass boxInputQ k=0 := by
  rw [box_grouped_raw_mass]
  simp [boxBoundRaw,boxInputQ,BoxAtom.rawMass,boxAxisMass,beta_zero _ k _ hk]

theorem box_q_empty_signed (c : BoxSeedLayout) (k : ℕ) (hk : k≠0)
    (hw : 0<c.sourceWidth) (hr : c.degree<c.sourceStride)
    (hd : ∀ a ∈ boxInputQ, 2*c.degree+a.epsDegree<c.sourceStride) (hb : 0<c.sourceBase/2) :
    c.makeRow boxInputQ k=0 := by
  rw [box_make_row_sound c boxInputQ k hw hr hd (by rw [box_q_zero_mass c k hk];exact hb)]
  simp [box_horner_sum,box_q_seed_support _ _ _ k _ _ (Or.inl hk)]

theorem box_q_empty_norm (c : BoxSeedLayout) (k w : ℕ) (hk : k≠0)
    (δ : BoxScalarTable) (hδ : ∀ l, δ k l=0)
    (hw : 0<c.sourceWidth) (hr : c.degree<c.sourceStride)
    (hd : ∀ a ∈ boxInputQ, 2*c.degree+a.epsDegree<c.sourceStride) (hb : 0<c.sourceBase/2) :
    c.normRow boxInputQ k w δ=0 := by
  rw [box_norm_row_sound c boxInputQ k w δ hw hr hd (by rw [box_q_zero_mass c k hk];exact hb)]
  simp [box_horner_sum,box_q_seed_support _ _ _ k _ _ (Or.inl hk),hδ]

theorem box_q_empty_major (c : BoxSeedLayout) (k : ℕ) (hk : k≠0)
    (hw : 0<c.sourceWidth) (hr : c.degree<c.sourceStride)
    (hd : ∀ a ∈ boxInputQ, 2*c.degree+a.epsDegree<c.sourceStride) (hb : 0<c.sourceBase/2) :
    c.makeMajorRow boxInputQ k=0 := by
  have eqn : boxInputQ.map BoxAtom.majorSigned=boxInputQ := by decide +kernel
  rw [box_make_major_row_sound c boxInputQ k hw hr (by rw [eqn]; exact hd)
    (by rw [eqn,box_q_zero_mass c k hk];exact hb)]
  simp [box_horner_sum,box_q_major_seed_support _ _ _ k _ _ (Or.inl hk)]

theorem box_q_empty_total (c : BoxSeedLayout) (k : ℕ) (hk : k≠0) (b : ℤ) :
    boxHorner b (c.qCap+1) (boxMassUpper boxInputQ c.betaCap c.qCap c.precision k)=0 := by
  simp [box_horner_sum,box_q_mass_support _ _ _ k _ hk]

end RefinedBMV.AllNCubic.Interior
