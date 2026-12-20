import BoxFastSourceData

namespace RefinedBMV.AllNCubic.Interior

/-- Axis words used by a single beta row, including the two independent mass bounds. -/
structure BoxRowAxes {s} (S : BoxIndexedSource s) (c : BoxSeedLayout) (k : ℕ) where
  betaWords : Array ℤ
  betaMasses : Array ℤ
  qWords : Array ℤ
  qMasses : Array ℤ
  linkedBeta : ∀ a ∈ S.terms, (S.beta a.beta).jet c.betaCap k c.degree c.sourceBase = betaWords[a.beta]?.getD 0 ∧
    (S.beta a.beta).mass c.betaCap k c.degree = betaMasses[a.beta]?.getD 0
  linkedQ : ∀ a ∈ S.terms, (S.q a.q).qJet c.qCap c.degree c.sourceStride c.sourceBase = qWords[a.q]?.getD 0 ∧
    (S.q a.q).qMass c.qCap c.degree = qMasses[a.q]?.getD 0

def BoxRowAxes.packed {s S c k} (A : @BoxRowAxes s S c k) (major : Bool) : ℤ :=
  boxIndexPack (if major then S.terms.map BoxAxisIndex.majorSigned else S.terms) c.sourceBase
    (fun i => A.betaWords[i]?.getD 0) (fun j => A.qWords[j]?.getD 0)

def BoxRowAxes.mass {s S c k} (A : @BoxRowAxes s S c k) : ℤ :=
  boxIndexMass S.terms (fun i => A.betaMasses[i]?.getD 0) (fun j => A.qMasses[j]?.getD 0)

theorem box_row_at_mass {s S c k} (A : @BoxRowAxes s S c k) :
    c.groupMass s k=A.mass := by
  rw [box_grouped_raw_mass,BoxRowAxes.mass]
  exact (box_index_mass_eq _ _ _ _ S.decodes _ _ _ _ _ _
    (fun a ha => (A.linkedBeta a ha).2.symm) (fun a ha => (A.linkedQ a ha).2.symm)).symm

theorem box_row_at_signed {s S c k} (A : @BoxRowAxes s S c k) :
    c.groupPacked s k=A.packed false := by
  rw [box_grouped_raw_eval]
  exact (box_index_pack_eq _ _ _ _ S.decodes _ _ _ _ _ _ _ _
    (fun a ha => (A.linkedBeta a ha).1.symm) (fun a ha => (A.linkedQ a ha).1.symm)).symm

theorem box_row_at_major {s S c k} (A : @BoxRowAxes s S c k) :
    c.groupPacked (s.map BoxAtom.majorSigned) k=A.packed true := by
  have E : (S.terms.map BoxAxisIndex.majorSigned).map (fun a => a.decode S.beta S.q)=s.map BoxAtom.majorSigned := by
    simpa only [List.map_map,Function.comp_def,BoxAxisIndex.decode,BoxAxisIndex.majorSigned,BoxAtom.majorSigned]
      using congrArg (List.map BoxAtom.majorSigned) S.decodes
  rw [box_grouped_raw_eval]
  apply Eq.symm
  apply box_index_pack_eq _ _ _ _ E
  · intro a ha; obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ha; exact (A.linkedBeta z hz).1.symm
  · intro a ha; obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ha; exact (A.linkedQ z hz).1.symm

theorem box_row_at_major_width {s S c k} (A : @BoxRowAxes s S c k) (w : ℕ) :
    ({c with jetWidth := w}:BoxSeedLayout).groupPacked (s.map BoxAtom.majorSigned) k=A.packed true :=
  box_row_at_major A

end RefinedBMV.AllNCubic.Interior
