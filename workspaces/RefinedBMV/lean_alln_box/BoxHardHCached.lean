import BoxHardAxisHData
import BoxHardHLayout

namespace RefinedBMV.AllNCubic.Interior

def boxHardHCachedPack (k : Fin 19) := boxCachedPack boxInputH boxHardHLayout.sourceBase
  (fun a => (BoxHardAxisHBetaV a)[k.val]?.getD 0) (fun a => (BoxHardAxisHQV a)[0]?.getD 0)

def boxHardHCachedMass (k : Fin 19) := boxCachedMass boxInputH
  (fun a => (BoxHardAxisHBetaM a)[k.val]?.getD 0) (fun a => (BoxHardAxisHQM a)[0]?.getD 0)

theorem box_hard_h_cached_pack (k : Fin 19) :
    boxHardHLayout.groupPacked boxInputH k.val = boxHardHCachedPack k := by
  rw [box_grouped_raw_eval]
  symm
  exact box_cache_packed boxInputH _ _ _ _ _ _ _ _
    (fun a ha => (BoxHardAxisHBetaLookup k _ (BoxHardAxisHBetaLabelsCover a ha)).1)
    (fun a ha => (BoxHardAxisHQLookup _ (BoxHardAxisHQLabelsCover a ha)).1)

theorem box_hard_h_cached_mass (k : Fin 19) :
    boxHardHLayout.groupMass boxInputH k.val = boxHardHCachedMass k := by
  rw [box_grouped_raw_mass]
  symm
  exact box_cache_mass boxInputH _ _ _ _ _ _
    (fun a ha => (BoxHardAxisHBetaLookup k _ (BoxHardAxisHBetaLabelsCover a ha)).2)
    (fun a ha => (BoxHardAxisHQLookup _ (BoxHardAxisHQLabelsCover a ha)).2)

def boxHardHCachedMajor (k : Fin 19) := boxCachedPack (boxInputH.map BoxAtom.majorSigned)
  boxHardHLayout.sourceBase (fun a => (BoxHardAxisHBetaV a)[k.val]?.getD 0)
  (fun a => (BoxHardAxisHQV a)[0]?.getD 0)

theorem box_hard_h_cached_major (k : Fin 19) :
    boxHardHLayout.groupPacked (boxInputH.map BoxAtom.majorSigned) k.val = boxHardHCachedMajor k := by
  rw [box_grouped_raw_eval]; symm
  apply box_cache_packed
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    exact (BoxHardAxisHBetaLookup k _ (BoxHardAxisHBetaLabelsCover z hz)).1
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    exact (BoxHardAxisHQLookup _ (BoxHardAxisHQLabelsCover z hz)).1

end RefinedBMV.AllNCubic.Interior
