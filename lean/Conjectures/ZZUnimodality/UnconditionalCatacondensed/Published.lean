import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Metadata
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Read0
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Read1
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Read2
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Read3
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Read4
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Panels0
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Panels1
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Panels2
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Panels3
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Panels4
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Panels5

namespace ZZCatacondensedUnimod.Decode

private theorem parse_parts {src : String} {raw clean rest body : Text} {xs : List Text}
    (original : src = String.ofList raw)
    (filtered : raw.filter (!·.isWhitespace) = clean)
    (beginning : split clean ['[','{'] = [[],rest])
    (ending : split rest ['}',']'] = [body,[]])
    (pieces : split body ['}',',','{'] = xs) :
    parse src.toList = xs.mapM slab := by
  rw [original,String.toList_ofList]
  unfold parse
  rw [filtered,beginning]
  dsimp only
  rw [ending]
  dsimp only
  rw [pieces]

private theorem assemble :
    [piece0,piece1,piece2,piece3,piece4,piece5,piece6,piece7,piece8,piece9,piece10,piece11,piece12,piece13,piece14,piece15,piece16,piece17].mapM slab = some panels := by
  simp only [panels,List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.bind_some,
    panel0_eq,panel1_eq,panel2_eq,panel3_eq,panel4_eq,panel5_eq,
    panel6_eq,panel7_eq,panel8_eq,panel9_eq,panel10_eq,panel11_eq,
    panel12_eq,panel13_eq,panel14_eq,panel15_eq,panel16_eq,panel17_eq]
  rfl

theorem published_eq : publishedSlabs = some panels :=
  parse_spec.trans ((parse_parts original_eq filter_eq begin_eq end_eq pieces_eq).trans assemble)

theorem certificate_iff :
    BlockEnclosureCertificateHolds ↔ ∀ sl ∈ panels, SlabClosed sl := by
  rw [BlockEnclosureCertificateHolds,published_eq]
  constructor
  · rintro ⟨slabs,h,_,closed,_⟩
    obtain rfl := Option.some.inj h
    exact fun sl hs => (closed sl hs).1
  · intro h
    exact ⟨panels,rfl,counts.2.1,fun sl hs => ⟨h sl hs,positive sl hs⟩,
      fun ha => coverage ha,tail_coverage⟩

end ZZCatacondensedUnimod.Decode
