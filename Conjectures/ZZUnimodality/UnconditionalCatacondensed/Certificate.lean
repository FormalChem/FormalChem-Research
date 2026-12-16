import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Assembly
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Published
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify0From0
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify0From1
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify0From2
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify0From4
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify0From8
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify1
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify10
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify11From0
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify11From1
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify11From2
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify11From4
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify11From8
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify12From0
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify12From1
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify12From2
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify12From4
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify12From8
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify13From0
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify13From1
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify13From2
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify13From4
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify13From8
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify14From0
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify14From1
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify14From2
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify14From4
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify14From8
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify15From0
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify15From1
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify15From2
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify15From4
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify15From8
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify16From0
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify16From1
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify16From2
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify16From4
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify16From8
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify17From0
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify17From1
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify17From2
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify17From4
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify17From8
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify2
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify3
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify4
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify5
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify6
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify7
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify8
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Verify9

namespace ZZCatacondensedUnimod
open Bounds Decode

theorem panel0_closed : SlabClosed panel0 :=
  assemble panel0 slab0from0to0 slab0from1to1 slab0from2to3
    slab0from4to7 slab0from8to16

theorem panel1_closed : SlabClosed panel1 :=
  assemble panel1 slab1from0to0 slab1from1to1 slab1from2to3
    slab1from4to7 slab1from8to16

theorem panel2_closed : SlabClosed panel2 :=
  assemble panel2 slab2from0to0 slab2from1to1 slab2from2to3
    slab2from4to7 slab2from8to16

theorem panel3_closed : SlabClosed panel3 :=
  assemble panel3 slab3from0to0 slab3from1to1 slab3from2to3
    slab3from4to7 slab3from8to16

theorem panel4_closed : SlabClosed panel4 :=
  assemble panel4 slab4from0to0 slab4from1to1 slab4from2to3
    slab4from4to7 slab4from8to16

theorem panel5_closed : SlabClosed panel5 :=
  assemble panel5 slab5from0to0 slab5from1to1 slab5from2to3
    slab5from4to7 slab5from8to16

theorem panel6_closed : SlabClosed panel6 :=
  assemble panel6 slab6from0to0 slab6from1to1 slab6from2to3
    slab6from4to7 slab6from8to16

theorem panel7_closed : SlabClosed panel7 :=
  assemble panel7 slab7from0to0 slab7from1to1 slab7from2to3
    slab7from4to7 slab7from8to16

theorem panel8_closed : SlabClosed panel8 :=
  assemble panel8 slab8from0to0 slab8from1to1 slab8from2to3
    slab8from4to7 slab8from8to16

theorem panel9_closed : SlabClosed panel9 :=
  assemble panel9 slab9from0to0 slab9from1to1 slab9from2to3
    slab9from4to7 slab9from8to16

theorem panel10_closed : SlabClosed panel10 :=
  assemble panel10 slab10from0to0 slab10from1to1 slab10from2to3
    slab10from4to7 slab10from8to16

theorem panel11_closed : SlabClosed panel11 :=
  assemble panel11 slab11from0to0 slab11from1to1 slab11from2to3
    slab11from4to7 slab11from8to16

theorem panel12_closed : SlabClosed panel12 :=
  assemble panel12 slab12from0to0 slab12from1to1 slab12from2to3
    slab12from4to7 slab12from8to16

theorem panel13_closed : SlabClosed panel13 :=
  assemble panel13 slab13from0to0 slab13from1to1 slab13from2to3
    slab13from4to7 slab13from8to16

theorem panel14_closed : SlabClosed panel14 :=
  assemble panel14 slab14from0to0 slab14from1to1 slab14from2to3
    slab14from4to7 slab14from8to16

theorem panel15_closed : SlabClosed panel15 :=
  assemble panel15 slab15from0to0 slab15from1to1 slab15from2to3
    slab15from4to7 slab15from8to16

theorem panel16_closed : SlabClosed panel16 :=
  assemble panel16 slab16from0to0 slab16from1to1 slab16from2to3
    slab16from4to7 slab16from8to16

theorem panel17_closed : SlabClosed panel17 :=
  assemble panel17 slab17from0to0 slab17from1to1 slab17from2to3
    slab17from4to7 slab17from8to16

theorem blockEnclosureCertificateHolds : BlockEnclosureCertificateHolds := by
  apply certificate_iff.mpr
  intro sl hs
  simp only [panels,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact panel0_closed
  · exact panel1_closed
  · exact panel2_closed
  · exact panel3_closed
  · exact panel4_closed
  · exact panel5_closed
  · exact panel6_closed
  · exact panel7_closed
  · exact panel8_closed
  · exact panel9_closed
  · exact panel10_closed
  · exact panel11_closed
  · exact panel12_closed
  · exact panel13_closed
  · exact panel14_closed
  · exact panel15_closed
  · exact panel16_closed
  · exact panel17_closed

end ZZCatacondensedUnimod
