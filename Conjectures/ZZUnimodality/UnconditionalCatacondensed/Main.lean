import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Certificate
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.LVZ
import Conjectures.ZZUnimodality.DarrochAndPinned.Statements

namespace ZZDarrochAndPinned.Statements
open ZZUnimodality ZZCatacondensedUnimod

/-- The Clar covering polynomial of every catacondensed benzenoid is weakly unimodal. -/
theorem catacondensed_zzPoly_unimodal_unconditional {H : Finset Cell}
    (tree : IsCatacondensedTree H) : IsWeaklyUnimodal (zzPoly H) :=
  general_catacondensed_zzPoly_unimodal_two_hypotheses
    blockEnclosureCertificateHolds lvzGeneralTheorem56_holds tree

end ZZDarrochAndPinned.Statements
