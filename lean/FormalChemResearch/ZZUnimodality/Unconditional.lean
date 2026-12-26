module

public import FormalChemResearch.ZZUnimodality.Certificates.Bridge
public import FormalChemResearch.ZZUnimodality.Certificates.AllTiles
public import FormalChemResearch.ZZUnimodality.CombTheorems
public import FormalChemResearch.ZZUnimodality.Examples.SellittoCensus

@[expose] public section
namespace FormalChemResearch.ZZ
open Enclosure

theorem all_sheets_closed : ∀ s ∈ sheets, Closed s :=
  fun s hs => Interval.close (Interval.allTiles s hs)

theorem blockEnclosureCertificateHolds : Analysis.Complete :=
  Certificate.complete_of_closed all_sheets_closed

namespace Certificate

theorem panel_closed {p : Panel} (hp : p ∈ panels) : ∀ s, SlabClosed p s :=
  from_signed (all_sheets_closed (sheetOf p) (List.mem_map_of_mem hp))

/-- This includes the vacant pair, all one-child inputs and all real pairs of
children in the certified boxes. The final length represents the unbounded tail. -/
theorem exact_enclosure : panels.length = 18 ∧ (variance.map (·.data.length)).sum = 8737 ∧
    panel17.data.length = 990 ∧ (panels.map (·.data.length)).sum = 9727 ∧
    ∀ p ∈ panels, ∀ L ≤ 16, ClosedAt p L :=
  ⟨counts.1, counts.2.1, counts.2.2.1, counts.2.2.2,
    fun p hp => (assemble p).mp (panel_closed hp)⟩

end Certificate

/-- No hypotheses about activity, rank, degree or alternating attachments remain. -/
theorem catacondensed_zzPoly_unimodal_unconditional {H : System} (tree : Catacondensed H) :
    Unimodal (zzPoly H) :=
  unimodal_of_enclosure blockEnclosureCertificateHolds tree

theorem Comb.unimodal (k : ℕ) : Unimodal (zzPoly (Comb.comb k)) :=
  catacondensed_zzPoly_unimodal_unconditional (Comb.comb_catacondensed k)

theorem Sellitto.unimodal : Unimodal (zzPoly Sellitto.sellittoC52) :=
  catacondensed_zzPoly_unimodal_unconditional Sellitto.sellitto_geometry.2.1

end FormalChemResearch.ZZ
