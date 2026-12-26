module

public import FormalChemResearch.PerdewSunFx.Sub120.Axis
public import FormalChemResearch.PerdewSunFx.Sub120.Wedges.Block0

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

set_option maxRecDepth 65536
set_option maxHeartbeats 0

@[expose] def x0 := parseAxis [
  0x1,0x1,0xcb20000000cb20080000000007fe2329b02,0x0,0x0,0x1,0x2ab98000002ab987fe2329b007fd34be882,0x0,0x0,0x1,
  0x263d100000133217fd34be8807fcbd88f42,0x0,0x0,0x1d8a800000003e87fcbd88f407fc4653602,0x0,0x0,0x7fc46536007f88ca6c02,0x0,0x0]

@[expose] def y0 := parseAxis [
  0x1,0x7d000000007d080000000007fc4653602,0xcb20000000cb20080000000007fe2329b02,0xdc04380000dc043880000000007ff1194d82,0x2737238800155117a080000000007ff88ca6c2,0x0,0x0,0x0,0x0,0x0,
  0x0]

theorem secants0 :
    (chords wedge0.left x0 && chords wedge0.right y0) = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.Sub120
