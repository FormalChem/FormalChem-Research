module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11111110000 : formula43885.high.high.high.high.high.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11111110001 : formula43885.high.high.high.high.high.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1111111000 : formula43885.high.high.high.high.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.high.high.low.low.low checked43885_11111110000 checked43885_11111110001
private theorem checked43885_11111110010 : formula43885.high.high.high.high.high.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11111110011 : formula43885.high.high.high.high.high.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1111111001 : formula43885.high.high.high.high.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.high.high.low.low.high checked43885_11111110010 checked43885_11111110011
theorem checked43885_111111100 : formula43885.high.high.high.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.high.high.low.low checked43885_1111111000 checked43885_1111111001
