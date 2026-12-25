module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11111100100 : formula43885.high.high.high.high.high.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11111100101 : formula43885.high.high.high.high.high.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1111110010 : formula43885.high.high.high.high.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.high.low.low.high.low checked43885_11111100100 checked43885_11111100101
private theorem checked43885_11111100110 : formula43885.high.high.high.high.high.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11111100111 : formula43885.high.high.high.high.high.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1111110011 : formula43885.high.high.high.high.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.high.low.low.high.high checked43885_11111100110 checked43885_11111100111
theorem checked43885_111111001 : formula43885.high.high.high.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.high.low.low.high checked43885_1111110010 checked43885_1111110011
