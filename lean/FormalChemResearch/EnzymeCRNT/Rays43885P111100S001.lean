module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11110000100 : formula43885.high.high.high.high.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11110000101 : formula43885.high.high.high.high.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1111000010 : formula43885.high.high.high.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.low.low.low.high.low checked43885_11110000100 checked43885_11110000101
private theorem checked43885_11110000110 : formula43885.high.high.high.high.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11110000111 : formula43885.high.high.high.high.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1111000011 : formula43885.high.high.high.high.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.low.low.low.high.high checked43885_11110000110 checked43885_11110000111
theorem checked43885_111100001 : formula43885.high.high.high.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.low.low.low.high checked43885_1111000010 checked43885_1111000011
