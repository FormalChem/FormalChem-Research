module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11110001000 : formula43885.high.high.high.high.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11110001001 : formula43885.high.high.high.high.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1111000100 : formula43885.high.high.high.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.low.low.high.low.low checked43885_11110001000 checked43885_11110001001
private theorem checked43885_11110001010 : formula43885.high.high.high.high.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11110001011 : formula43885.high.high.high.high.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1111000101 : formula43885.high.high.high.high.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.low.low.high.low.high checked43885_11110001010 checked43885_11110001011
theorem checked43885_111100010 : formula43885.high.high.high.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.low.low.high.low checked43885_1111000100 checked43885_1111000101
