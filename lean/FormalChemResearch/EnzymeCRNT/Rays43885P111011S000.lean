module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11101100000 : formula43885.high.high.high.low.high.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11101100001 : formula43885.high.high.high.low.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1110110000 : formula43885.high.high.high.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.high.low.low.low.low checked43885_11101100000 checked43885_11101100001
private theorem checked43885_11101100010 : formula43885.high.high.high.low.high.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11101100011 : formula43885.high.high.high.low.high.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1110110001 : formula43885.high.high.high.low.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.high.low.low.low.high checked43885_11101100010 checked43885_11101100011
theorem checked43885_111011000 : formula43885.high.high.high.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.high.low.low.low checked43885_1110110000 checked43885_1110110001
