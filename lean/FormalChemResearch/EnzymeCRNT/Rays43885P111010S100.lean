module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11101010000 : formula43885.high.high.high.low.high.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11101010001 : formula43885.high.high.high.low.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1110101000 : formula43885.high.high.high.low.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.low.high.low.low.low checked43885_11101010000 checked43885_11101010001
private theorem checked43885_11101010010 : formula43885.high.high.high.low.high.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11101010011 : formula43885.high.high.high.low.high.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1110101001 : formula43885.high.high.high.low.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.low.high.low.low.high checked43885_11101010010 checked43885_11101010011
theorem checked43885_111010100 : formula43885.high.high.high.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.low.high.low.low checked43885_1110101000 checked43885_1110101001
