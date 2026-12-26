module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11110101000 : formula43885.high.high.high.high.low.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11110101001 : formula43885.high.high.high.high.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1111010100 : formula43885.high.high.high.high.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.high.low.high.low.low checked43885_11110101000 checked43885_11110101001
private theorem checked43885_11110101010 : formula43885.high.high.high.high.low.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11110101011 : formula43885.high.high.high.high.low.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1111010101 : formula43885.high.high.high.high.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.high.low.high.low.high checked43885_11110101010 checked43885_11110101011
theorem checked43885_111101010 : formula43885.high.high.high.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.high.low.high.low checked43885_1111010100 checked43885_1111010101
