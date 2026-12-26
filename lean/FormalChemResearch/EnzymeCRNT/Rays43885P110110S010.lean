module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11011001000 : formula43885.high.high.low.high.high.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11011001001 : formula43885.high.high.low.high.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1101100100 : formula43885.high.high.low.high.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.low.low.high.low.low checked43885_11011001000 checked43885_11011001001
private theorem checked43885_11011001010 : formula43885.high.high.low.high.high.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11011001011 : formula43885.high.high.low.high.high.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1101100101 : formula43885.high.high.low.high.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.low.low.high.low.high checked43885_11011001010 checked43885_11011001011
theorem checked43885_110110010 : formula43885.high.high.low.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.low.low.high.low checked43885_1101100100 checked43885_1101100101
