module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11101100100 : formula43885.high.high.high.low.high.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11101100101 : formula43885.high.high.high.low.high.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1110110010 : formula43885.high.high.high.low.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.high.low.low.high.low checked43885_11101100100 checked43885_11101100101
private theorem checked43885_11101100110 : formula43885.high.high.high.low.high.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11101100111 : formula43885.high.high.high.low.high.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1110110011 : formula43885.high.high.high.low.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.high.low.low.high.high checked43885_11101100110 checked43885_11101100111
theorem checked43885_111011001 : formula43885.high.high.high.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.high.low.low.high checked43885_1110110010 checked43885_1110110011
