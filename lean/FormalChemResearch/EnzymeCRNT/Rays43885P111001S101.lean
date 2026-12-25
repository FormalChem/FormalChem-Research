module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11100110100 : formula43885.high.high.high.low.low.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11100110101 : formula43885.high.high.high.low.low.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1110011010 : formula43885.high.high.high.low.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.high.high.low.high.low checked43885_11100110100 checked43885_11100110101
private theorem checked43885_11100110110 : formula43885.high.high.high.low.low.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11100110111 : formula43885.high.high.high.low.low.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1110011011 : formula43885.high.high.high.low.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.high.high.low.high.high checked43885_11100110110 checked43885_11100110111
theorem checked43885_111001101 : formula43885.high.high.high.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.high.high.low.high checked43885_1110011010 checked43885_1110011011
