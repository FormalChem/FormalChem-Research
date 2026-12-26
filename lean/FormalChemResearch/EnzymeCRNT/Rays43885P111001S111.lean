module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11100111100 : formula43885.high.high.high.low.low.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11100111101 : formula43885.high.high.high.low.low.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1110011110 : formula43885.high.high.high.low.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.high.high.high.high.low checked43885_11100111100 checked43885_11100111101
private theorem checked43885_11100111110 : formula43885.high.high.high.low.low.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11100111111 : formula43885.high.high.high.low.low.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1110011111 : formula43885.high.high.high.low.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.high.high.high.high.high checked43885_11100111110 checked43885_11100111111
theorem checked43885_111001111 : formula43885.high.high.high.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.high.high.high.high checked43885_1110011110 checked43885_1110011111
