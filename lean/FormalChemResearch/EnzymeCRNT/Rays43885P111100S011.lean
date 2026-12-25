module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11110001100 : formula43885.high.high.high.high.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11110001101 : formula43885.high.high.high.high.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1111000110 : formula43885.high.high.high.high.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.low.low.high.high.low checked43885_11110001100 checked43885_11110001101
private theorem checked43885_11110001110 : formula43885.high.high.high.high.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11110001111 : formula43885.high.high.high.high.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1111000111 : formula43885.high.high.high.high.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.low.low.high.high.high checked43885_11110001110 checked43885_11110001111
theorem checked43885_111100011 : formula43885.high.high.high.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.low.low.high.high checked43885_1111000110 checked43885_1111000111
