module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11100101000 : formula43885.high.high.high.low.low.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11100101001 : formula43885.high.high.high.low.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1110010100 : formula43885.high.high.high.low.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.high.low.high.low.low checked43885_11100101000 checked43885_11100101001
private theorem checked43885_11100101010 : formula43885.high.high.high.low.low.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11100101011 : formula43885.high.high.high.low.low.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1110010101 : formula43885.high.high.high.low.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.high.low.high.low.high checked43885_11100101010 checked43885_11100101011
theorem checked43885_111001010 : formula43885.high.high.high.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.high.low.high.low checked43885_1110010100 checked43885_1110010101
