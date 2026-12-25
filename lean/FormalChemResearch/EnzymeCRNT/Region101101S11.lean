module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10110111000 : envelope.high.low.high.high.low.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env10110111001 : envelope.high.low.high.high.low.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env1011011100 : envelope.high.low.high.high.low.high.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.high.high.low.low env10110111000 env10110111001
private theorem env10110111010 : envelope.high.low.high.high.low.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem env10110111011 : envelope.high.low.high.high.low.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem env1011011101 : envelope.high.low.high.high.low.high.high.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.high.high.low.high env10110111010 env10110111011
private theorem env101101110 : envelope.high.low.high.high.low.high.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.high.high.low env1011011100 env1011011101
private theorem env10110111100 : envelope.high.low.high.high.low.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem env10110111101 : envelope.high.low.high.high.low.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem env1011011110 : envelope.high.low.high.high.low.high.high.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.high.high.high.low env10110111100 env10110111101
private theorem env10110111110 : envelope.high.low.high.high.low.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem env10110111111 : envelope.high.low.high.high.low.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem env1011011111 : envelope.high.low.high.high.low.high.high.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.high.high.high.high env10110111110 env10110111111
private theorem env101101111 : envelope.high.low.high.high.low.high.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.high.high.high env1011011110 env1011011111
theorem env10110111 : envelope.high.low.high.high.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.high.high env101101110 env101101111
