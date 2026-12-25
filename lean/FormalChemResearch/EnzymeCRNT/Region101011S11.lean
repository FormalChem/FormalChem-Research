module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10101111000 : envelope.high.low.high.low.high.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env10101111001 : envelope.high.low.high.low.high.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env1010111100 : envelope.high.low.high.low.high.high.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.high.high.low.low env10101111000 env10101111001
private theorem env10101111010 : envelope.high.low.high.low.high.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem env10101111011 : envelope.high.low.high.low.high.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem env1010111101 : envelope.high.low.high.low.high.high.high.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.high.high.low.high env10101111010 env10101111011
private theorem env101011110 : envelope.high.low.high.low.high.high.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.high.high.low env1010111100 env1010111101
private theorem env10101111100 : envelope.high.low.high.low.high.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem env10101111101 : envelope.high.low.high.low.high.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem env1010111110 : envelope.high.low.high.low.high.high.high.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.high.high.high.low env10101111100 env10101111101
private theorem env10101111110 : envelope.high.low.high.low.high.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem env10101111111 : envelope.high.low.high.low.high.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem env1010111111 : envelope.high.low.high.low.high.high.high.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.high.high.high.high env10101111110 env10101111111
private theorem env101011111 : envelope.high.low.high.low.high.high.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.high.high.high env1010111110 env1010111111
theorem env10101111 : envelope.high.low.high.low.high.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.high.high env101011110 env101011111
