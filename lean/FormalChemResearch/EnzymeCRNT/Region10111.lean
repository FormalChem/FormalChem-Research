module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env101110000 : envelope.high.low.high.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env101110001 : envelope.high.low.high.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10111000 : envelope.high.low.high.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.high.low.low.low env101110000 env101110001
private theorem env101110010 : envelope.high.low.high.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env101110011 : envelope.high.low.high.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env10111001 : envelope.high.low.high.high.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.high.low.low.high env101110010 env101110011
private theorem env1011100 : envelope.high.low.high.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.high.low.low env10111000 env10111001
private theorem env101110100 : envelope.high.low.high.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env101110101 : envelope.high.low.high.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env10111010 : envelope.high.low.high.high.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.high.low.high.low env101110100 env101110101
private theorem env10111011 : envelope.high.low.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem env1011101 : envelope.high.low.high.high.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.high.low.high env10111010 env10111011
private theorem env101110 : envelope.high.low.high.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.high.low env1011100 env1011101
private theorem env101111000 : envelope.high.low.high.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env101111001 : envelope.high.low.high.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env10111100 : envelope.high.low.high.high.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.high.high.low.low env101111000 env101111001
private theorem env10111101 : envelope.high.low.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem env1011110 : envelope.high.low.high.high.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.high.high.low env10111100 env10111101
private theorem env1011111 : envelope.high.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem env101111 : envelope.high.low.high.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.high.high env1011110 env1011111
theorem env10111 : envelope.high.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.high env101110 env101111
