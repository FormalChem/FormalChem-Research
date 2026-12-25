module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env100111000 : envelope.high.low.low.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env100111001 : envelope.high.low.low.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env10011100 : envelope.high.low.low.high.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.high.low.low env100111000 env100111001
private theorem env100111010 : envelope.high.low.low.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem env100111011 : envelope.high.low.low.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem env10011101 : envelope.high.low.low.high.high.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.high.low.high env100111010 env100111011
private theorem env1001110 : envelope.high.low.low.high.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.high.low env10011100 env10011101
private theorem env100111100 : envelope.high.low.low.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem env100111101 : envelope.high.low.low.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem env10011110 : envelope.high.low.low.high.high.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.high.high.low env100111100 env100111101
private theorem env10011111 : envelope.high.low.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem env1001111 : envelope.high.low.low.high.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.high.high env10011110 env10011111
theorem env100111 : envelope.high.low.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.high env1001110 env1001111
