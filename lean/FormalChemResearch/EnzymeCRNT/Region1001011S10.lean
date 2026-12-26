module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10010111000 : envelope.high.low.low.high.low.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env10010111001 : envelope.high.low.low.high.low.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env1001011100 : envelope.high.low.low.high.low.high.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.high.high.low.low env10010111000 env10010111001
private theorem env10010111010 : envelope.high.low.low.high.low.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem env10010111011 : envelope.high.low.low.high.low.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem env1001011101 : envelope.high.low.low.high.low.high.high.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.high.high.low.high env10010111010 env10010111011
theorem env100101110 : envelope.high.low.low.high.low.high.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.high.high.low env1001011100 env1001011101
