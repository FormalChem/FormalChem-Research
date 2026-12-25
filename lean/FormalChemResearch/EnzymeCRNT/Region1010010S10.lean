module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env101001010000 : envelope.high.low.high.low.low.high.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env101001010001 : envelope.high.low.high.low.low.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10100101000 : envelope.high.low.high.low.low.high.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.low.high.low.low.low env101001010000 env101001010001
private theorem env10100101001 : envelope.high.low.high.low.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env1010010100 : envelope.high.low.high.low.low.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.low.high.low.low env10100101000 env10100101001
private theorem env10100101010 : envelope.high.low.high.low.low.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem env10100101011 : envelope.high.low.high.low.low.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env1010010101 : envelope.high.low.high.low.low.high.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.low.high.low.high env10100101010 env10100101011
theorem env101001010 : envelope.high.low.high.low.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.low.high.low env1010010100 env1010010101
