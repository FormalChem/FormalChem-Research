module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env101000101000 : envelope.high.low.high.low.low.low.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env101000101001 : envelope.high.low.high.low.low.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env10100010100 : envelope.high.low.high.low.low.low.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.high.low.high.low.low env101000101000 env101000101001
private theorem env10100010101 : envelope.high.low.high.low.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env1010001010 : envelope.high.low.high.low.low.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.high.low.high.low env10100010100 env10100010101
private theorem env10100010110 : envelope.high.low.high.low.low.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem env10100010111 : envelope.high.low.high.low.low.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem env1010001011 : envelope.high.low.high.low.low.low.high.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.high.low.high.high env10100010110 env10100010111
theorem env101000101 : envelope.high.low.high.low.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.high.low.high env1010001010 env1010001011
