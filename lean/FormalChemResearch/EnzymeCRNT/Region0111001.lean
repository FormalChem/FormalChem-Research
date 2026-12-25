module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env011100100 : envelope.low.high.high.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env011100101 : envelope.low.high.high.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env01110010 : envelope.low.high.high.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.high.high.high.low.low.high.low env011100100 env011100101
private theorem env011100110 : envelope.low.high.high.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env011100111 : envelope.low.high.high.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env01110011 : envelope.low.high.high.high.low.low.high.high.nonneg = true :=
  Tree.join envelope.low.high.high.high.low.low.high.high env011100110 env011100111
theorem env0111001 : envelope.low.high.high.high.low.low.high.nonneg = true :=
  Tree.join envelope.low.high.high.high.low.low.high env01110010 env01110011
