module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env0100101000 : envelope.low.high.low.low.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env0100101001 : envelope.low.high.low.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env010010100 : envelope.low.high.low.low.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.high.low.high.low.low env0100101000 env0100101001
private theorem env010010101 : envelope.low.high.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env01001010 : envelope.low.high.low.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.high.low.high.low env010010100 env010010101
private theorem env010010110 : envelope.low.high.low.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem env010010111 : envelope.low.high.low.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem env01001011 : envelope.low.high.low.low.high.low.high.high.nonneg = true :=
  Tree.join envelope.low.high.low.low.high.low.high.high env010010110 env010010111
theorem env0100101 : envelope.low.high.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.low.high.low.low.high.low.high env01001010 env01001011
