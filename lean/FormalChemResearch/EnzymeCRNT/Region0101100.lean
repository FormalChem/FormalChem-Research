module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env0101100000 : envelope.low.high.low.high.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env0101100001 : envelope.low.high.low.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env010110000 : envelope.low.high.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.high.high.low.low.low.low env0101100000 env0101100001
private theorem env010110001 : envelope.low.high.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env01011000 : envelope.low.high.low.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.high.high.low.low.low env010110000 env010110001
private theorem env010110010 : envelope.low.high.low.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env010110011 : envelope.low.high.low.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env01011001 : envelope.low.high.low.high.high.low.low.high.nonneg = true :=
  Tree.join envelope.low.high.low.high.high.low.low.high env010110010 env010110011
theorem env0101100 : envelope.low.high.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.high.high.low.low env01011000 env01011001
