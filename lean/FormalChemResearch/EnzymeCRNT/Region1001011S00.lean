module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env100101100000 : envelope.high.low.low.high.low.high.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env100101100001 : envelope.high.low.low.high.low.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10010110000 : envelope.high.low.low.high.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.high.low.low.low.low env100101100000 env100101100001
private theorem env10010110001 : envelope.high.low.low.high.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env1001011000 : envelope.high.low.low.high.low.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.high.low.low.low env10010110000 env10010110001
private theorem env10010110010 : envelope.high.low.low.high.low.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env10010110011 : envelope.high.low.low.high.low.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env1001011001 : envelope.high.low.low.high.low.high.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.high.low.low.high env10010110010 env10010110011
theorem env100101100 : envelope.high.low.low.high.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.high.low.low env1001011000 env1001011001
