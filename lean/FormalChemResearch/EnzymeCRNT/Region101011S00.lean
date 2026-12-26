module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env101011000000 : envelope.high.low.high.low.high.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env101011000001 : envelope.high.low.high.low.high.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10101100000 : envelope.high.low.high.low.high.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.low.low.low.low.low env101011000000 env101011000001
private theorem env10101100001 : envelope.high.low.high.low.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env1010110000 : envelope.high.low.high.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.low.low.low.low env10101100000 env10101100001
private theorem env10101100010 : envelope.high.low.high.low.high.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env10101100011 : envelope.high.low.high.low.high.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env1010110001 : envelope.high.low.high.low.high.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.low.low.low.high env10101100010 env10101100011
private theorem env101011000 : envelope.high.low.high.low.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.low.low.low env1010110000 env1010110001
private theorem env10101100100 : envelope.high.low.high.low.high.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env10101100101 : envelope.high.low.high.low.high.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env1010110010 : envelope.high.low.high.low.high.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.low.low.high.low env10101100100 env10101100101
private theorem env10101100110 : envelope.high.low.high.low.high.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env10101100111 : envelope.high.low.high.low.high.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env1010110011 : envelope.high.low.high.low.high.high.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.low.low.high.high env10101100110 env10101100111
private theorem env101011001 : envelope.high.low.high.low.high.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.low.low.high env1010110010 env1010110011
theorem env10101100 : envelope.high.low.high.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.low.low env101011000 env101011001
