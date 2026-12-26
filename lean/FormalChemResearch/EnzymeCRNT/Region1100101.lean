module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env110010100 : envelope.high.high.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env110010101 : envelope.high.high.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env11001010 : envelope.high.high.low.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.high.low.low.high.low.high.low env110010100 env110010101
private theorem env110010110 : envelope.high.high.low.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem env110010111 : envelope.high.high.low.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem env11001011 : envelope.high.high.low.low.high.low.high.high.nonneg = true :=
  Tree.join envelope.high.high.low.low.high.low.high.high env110010110 env110010111
theorem env1100101 : envelope.high.high.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.high.low.low.high.low.high env11001010 env11001011
