module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env0001011000 : envelope.low.low.low.high.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env0001011001 : envelope.low.low.low.high.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env000101100 : envelope.low.low.low.high.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.high.high.low.low env0001011000 env0001011001
private theorem env000101101 : envelope.low.low.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env00010110 : envelope.low.low.low.high.low.high.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.high.high.low env000101100 env000101101
private theorem env000101110 : envelope.low.low.low.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem env000101111 : envelope.low.low.low.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem env00010111 : envelope.low.low.low.high.low.high.high.high.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.high.high.high env000101110 env000101111
theorem env0001011 : envelope.low.low.low.high.low.high.high.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.high.high env00010110 env00010111
