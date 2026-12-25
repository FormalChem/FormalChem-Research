module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env00001010000 : envelope.low.low.low.low.high.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env00001010001 : envelope.low.low.low.low.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env0000101000 : envelope.low.low.low.low.high.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.low.high.low.low.low env00001010000 env00001010001
private theorem env0000101001 : envelope.low.low.low.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env000010100 : envelope.low.low.low.low.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.low.high.low.low env0000101000 env0000101001
private theorem env0000101010 : envelope.low.low.low.low.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem env0000101011 : envelope.low.low.low.low.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env000010101 : envelope.low.low.low.low.high.low.high.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.low.high.low.high env0000101010 env0000101011
private theorem env00001010 : envelope.low.low.low.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.low.high.low env000010100 env000010101
private theorem env0000101100 : envelope.low.low.low.low.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem env0000101101 : envelope.low.low.low.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env000010110 : envelope.low.low.low.low.high.low.high.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.low.high.high.low env0000101100 env0000101101
private theorem env000010111 : envelope.low.low.low.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem env00001011 : envelope.low.low.low.low.high.low.high.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.low.high.high env000010110 env000010111
theorem env0000101 : envelope.low.low.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.low.high env00001010 env00001011
