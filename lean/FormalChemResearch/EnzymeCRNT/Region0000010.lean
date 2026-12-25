module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env00000100000 : envelope.low.low.low.low.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env00000100001 : envelope.low.low.low.low.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env0000010000 : envelope.low.low.low.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.high.low.low.low.low env00000100000 env00000100001
private theorem env00000100010 : envelope.low.low.low.low.low.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env00000100011 : envelope.low.low.low.low.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env0000010001 : envelope.low.low.low.low.low.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.high.low.low.low.high env00000100010 env00000100011
private theorem env000001000 : envelope.low.low.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.high.low.low.low env0000010000 env0000010001
private theorem env00000100100 : envelope.low.low.low.low.low.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env00000100101 : envelope.low.low.low.low.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env0000010010 : envelope.low.low.low.low.low.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.high.low.low.high.low env00000100100 env00000100101
private theorem env0000010011 : envelope.low.low.low.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env000001001 : envelope.low.low.low.low.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.high.low.low.high env0000010010 env0000010011
private theorem env00000100 : envelope.low.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.high.low.low env000001000 env000001001
private theorem env00000101000 : envelope.low.low.low.low.low.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env00000101001 : envelope.low.low.low.low.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env0000010100 : envelope.low.low.low.low.low.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.high.low.high.low.low env00000101000 env00000101001
private theorem env0000010101 : envelope.low.low.low.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env000001010 : envelope.low.low.low.low.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.high.low.high.low env0000010100 env0000010101
private theorem env0000010110 : envelope.low.low.low.low.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem env0000010111 : envelope.low.low.low.low.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem env000001011 : envelope.low.low.low.low.low.high.low.high.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.high.low.high.high env0000010110 env0000010111
private theorem env00000101 : envelope.low.low.low.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.high.low.high env000001010 env000001011
theorem env0000010 : envelope.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.high.low env00000100 env00000101
