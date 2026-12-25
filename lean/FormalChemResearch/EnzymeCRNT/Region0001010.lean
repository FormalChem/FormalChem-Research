module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env00010100000 : envelope.low.low.low.high.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env00010100001 : envelope.low.low.low.high.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env0001010000 : envelope.low.low.low.high.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.high.low.low.low.low env00010100000 env00010100001
private theorem env0001010001 : envelope.low.low.low.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env000101000 : envelope.low.low.low.high.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.high.low.low.low env0001010000 env0001010001
private theorem env0001010010 : envelope.low.low.low.high.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env0001010011 : envelope.low.low.low.high.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env000101001 : envelope.low.low.low.high.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.high.low.low.high env0001010010 env0001010011
private theorem env00010100 : envelope.low.low.low.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.high.low.low env000101000 env000101001
private theorem env0001010100 : envelope.low.low.low.high.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env0001010101 : envelope.low.low.low.high.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env000101010 : envelope.low.low.low.high.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.high.low.high.low env0001010100 env0001010101
private theorem env000101011 : envelope.low.low.low.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env00010101 : envelope.low.low.low.high.low.high.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.high.low.high env000101010 env000101011
theorem env0001010 : envelope.low.low.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.high.low env00010100 env00010101
