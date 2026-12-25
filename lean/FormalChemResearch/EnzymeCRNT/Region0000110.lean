module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env00001100000 : envelope.low.low.low.low.high.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env00001100001 : envelope.low.low.low.low.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env0000110000 : envelope.low.low.low.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.high.low.low.low.low env00001100000 env00001100001
private theorem env0000110001 : envelope.low.low.low.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env000011000 : envelope.low.low.low.low.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.high.low.low.low env0000110000 env0000110001
private theorem env0000110010 : envelope.low.low.low.low.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env0000110011 : envelope.low.low.low.low.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env000011001 : envelope.low.low.low.low.high.high.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.high.low.low.high env0000110010 env0000110011
private theorem env00001100 : envelope.low.low.low.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.high.low.low env000011000 env000011001
private theorem env0000110100 : envelope.low.low.low.low.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env0000110101 : envelope.low.low.low.low.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env000011010 : envelope.low.low.low.low.high.high.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.high.low.high.low env0000110100 env0000110101
private theorem env000011011 : envelope.low.low.low.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem env00001101 : envelope.low.low.low.low.high.high.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.high.low.high env000011010 env000011011
theorem env0000110 : envelope.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.high.low env00001100 env00001101
