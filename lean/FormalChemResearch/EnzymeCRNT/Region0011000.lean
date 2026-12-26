module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env00110000000 : envelope.low.low.high.high.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env00110000001 : envelope.low.low.high.high.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env0011000000 : envelope.low.low.high.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.high.low.low.low.low.low.low env00110000000 env00110000001
private theorem env0011000001 : envelope.low.low.high.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env001100000 : envelope.low.low.high.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.high.low.low.low.low.low env0011000000 env0011000001
private theorem env0011000010 : envelope.low.low.high.high.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env0011000011 : envelope.low.low.high.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env001100001 : envelope.low.low.high.high.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.high.high.low.low.low.low.high env0011000010 env0011000011
private theorem env00110000 : envelope.low.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.high.low.low.low.low env001100000 env001100001
private theorem env0011000100 : envelope.low.low.high.high.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env0011000101 : envelope.low.low.high.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env001100010 : envelope.low.low.high.high.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.high.high.low.low.low.high.low env0011000100 env0011000101
private theorem env001100011 : envelope.low.low.high.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env00110001 : envelope.low.low.high.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.high.high.low.low.low.high env001100010 env001100011
theorem env0011000 : envelope.low.low.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.high.low.low.low env00110000 env00110001
