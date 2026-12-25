module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env0011010000 : envelope.low.low.high.high.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env0011010001 : envelope.low.low.high.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env001101000 : envelope.low.low.high.high.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.high.low.high.low.low.low env0011010000 env0011010001
private theorem env001101001 : envelope.low.low.high.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env00110100 : envelope.low.low.high.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.high.low.high.low.low env001101000 env001101001
private theorem env001101010 : envelope.low.low.high.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem env001101011 : envelope.low.low.high.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env00110101 : envelope.low.low.high.high.low.high.low.high.nonneg = true :=
  Tree.join envelope.low.low.high.high.low.high.low.high env001101010 env001101011
theorem env0011010 : envelope.low.low.high.high.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.high.high.low.high.low env00110100 env00110101
