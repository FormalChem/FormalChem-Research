module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env001101100 : envelope.low.low.high.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem env001101101 : envelope.low.low.high.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env00110110 : envelope.low.low.high.high.low.high.high.low.nonneg = true :=
  Tree.join envelope.low.low.high.high.low.high.high.low env001101100 env001101101
private theorem env001101110 : envelope.low.low.high.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem env001101111 : envelope.low.low.high.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem env00110111 : envelope.low.low.high.high.low.high.high.high.nonneg = true :=
  Tree.join envelope.low.low.high.high.low.high.high.high env001101110 env001101111
theorem env0011011 : envelope.low.low.high.high.low.high.high.nonneg = true :=
  Tree.join envelope.low.low.high.high.low.high.high env00110110 env00110111
