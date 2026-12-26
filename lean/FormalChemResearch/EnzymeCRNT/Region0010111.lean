module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env001011100 : envelope.low.low.high.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem env001011101 : envelope.low.low.high.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem env00101110 : envelope.low.low.high.low.high.high.high.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.high.high.high.low env001011100 env001011101
private theorem env001011110 : envelope.low.low.high.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem env001011111 : envelope.low.low.high.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem env00101111 : envelope.low.low.high.low.high.high.high.high.nonneg = true :=
  Tree.join envelope.low.low.high.low.high.high.high.high env001011110 env001011111
theorem env0010111 : envelope.low.low.high.low.high.high.high.nonneg = true :=
  Tree.join envelope.low.low.high.low.high.high.high env00101110 env00101111
