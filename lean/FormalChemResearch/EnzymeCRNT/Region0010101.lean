module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env0010101000 : envelope.low.low.high.low.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env0010101001 : envelope.low.low.high.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env001010100 : envelope.low.low.high.low.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.high.low.high.low.low env0010101000 env0010101001
private theorem env001010101 : envelope.low.low.high.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env00101010 : envelope.low.low.high.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.high.low.high.low env001010100 env001010101
private theorem env001010110 : envelope.low.low.high.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem env001010111 : envelope.low.low.high.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem env00101011 : envelope.low.low.high.low.high.low.high.high.nonneg = true :=
  Tree.join envelope.low.low.high.low.high.low.high.high env001010110 env001010111
theorem env0010101 : envelope.low.low.high.low.high.low.high.nonneg = true :=
  Tree.join envelope.low.low.high.low.high.low.high env00101010 env00101011
