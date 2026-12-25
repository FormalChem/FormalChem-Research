module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env0010110000 : envelope.low.low.high.low.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env0010110001 : envelope.low.low.high.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env001011000 : envelope.low.low.high.low.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.high.high.low.low.low env0010110000 env0010110001
private theorem env001011001 : envelope.low.low.high.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env00101100 : envelope.low.low.high.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.high.high.low.low env001011000 env001011001
private theorem env001011010 : envelope.low.low.high.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem env001011011 : envelope.low.low.high.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem env00101101 : envelope.low.low.high.low.high.high.low.high.nonneg = true :=
  Tree.join envelope.low.low.high.low.high.high.low.high env001011010 env001011011
theorem env0010110 : envelope.low.low.high.low.high.high.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.high.high.low env00101100 env00101101
