module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env0111000000 : envelope.low.high.high.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env0111000001 : envelope.low.high.high.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env011100000 : envelope.low.high.high.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.high.high.low.low.low.low.low env0111000000 env0111000001
private theorem env011100001 : envelope.low.high.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env01110000 : envelope.low.high.high.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.high.high.low.low.low.low env011100000 env011100001
private theorem env011100010 : envelope.low.high.high.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env011100011 : envelope.low.high.high.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env01110001 : envelope.low.high.high.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.high.high.high.low.low.low.high env011100010 env011100011
theorem env0111000 : envelope.low.high.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.high.high.low.low.low env01110000 env01110001
