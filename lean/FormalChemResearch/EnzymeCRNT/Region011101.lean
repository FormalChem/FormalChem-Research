module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env011101000 : envelope.low.high.high.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env011101001 : envelope.low.high.high.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env01110100 : envelope.low.high.high.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.high.high.high.low.high.low.low env011101000 env011101001
private theorem env011101010 : envelope.low.high.high.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem env011101011 : envelope.low.high.high.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env01110101 : envelope.low.high.high.high.low.high.low.high.nonneg = true :=
  Tree.join envelope.low.high.high.high.low.high.low.high env011101010 env011101011
private theorem env0111010 : envelope.low.high.high.high.low.high.low.nonneg = true :=
  Tree.join envelope.low.high.high.high.low.high.low env01110100 env01110101
private theorem env011101100 : envelope.low.high.high.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem env011101101 : envelope.low.high.high.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env01110110 : envelope.low.high.high.high.low.high.high.low.nonneg = true :=
  Tree.join envelope.low.high.high.high.low.high.high.low env011101100 env011101101
private theorem env01110111 : envelope.low.high.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem env0111011 : envelope.low.high.high.high.low.high.high.nonneg = true :=
  Tree.join envelope.low.high.high.high.low.high.high env01110110 env01110111
theorem env011101 : envelope.low.high.high.high.low.high.nonneg = true :=
  Tree.join envelope.low.high.high.high.low.high env0111010 env0111011
