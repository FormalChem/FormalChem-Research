module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env011110000 : envelope.low.high.high.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env011110001 : envelope.low.high.high.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env01111000 : envelope.low.high.high.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.high.high.high.low.low.low env011110000 env011110001
private theorem env011110010 : envelope.low.high.high.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env011110011 : envelope.low.high.high.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env01111001 : envelope.low.high.high.high.high.low.low.high.nonneg = true :=
  Tree.join envelope.low.high.high.high.high.low.low.high env011110010 env011110011
private theorem env0111100 : envelope.low.high.high.high.high.low.low.nonneg = true :=
  Tree.join envelope.low.high.high.high.high.low.low env01111000 env01111001
private theorem env011110100 : envelope.low.high.high.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env011110101 : envelope.low.high.high.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env01111010 : envelope.low.high.high.high.high.low.high.low.nonneg = true :=
  Tree.join envelope.low.high.high.high.high.low.high.low env011110100 env011110101
private theorem env01111011 : envelope.low.high.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem env0111101 : envelope.low.high.high.high.high.low.high.nonneg = true :=
  Tree.join envelope.low.high.high.high.high.low.high env01111010 env01111011
private theorem env011110 : envelope.low.high.high.high.high.low.nonneg = true :=
  Tree.join envelope.low.high.high.high.high.low env0111100 env0111101
private theorem env011111000 : envelope.low.high.high.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env011111001 : envelope.low.high.high.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env01111100 : envelope.low.high.high.high.high.high.low.low.nonneg = true :=
  Tree.join envelope.low.high.high.high.high.high.low.low env011111000 env011111001
private theorem env01111101 : envelope.low.high.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem env0111110 : envelope.low.high.high.high.high.high.low.nonneg = true :=
  Tree.join envelope.low.high.high.high.high.high.low env01111100 env01111101
private theorem env0111111 : envelope.low.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem env011111 : envelope.low.high.high.high.high.high.nonneg = true :=
  Tree.join envelope.low.high.high.high.high.high env0111110 env0111111
theorem env01111 : envelope.low.high.high.high.high.nonneg = true :=
  Tree.join envelope.low.high.high.high.high env011110 env011111
