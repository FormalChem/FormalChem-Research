module

public import FormalChemResearch.EnzymeCRNT.Product
public import FormalChemResearch.EnzymeCRNT.Envelope0381

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env010111000 : envelope.low.high.low.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env010111001 : envelope.low.high.low.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env01011100 : envelope.low.high.low.high.high.high.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.high.high.high.low.low env010111000 env010111001
private theorem env010111010 : envelope.low.high.low.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem env010111011 : envelope.low.high.low.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem env01011101 : envelope.low.high.low.high.high.high.low.high.nonneg = true :=
  Tree.join envelope.low.high.low.high.high.high.low.high env010111010 env010111011
private theorem env0101110 : envelope.low.high.low.high.high.high.low.nonneg = true :=
  Tree.join envelope.low.high.low.high.high.high.low env01011100 env01011101
private theorem env010111100 : envelope.low.high.low.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem env010111101 : envelope.low.high.low.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem env01011110 : envelope.low.high.low.high.high.high.high.low.nonneg = true :=
  Tree.join envelope.low.high.low.high.high.high.high.low env010111100 env010111101
private theorem env0101111100 : envelope.low.high.low.high.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem env010111110 : envelope.low.high.low.high.high.high.high.high.low.nonneg = true :=
  Tree.join envelope.low.high.low.high.high.high.high.high.low env0101111100 env0101111101
private theorem env010111111 : envelope.low.high.low.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem env01011111 : envelope.low.high.low.high.high.high.high.high.nonneg = true :=
  Tree.join envelope.low.high.low.high.high.high.high.high env010111110 env010111111
private theorem env0101111 : envelope.low.high.low.high.high.high.high.nonneg = true :=
  Tree.join envelope.low.high.low.high.high.high.high env01011110 env01011111
theorem env010111 : envelope.low.high.low.high.high.high.nonneg = true :=
  Tree.join envelope.low.high.low.high.high.high env0101110 env0101111
