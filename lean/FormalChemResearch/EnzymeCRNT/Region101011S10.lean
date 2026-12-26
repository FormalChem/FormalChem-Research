module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10101110000 : envelope.high.low.high.low.high.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env10101110001 : envelope.high.low.high.low.high.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env1010111000 : envelope.high.low.high.low.high.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.high.low.low.low env10101110000 env10101110001
private theorem env10101110010 : envelope.high.low.high.low.high.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env10101110011 : envelope.high.low.high.low.high.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env1010111001 : envelope.high.low.high.low.high.high.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.high.low.low.high env10101110010 env10101110011
private theorem env101011100 : envelope.high.low.high.low.high.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.high.low.low env1010111000 env1010111001
private theorem env10101110100 : envelope.high.low.high.low.high.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env10101110101 : envelope.high.low.high.low.high.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env1010111010 : envelope.high.low.high.low.high.high.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.high.low.high.low env10101110100 env10101110101
private theorem env10101110110 : envelope.high.low.high.low.high.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem env10101110111 : envelope.high.low.high.low.high.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem env1010111011 : envelope.high.low.high.low.high.high.high.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.high.low.high.high env10101110110 env10101110111
private theorem env101011101 : envelope.high.low.high.low.high.high.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.high.low.high env1010111010 env1010111011
theorem env10101110 : envelope.high.low.high.low.high.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.high.low env101011100 env101011101
