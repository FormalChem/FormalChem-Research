module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env111010000 : envelope.high.high.high.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env111010001 : envelope.high.high.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env11101000 : envelope.high.high.high.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.high.high.low.high.low.low.low env111010000 env111010001
private theorem env111010010 : envelope.high.high.high.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env111010011 : envelope.high.high.high.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env11101001 : envelope.high.high.high.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.high.high.low.high.low.low.high env111010010 env111010011
private theorem env1110100 : envelope.high.high.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.high.high.low.high.low.low env11101000 env11101001
private theorem env111010100 : envelope.high.high.high.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env111010101 : envelope.high.high.high.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env11101010 : envelope.high.high.high.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.high.high.low.high.low.high.low env111010100 env111010101
private theorem env11101011 : envelope.high.high.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env1110101 : envelope.high.high.high.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.high.high.low.high.low.high env11101010 env11101011
private theorem env111010 : envelope.high.high.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.high.high.low.high.low env1110100 env1110101
private theorem env111011000 : envelope.high.high.high.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env111011001 : envelope.high.high.high.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env11101100 : envelope.high.high.high.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.high.high.low.high.high.low.low env111011000 env111011001
private theorem env11101101 : envelope.high.high.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env1110110 : envelope.high.high.high.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.high.high.low.high.high.low env11101100 env11101101
private theorem env1110111 : envelope.high.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem env111011 : envelope.high.high.high.low.high.high.nonneg = true :=
  Tree.join envelope.high.high.high.low.high.high env1110110 env1110111
theorem env11101 : envelope.high.high.high.low.high.nonneg = true :=
  Tree.join envelope.high.high.high.low.high env111010 env111011
