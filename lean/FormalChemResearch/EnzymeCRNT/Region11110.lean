module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env111100000 : envelope.high.high.high.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env111100001 : envelope.high.high.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env11110000 : envelope.high.high.high.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.high.high.high.low.low.low.low env111100000 env111100001
private theorem env111100010 : envelope.high.high.high.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env111100011 : envelope.high.high.high.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env11110001 : envelope.high.high.high.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.high.high.high.low.low.low.high env111100010 env111100011
private theorem env1111000 : envelope.high.high.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.high.high.high.low.low.low env11110000 env11110001
private theorem env111100100 : envelope.high.high.high.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env111100101 : envelope.high.high.high.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env11110010 : envelope.high.high.high.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.high.high.high.low.low.high.low env111100100 env111100101
private theorem env11110011 : envelope.high.high.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env1111001 : envelope.high.high.high.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.high.high.high.low.low.high env11110010 env11110011
private theorem env111100 : envelope.high.high.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.high.high.high.low.low env1111000 env1111001
private theorem env111101000 : envelope.high.high.high.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env111101001 : envelope.high.high.high.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env11110100 : envelope.high.high.high.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.high.high.high.low.high.low.low env111101000 env111101001
private theorem env11110101 : envelope.high.high.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env1111010 : envelope.high.high.high.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.high.high.high.low.high.low env11110100 env11110101
private theorem env1111011 : envelope.high.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem env111101 : envelope.high.high.high.high.low.high.nonneg = true :=
  Tree.join envelope.high.high.high.high.low.high env1111010 env1111011
theorem env11110 : envelope.high.high.high.high.low.nonneg = true :=
  Tree.join envelope.high.high.high.high.low env111100 env111101
