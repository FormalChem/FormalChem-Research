module

public import FormalChemResearch.EnzymeCRNT.Product
public import FormalChemResearch.EnzymeCRNT.Envelope0992

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env1111100001 : envelope.high.high.high.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env111110000 : envelope.high.high.high.high.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.high.high.high.high.low.low.low.low env1111100000 env1111100001
private theorem env111110001 : envelope.high.high.high.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env11111000 : envelope.high.high.high.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.high.high.high.high.low.low.low env111110000 env111110001
private theorem env11111001 : envelope.high.high.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env1111100 : envelope.high.high.high.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.high.high.high.high.low.low env11111000 env11111001
private theorem env1111101 : envelope.high.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem env111110 : envelope.high.high.high.high.high.low.nonneg = true :=
  Tree.join envelope.high.high.high.high.high.low env1111100 env1111101
private theorem env111111 : envelope.high.high.high.high.high.high.nonneg = true := by decide +kernel
theorem env11111 : envelope.high.high.high.high.high.nonneg = true :=
  Tree.join envelope.high.high.high.high.high env111110 env111111
