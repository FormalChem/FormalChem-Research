module

public import FormalChemResearch.EnzymeCRNT.Product
public import FormalChemResearch.EnzymeCRNT.Envelope0063

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env0000111000 : envelope.low.low.low.low.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env0000111001 : envelope.low.low.low.low.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env000011100 : envelope.low.low.low.low.high.high.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.high.high.low.low env0000111000 env0000111001
private theorem env000011101 : envelope.low.low.low.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem env00001110 : envelope.low.low.low.low.high.high.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.high.high.low env000011100 env000011101
private theorem env000011110 : envelope.low.low.low.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem env0000111110 : envelope.low.low.low.low.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem env000011111 : envelope.low.low.low.low.high.high.high.high.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.high.high.high.high env0000111110 env0000111111
private theorem env00001111 : envelope.low.low.low.low.high.high.high.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.high.high.high env000011110 env000011111
theorem env0000111 : envelope.low.low.low.low.high.high.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.high.high env00001110 env00001111
