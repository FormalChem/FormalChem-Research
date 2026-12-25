module

public import FormalChemResearch.EnzymeCRNT.Region101101S00
public import FormalChemResearch.EnzymeCRNT.Region101101S01
public import FormalChemResearch.EnzymeCRNT.Region101101S10
public import FormalChemResearch.EnzymeCRNT.Region101101S11

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem env1011010 : envelope.high.low.high.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.low env10110100 env10110101
private theorem env1011011 : envelope.high.low.high.high.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.high env10110110 env10110111
theorem env101101 : envelope.high.low.high.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high env1011010 env1011011
