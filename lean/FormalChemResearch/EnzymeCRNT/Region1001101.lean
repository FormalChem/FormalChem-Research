module

public import FormalChemResearch.EnzymeCRNT.Region1001101S00
public import FormalChemResearch.EnzymeCRNT.Region1001101S01
public import FormalChemResearch.EnzymeCRNT.Region1001101S10
public import FormalChemResearch.EnzymeCRNT.Region1001101S11

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem env10011010 : envelope.high.low.low.high.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.high.low env100110100 env100110101
private theorem env10011011 : envelope.high.low.low.high.high.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.high.high env100110110 env100110111
theorem env1001101 : envelope.high.low.low.high.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.high env10011010 env10011011
