module

public import FormalChemResearch.EnzymeCRNT.Region1010101S00
public import FormalChemResearch.EnzymeCRNT.Region1010101S01
public import FormalChemResearch.EnzymeCRNT.Region1010101S10
public import FormalChemResearch.EnzymeCRNT.Region1010101S11

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem env10101010 : envelope.high.low.high.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.high.low env101010100 env101010101
private theorem env10101011 : envelope.high.low.high.low.high.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.high.high env101010110 env101010111
theorem env1010101 : envelope.high.low.high.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.high env10101010 env10101011
