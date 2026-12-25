module

public import FormalChemResearch.EnzymeCRNT.Region101011S00
public import FormalChemResearch.EnzymeCRNT.Region101011S01
public import FormalChemResearch.EnzymeCRNT.Region101011S10
public import FormalChemResearch.EnzymeCRNT.Region101011S11

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem env1010110 : envelope.high.low.high.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.low env10101100 env10101101
private theorem env1010111 : envelope.high.low.high.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.high env10101110 env10101111
theorem env101011 : envelope.high.low.high.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high env1010110 env1010111
