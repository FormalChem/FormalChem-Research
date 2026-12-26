module

public import FormalChemResearch.EnzymeCRNT.Region1001011S00
public import FormalChemResearch.EnzymeCRNT.Region1001011S01
public import FormalChemResearch.EnzymeCRNT.Region1001011S10
public import FormalChemResearch.EnzymeCRNT.Region1001011S11

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem env10010110 : envelope.high.low.low.high.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.high.low env100101100 env100101101
private theorem env10010111 : envelope.high.low.low.high.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.high.high env100101110 env100101111
theorem env1001011 : envelope.high.low.low.high.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.high env10010110 env10010111
