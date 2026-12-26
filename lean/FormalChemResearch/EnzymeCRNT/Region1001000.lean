module

public import FormalChemResearch.EnzymeCRNT.Region1001000S00
public import FormalChemResearch.EnzymeCRNT.Region1001000S01
public import FormalChemResearch.EnzymeCRNT.Region1001000S10
public import FormalChemResearch.EnzymeCRNT.Region1001000S11

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem env10010000 : envelope.high.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.low env100100000 env100100001
private theorem env10010001 : envelope.high.low.low.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.high env100100010 env100100011
theorem env1001000 : envelope.high.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low env10010000 env10010001
