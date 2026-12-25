module

public import FormalChemResearch.EnzymeCRNT.Region1010000S00
public import FormalChemResearch.EnzymeCRNT.Region1010000S01
public import FormalChemResearch.EnzymeCRNT.Region1010000S10
public import FormalChemResearch.EnzymeCRNT.Region1010000S11

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem env10100000 : envelope.high.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.low env101000000 env101000001
private theorem env10100001 : envelope.high.low.high.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.high env101000010 env101000011
theorem env1010000 : envelope.high.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low env10100000 env10100001
