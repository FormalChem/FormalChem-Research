module

public import FormalChemResearch.EnzymeCRNT.Region1011000S00
public import FormalChemResearch.EnzymeCRNT.Region1011000S01
public import FormalChemResearch.EnzymeCRNT.Region1011000S10
public import FormalChemResearch.EnzymeCRNT.Region1011000S11

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem env10110000 : envelope.high.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.low.low env101100000 env101100001
private theorem env10110001 : envelope.high.low.high.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.low.high env101100010 env101100011
theorem env1011000 : envelope.high.low.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.low env10110000 env10110001
