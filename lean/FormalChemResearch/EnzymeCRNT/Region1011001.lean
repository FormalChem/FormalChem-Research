module

public import FormalChemResearch.EnzymeCRNT.Region1011001S00
public import FormalChemResearch.EnzymeCRNT.Region1011001S01
public import FormalChemResearch.EnzymeCRNT.Region1011001S10
public import FormalChemResearch.EnzymeCRNT.Region1011001S11

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem env10110010 : envelope.high.low.high.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.high.low env101100100 env101100101
private theorem env10110011 : envelope.high.low.high.high.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.high.high env101100110 env101100111
theorem env1011001 : envelope.high.low.high.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.high env10110010 env10110011
