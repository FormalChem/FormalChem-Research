module

public import FormalChemResearch.EnzymeCRNT.Region1010001S00
public import FormalChemResearch.EnzymeCRNT.Region1010001S01
public import FormalChemResearch.EnzymeCRNT.Region1010001S10
public import FormalChemResearch.EnzymeCRNT.Region1010001S11

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem env10100010 : envelope.high.low.high.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.high.low env101000100 env101000101
private theorem env10100011 : envelope.high.low.high.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.high.high env101000110 env101000111
theorem env1010001 : envelope.high.low.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.high env10100010 env10100011
