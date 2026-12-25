module

public import FormalChemResearch.EnzymeCRNT.Region1010100S00
public import FormalChemResearch.EnzymeCRNT.Region1010100S01
public import FormalChemResearch.EnzymeCRNT.Region1010100S10
public import FormalChemResearch.EnzymeCRNT.Region1010100S11

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem env10101000 : envelope.high.low.high.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.low.low env101010000 env101010001
private theorem env10101001 : envelope.high.low.high.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.low.high env101010010 env101010011
theorem env1010100 : envelope.high.low.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.low env10101000 env10101001
