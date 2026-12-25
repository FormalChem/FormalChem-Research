module

public import FormalChemResearch.EnzymeCRNT.Region1001100S00
public import FormalChemResearch.EnzymeCRNT.Region1001100S01
public import FormalChemResearch.EnzymeCRNT.Region1001100S10
public import FormalChemResearch.EnzymeCRNT.Region1001100S11

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem env10011000 : envelope.high.low.low.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.low.low env100110000 env100110001
private theorem env10011001 : envelope.high.low.low.high.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.low.high env100110010 env100110011
theorem env1001100 : envelope.high.low.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.low env10011000 env10011001
