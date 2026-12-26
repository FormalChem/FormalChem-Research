module

public import FormalChemResearch.EnzymeCRNT.Region1001010S00
public import FormalChemResearch.EnzymeCRNT.Region1001010S01
public import FormalChemResearch.EnzymeCRNT.Region1001010S10
public import FormalChemResearch.EnzymeCRNT.Region1001010S11

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem env10010100 : envelope.high.low.low.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.low.low env100101000 env100101001
private theorem env10010101 : envelope.high.low.low.high.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.low.high env100101010 env100101011
theorem env1001010 : envelope.high.low.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.low env10010100 env10010101
