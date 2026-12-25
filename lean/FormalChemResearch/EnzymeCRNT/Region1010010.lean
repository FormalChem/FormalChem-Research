module

public import FormalChemResearch.EnzymeCRNT.Region1010010S00
public import FormalChemResearch.EnzymeCRNT.Region1010010S01
public import FormalChemResearch.EnzymeCRNT.Region1010010S10
public import FormalChemResearch.EnzymeCRNT.Region1010010S11

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem env10100100 : envelope.high.low.high.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.low.low env101001000 env101001001
private theorem env10100101 : envelope.high.low.high.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.low.high env101001010 env101001011
theorem env1010010 : envelope.high.low.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.low env10100100 env10100101
