module

public import FormalChemResearch.EnzymeCRNT.Region1010011S00
public import FormalChemResearch.EnzymeCRNT.Region1010011S01
public import FormalChemResearch.EnzymeCRNT.Region1010011S10
public import FormalChemResearch.EnzymeCRNT.Region1010011S11

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem env10100110 : envelope.high.low.high.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.high.low env101001100 env101001101
private theorem env10100111 : envelope.high.low.high.low.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.high.high env101001110 env101001111
theorem env1010011 : envelope.high.low.high.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.high env10100110 env10100111
