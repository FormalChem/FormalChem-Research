module

public import FormalChemResearch.EnzymeCRNT.Rays43885P111001S000
public import FormalChemResearch.EnzymeCRNT.Rays43885P111001S001
public import FormalChemResearch.EnzymeCRNT.Rays43885P111001S010
public import FormalChemResearch.EnzymeCRNT.Rays43885P111001S011
public import FormalChemResearch.EnzymeCRNT.Rays43885P111001S100
public import FormalChemResearch.EnzymeCRNT.Rays43885P111001S101
public import FormalChemResearch.EnzymeCRNT.Rays43885P111001S110
public import FormalChemResearch.EnzymeCRNT.Rays43885P111001S111

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem checked43885_11100100 : formula43885.high.high.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.high.low.low checked43885_111001000 checked43885_111001001
private theorem checked43885_11100101 : formula43885.high.high.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.high.low.high checked43885_111001010 checked43885_111001011
private theorem checked43885_1110010 : formula43885.high.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.high.low checked43885_11100100 checked43885_11100101
private theorem checked43885_11100110 : formula43885.high.high.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.high.high.low checked43885_111001100 checked43885_111001101
private theorem checked43885_11100111 : formula43885.high.high.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.high.high.high checked43885_111001110 checked43885_111001111
private theorem checked43885_1110011 : formula43885.high.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.high.high checked43885_11100110 checked43885_11100111
theorem checked43885_111001 : formula43885.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.high checked43885_1110010 checked43885_1110011
