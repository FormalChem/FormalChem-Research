module

public import FormalChemResearch.EnzymeCRNT.Rays43885P110111S000
public import FormalChemResearch.EnzymeCRNT.Rays43885P110111S001
public import FormalChemResearch.EnzymeCRNT.Rays43885P110111S010
public import FormalChemResearch.EnzymeCRNT.Rays43885P110111S011
public import FormalChemResearch.EnzymeCRNT.Rays43885P110111S100
public import FormalChemResearch.EnzymeCRNT.Rays43885P110111S101
public import FormalChemResearch.EnzymeCRNT.Rays43885P110111S110
public import FormalChemResearch.EnzymeCRNT.Rays43885P110111S111

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem checked43885_11011100 : formula43885.high.high.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.high.low.low checked43885_110111000 checked43885_110111001
private theorem checked43885_11011101 : formula43885.high.high.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.high.low.high checked43885_110111010 checked43885_110111011
private theorem checked43885_1101110 : formula43885.high.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.high.low checked43885_11011100 checked43885_11011101
private theorem checked43885_11011110 : formula43885.high.high.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.high.high.low checked43885_110111100 checked43885_110111101
private theorem checked43885_11011111 : formula43885.high.high.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.high.high.high checked43885_110111110 checked43885_110111111
private theorem checked43885_1101111 : formula43885.high.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.high.high checked43885_11011110 checked43885_11011111
theorem checked43885_110111 : formula43885.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.high checked43885_1101110 checked43885_1101111
