module

public import FormalChemResearch.EnzymeCRNT.Rays43885P101110S000
public import FormalChemResearch.EnzymeCRNT.Rays43885P101110S001
public import FormalChemResearch.EnzymeCRNT.Rays43885P101110S010
public import FormalChemResearch.EnzymeCRNT.Rays43885P101110S011
public import FormalChemResearch.EnzymeCRNT.Rays43885P101110S100
public import FormalChemResearch.EnzymeCRNT.Rays43885P101110S101
public import FormalChemResearch.EnzymeCRNT.Rays43885P101110S110
public import FormalChemResearch.EnzymeCRNT.Rays43885P101110S111

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem checked43885_10111000 : formula43885.high.low.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.low.low.low checked43885_101110000 checked43885_101110001
private theorem checked43885_10111001 : formula43885.high.low.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.low.low.high checked43885_101110010 checked43885_101110011
private theorem checked43885_1011100 : formula43885.high.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.low.low checked43885_10111000 checked43885_10111001
private theorem checked43885_10111010 : formula43885.high.low.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.low.high.low checked43885_101110100 checked43885_101110101
private theorem checked43885_10111011 : formula43885.high.low.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.low.high.high checked43885_101110110 checked43885_101110111
private theorem checked43885_1011101 : formula43885.high.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.low.high checked43885_10111010 checked43885_10111011
theorem checked43885_101110 : formula43885.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.low checked43885_1011100 checked43885_1011101
