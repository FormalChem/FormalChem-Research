module

public import FormalChemResearch.EnzymeCRNT.Rays43885P110110S000
public import FormalChemResearch.EnzymeCRNT.Rays43885P110110S001
public import FormalChemResearch.EnzymeCRNT.Rays43885P110110S010
public import FormalChemResearch.EnzymeCRNT.Rays43885P110110S011
public import FormalChemResearch.EnzymeCRNT.Rays43885P110110S100
public import FormalChemResearch.EnzymeCRNT.Rays43885P110110S101
public import FormalChemResearch.EnzymeCRNT.Rays43885P110110S110
public import FormalChemResearch.EnzymeCRNT.Rays43885P110110S111

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem checked43885_11011000 : formula43885.high.high.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.low.low.low checked43885_110110000 checked43885_110110001
private theorem checked43885_11011001 : formula43885.high.high.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.low.low.high checked43885_110110010 checked43885_110110011
private theorem checked43885_1101100 : formula43885.high.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.low.low checked43885_11011000 checked43885_11011001
private theorem checked43885_11011010 : formula43885.high.high.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.low.high.low checked43885_110110100 checked43885_110110101
private theorem checked43885_11011011 : formula43885.high.high.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.low.high.high checked43885_110110110 checked43885_110110111
private theorem checked43885_1101101 : formula43885.high.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.low.high checked43885_11011010 checked43885_11011011
theorem checked43885_110110 : formula43885.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.low checked43885_1101100 checked43885_1101101
