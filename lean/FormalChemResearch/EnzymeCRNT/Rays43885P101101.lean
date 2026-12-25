module

public import FormalChemResearch.EnzymeCRNT.Rays43885P101101S000
public import FormalChemResearch.EnzymeCRNT.Rays43885P101101S001
public import FormalChemResearch.EnzymeCRNT.Rays43885P101101S010
public import FormalChemResearch.EnzymeCRNT.Rays43885P101101S011
public import FormalChemResearch.EnzymeCRNT.Rays43885P101101S100
public import FormalChemResearch.EnzymeCRNT.Rays43885P101101S101
public import FormalChemResearch.EnzymeCRNT.Rays43885P101101S110
public import FormalChemResearch.EnzymeCRNT.Rays43885P101101S111

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem checked43885_10110100 : formula43885.high.low.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.high.low.low checked43885_101101000 checked43885_101101001
private theorem checked43885_10110101 : formula43885.high.low.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.high.low.high checked43885_101101010 checked43885_101101011
private theorem checked43885_1011010 : formula43885.high.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.high.low checked43885_10110100 checked43885_10110101
private theorem checked43885_10110110 : formula43885.high.low.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.high.high.low checked43885_101101100 checked43885_101101101
private theorem checked43885_10110111 : formula43885.high.low.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.high.high.high checked43885_101101110 checked43885_101101111
private theorem checked43885_1011011 : formula43885.high.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.high.high checked43885_10110110 checked43885_10110111
theorem checked43885_101101 : formula43885.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.high checked43885_1011010 checked43885_1011011
