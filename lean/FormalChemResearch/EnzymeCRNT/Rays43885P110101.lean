module

public import FormalChemResearch.EnzymeCRNT.Rays43885P110101S000
public import FormalChemResearch.EnzymeCRNT.Rays43885P110101S001
public import FormalChemResearch.EnzymeCRNT.Rays43885P110101S010
public import FormalChemResearch.EnzymeCRNT.Rays43885P110101S011
public import FormalChemResearch.EnzymeCRNT.Rays43885P110101S100
public import FormalChemResearch.EnzymeCRNT.Rays43885P110101S101
public import FormalChemResearch.EnzymeCRNT.Rays43885P110101S110
public import FormalChemResearch.EnzymeCRNT.Rays43885P110101S111

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem checked43885_11010100 : formula43885.high.high.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.high.low.low checked43885_110101000 checked43885_110101001
private theorem checked43885_11010101 : formula43885.high.high.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.high.low.high checked43885_110101010 checked43885_110101011
private theorem checked43885_1101010 : formula43885.high.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.high.low checked43885_11010100 checked43885_11010101
private theorem checked43885_11010110 : formula43885.high.high.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.high.high.low checked43885_110101100 checked43885_110101101
private theorem checked43885_11010111 : formula43885.high.high.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.high.high.high checked43885_110101110 checked43885_110101111
private theorem checked43885_1101011 : formula43885.high.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.high.high checked43885_11010110 checked43885_11010111
theorem checked43885_110101 : formula43885.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.high checked43885_1101010 checked43885_1101011
