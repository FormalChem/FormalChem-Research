module

public import FormalChemResearch.EnzymeCRNT.Rays43885P111101S000
public import FormalChemResearch.EnzymeCRNT.Rays43885P111101S001
public import FormalChemResearch.EnzymeCRNT.Rays43885P111101S010
public import FormalChemResearch.EnzymeCRNT.Rays43885P111101S011
public import FormalChemResearch.EnzymeCRNT.Rays43885P111101S100
public import FormalChemResearch.EnzymeCRNT.Rays43885P111101S101
public import FormalChemResearch.EnzymeCRNT.Rays43885P111101S110
public import FormalChemResearch.EnzymeCRNT.Rays43885P111101S111

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem checked43885_11110100 : formula43885.high.high.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.high.low.low checked43885_111101000 checked43885_111101001
private theorem checked43885_11110101 : formula43885.high.high.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.high.low.high checked43885_111101010 checked43885_111101011
private theorem checked43885_1111010 : formula43885.high.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.high.low checked43885_11110100 checked43885_11110101
private theorem checked43885_11110110 : formula43885.high.high.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.high.high.low checked43885_111101100 checked43885_111101101
private theorem checked43885_11110111 : formula43885.high.high.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.high.high.high checked43885_111101110 checked43885_111101111
private theorem checked43885_1111011 : formula43885.high.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.high.high checked43885_11110110 checked43885_11110111
theorem checked43885_111101 : formula43885.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.high checked43885_1111010 checked43885_1111011
