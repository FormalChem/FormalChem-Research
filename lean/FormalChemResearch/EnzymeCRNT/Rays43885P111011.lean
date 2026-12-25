module

public import FormalChemResearch.EnzymeCRNT.Rays43885P111011S000
public import FormalChemResearch.EnzymeCRNT.Rays43885P111011S001
public import FormalChemResearch.EnzymeCRNT.Rays43885P111011S010
public import FormalChemResearch.EnzymeCRNT.Rays43885P111011S011
public import FormalChemResearch.EnzymeCRNT.Rays43885P111011S100
public import FormalChemResearch.EnzymeCRNT.Rays43885P111011S101
public import FormalChemResearch.EnzymeCRNT.Rays43885P111011S110
public import FormalChemResearch.EnzymeCRNT.Rays43885P111011S111

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem checked43885_11101100 : formula43885.high.high.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.high.low.low checked43885_111011000 checked43885_111011001
private theorem checked43885_11101101 : formula43885.high.high.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.high.low.high checked43885_111011010 checked43885_111011011
private theorem checked43885_1110110 : formula43885.high.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.high.low checked43885_11101100 checked43885_11101101
private theorem checked43885_11101110 : formula43885.high.high.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.high.high.low checked43885_111011100 checked43885_111011101
private theorem checked43885_11101111 : formula43885.high.high.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.high.high.high checked43885_111011110 checked43885_111011111
private theorem checked43885_1110111 : formula43885.high.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.high.high checked43885_11101110 checked43885_11101111
theorem checked43885_111011 : formula43885.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.high checked43885_1110110 checked43885_1110111
