module

public import FormalChemResearch.EnzymeCRNT.Rays43885P111110S000
public import FormalChemResearch.EnzymeCRNT.Rays43885P111110S001
public import FormalChemResearch.EnzymeCRNT.Rays43885P111110S010
public import FormalChemResearch.EnzymeCRNT.Rays43885P111110S011
public import FormalChemResearch.EnzymeCRNT.Rays43885P111110S100
public import FormalChemResearch.EnzymeCRNT.Rays43885P111110S101
public import FormalChemResearch.EnzymeCRNT.Rays43885P111110S110
public import FormalChemResearch.EnzymeCRNT.Rays43885P111110S111

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem checked43885_11111000 : formula43885.high.high.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.low.low.low checked43885_111110000 checked43885_111110001
private theorem checked43885_11111001 : formula43885.high.high.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.low.low.high checked43885_111110010 checked43885_111110011
private theorem checked43885_1111100 : formula43885.high.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.low.low checked43885_11111000 checked43885_11111001
private theorem checked43885_11111010 : formula43885.high.high.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.low.high.low checked43885_111110100 checked43885_111110101
private theorem checked43885_11111011 : formula43885.high.high.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.low.high.high checked43885_111110110 checked43885_111110111
private theorem checked43885_1111101 : formula43885.high.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.low.high checked43885_11111010 checked43885_11111011
theorem checked43885_111110 : formula43885.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.low checked43885_1111100 checked43885_1111101
