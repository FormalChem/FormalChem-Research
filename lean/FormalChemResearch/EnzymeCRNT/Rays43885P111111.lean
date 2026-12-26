module

public import FormalChemResearch.EnzymeCRNT.Rays43885P111111S000
public import FormalChemResearch.EnzymeCRNT.Rays43885P111111S001
public import FormalChemResearch.EnzymeCRNT.Rays43885P111111S010
public import FormalChemResearch.EnzymeCRNT.Rays43885P111111S011
public import FormalChemResearch.EnzymeCRNT.Rays43885P111111S100
public import FormalChemResearch.EnzymeCRNT.Rays43885P111111S101
public import FormalChemResearch.EnzymeCRNT.Rays43885P111111S110
public import FormalChemResearch.EnzymeCRNT.Rays43885P111111S111

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem checked43885_11111100 : formula43885.high.high.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.high.low.low checked43885_111111000 checked43885_111111001
private theorem checked43885_11111101 : formula43885.high.high.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.high.low.high checked43885_111111010 checked43885_111111011
private theorem checked43885_1111110 : formula43885.high.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.high.low checked43885_11111100 checked43885_11111101
private theorem checked43885_11111110 : formula43885.high.high.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.high.high.low checked43885_111111100 checked43885_111111101
private theorem checked43885_11111111 : formula43885.high.high.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.high.high.high checked43885_111111110 checked43885_111111111
private theorem checked43885_1111111 : formula43885.high.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.high.high checked43885_11111110 checked43885_11111111
theorem checked43885_111111 : formula43885.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.high checked43885_1111110 checked43885_1111111
