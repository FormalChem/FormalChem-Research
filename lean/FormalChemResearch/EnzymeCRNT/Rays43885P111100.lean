module

public import FormalChemResearch.EnzymeCRNT.Rays43885P111100S000
public import FormalChemResearch.EnzymeCRNT.Rays43885P111100S001
public import FormalChemResearch.EnzymeCRNT.Rays43885P111100S010
public import FormalChemResearch.EnzymeCRNT.Rays43885P111100S011
public import FormalChemResearch.EnzymeCRNT.Rays43885P111100S100
public import FormalChemResearch.EnzymeCRNT.Rays43885P111100S101
public import FormalChemResearch.EnzymeCRNT.Rays43885P111100S110
public import FormalChemResearch.EnzymeCRNT.Rays43885P111100S111

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem checked43885_11110000 : formula43885.high.high.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.low.low.low checked43885_111100000 checked43885_111100001
private theorem checked43885_11110001 : formula43885.high.high.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.low.low.high checked43885_111100010 checked43885_111100011
private theorem checked43885_1111000 : formula43885.high.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.low.low checked43885_11110000 checked43885_11110001
private theorem checked43885_11110010 : formula43885.high.high.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.low.high.low checked43885_111100100 checked43885_111100101
private theorem checked43885_11110011 : formula43885.high.high.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.low.high.high checked43885_111100110 checked43885_111100111
private theorem checked43885_1111001 : formula43885.high.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.low.high checked43885_11110010 checked43885_11110011
theorem checked43885_111100 : formula43885.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low.low checked43885_1111000 checked43885_1111001
