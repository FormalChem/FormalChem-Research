module

public import FormalChemResearch.EnzymeCRNT.Rays43885P111010S000
public import FormalChemResearch.EnzymeCRNT.Rays43885P111010S001
public import FormalChemResearch.EnzymeCRNT.Rays43885P111010S010
public import FormalChemResearch.EnzymeCRNT.Rays43885P111010S011
public import FormalChemResearch.EnzymeCRNT.Rays43885P111010S100
public import FormalChemResearch.EnzymeCRNT.Rays43885P111010S101
public import FormalChemResearch.EnzymeCRNT.Rays43885P111010S110
public import FormalChemResearch.EnzymeCRNT.Rays43885P111010S111

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

private theorem checked43885_11101000 : formula43885.high.high.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.low.low.low checked43885_111010000 checked43885_111010001
private theorem checked43885_11101001 : formula43885.high.high.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.low.low.high checked43885_111010010 checked43885_111010011
private theorem checked43885_1110100 : formula43885.high.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.low.low checked43885_11101000 checked43885_11101001
private theorem checked43885_11101010 : formula43885.high.high.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.low.high.low checked43885_111010100 checked43885_111010101
private theorem checked43885_11101011 : formula43885.high.high.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.low.high.high checked43885_111010110 checked43885_111010111
private theorem checked43885_1110101 : formula43885.high.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.low.high checked43885_11101010 checked43885_11101011
theorem checked43885_111010 : formula43885.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.low checked43885_1110100 checked43885_1110101
