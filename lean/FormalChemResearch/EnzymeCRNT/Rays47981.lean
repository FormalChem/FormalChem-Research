module

public import FormalChemResearch.EnzymeCRNT.Rays47981P000
public import FormalChemResearch.EnzymeCRNT.Rays47981P001
public import FormalChemResearch.EnzymeCRNT.Rays47981P010
public import FormalChemResearch.EnzymeCRNT.Rays47981P011
public import FormalChemResearch.EnzymeCRNT.Rays47981P100
public import FormalChemResearch.EnzymeCRNT.Rays47981P101
public import FormalChemResearch.EnzymeCRNT.Rays47981P110
public import FormalChemResearch.EnzymeCRNT.Rays47981P111

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47981_00 : formula47981.low.low.nonneg = true :=
  Tree.join formula47981.low.low checked47981_000 checked47981_001
private theorem checked47981_01 : formula47981.low.high.nonneg = true :=
  Tree.join formula47981.low.high checked47981_010 checked47981_011
private theorem checked47981_0 : formula47981.low.nonneg = true :=
  Tree.join formula47981.low checked47981_00 checked47981_01
private theorem checked47981_10 : formula47981.high.low.nonneg = true :=
  Tree.join formula47981.high.low checked47981_100 checked47981_101
private theorem checked47981_11 : formula47981.high.high.nonneg = true :=
  Tree.join formula47981.high.high checked47981_110 checked47981_111
private theorem checked47981_1 : formula47981.high.nonneg = true :=
  Tree.join formula47981.high checked47981_10 checked47981_11
theorem checked47981_all : formula47981.nonneg = true :=
  Tree.join formula47981 checked47981_0 checked47981_1
