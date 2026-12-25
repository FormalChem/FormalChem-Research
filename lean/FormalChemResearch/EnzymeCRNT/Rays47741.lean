module

public import FormalChemResearch.EnzymeCRNT.Rays47741P000
public import FormalChemResearch.EnzymeCRNT.Rays47741P001
public import FormalChemResearch.EnzymeCRNT.Rays47741P010
public import FormalChemResearch.EnzymeCRNT.Rays47741P011
public import FormalChemResearch.EnzymeCRNT.Rays47741P100
public import FormalChemResearch.EnzymeCRNT.Rays47741P101
public import FormalChemResearch.EnzymeCRNT.Rays47741P110
public import FormalChemResearch.EnzymeCRNT.Rays47741P111

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47741_00 : formula47741.low.low.nonneg = true :=
  Tree.join formula47741.low.low checked47741_000 checked47741_001
private theorem checked47741_01 : formula47741.low.high.nonneg = true :=
  Tree.join formula47741.low.high checked47741_010 checked47741_011
private theorem checked47741_0 : formula47741.low.nonneg = true :=
  Tree.join formula47741.low checked47741_00 checked47741_01
private theorem checked47741_10 : formula47741.high.low.nonneg = true :=
  Tree.join formula47741.high.low checked47741_100 checked47741_101
private theorem checked47741_11 : formula47741.high.high.nonneg = true :=
  Tree.join formula47741.high.high checked47741_110 checked47741_111
private theorem checked47741_1 : formula47741.high.nonneg = true :=
  Tree.join formula47741.high checked47741_10 checked47741_11
theorem checked47741_all : formula47741.nonneg = true :=
  Tree.join formula47741 checked47741_0 checked47741_1
