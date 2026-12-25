module

public import FormalChemResearch.EnzymeCRNT.Rays65535P000
public import FormalChemResearch.EnzymeCRNT.Rays65535P001
public import FormalChemResearch.EnzymeCRNT.Rays65535P010
public import FormalChemResearch.EnzymeCRNT.Rays65535P011
public import FormalChemResearch.EnzymeCRNT.Rays65535P100
public import FormalChemResearch.EnzymeCRNT.Rays65535P101
public import FormalChemResearch.EnzymeCRNT.Rays65535P110
public import FormalChemResearch.EnzymeCRNT.Rays65535P111

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked65535_00 : formula65535.low.low.nonneg = true :=
  Tree.join formula65535.low.low checked65535_000 checked65535_001
private theorem checked65535_01 : formula65535.low.high.nonneg = true :=
  Tree.join formula65535.low.high checked65535_010 checked65535_011
private theorem checked65535_0 : formula65535.low.nonneg = true :=
  Tree.join formula65535.low checked65535_00 checked65535_01
private theorem checked65535_10 : formula65535.high.low.nonneg = true :=
  Tree.join formula65535.high.low checked65535_100 checked65535_101
private theorem checked65535_11 : formula65535.high.high.nonneg = true :=
  Tree.join formula65535.high.high checked65535_110 checked65535_111
private theorem checked65535_1 : formula65535.high.nonneg = true :=
  Tree.join formula65535.high checked65535_10 checked65535_11
theorem checked65535_all : formula65535.nonneg = true :=
  Tree.join formula65535 checked65535_0 checked65535_1
