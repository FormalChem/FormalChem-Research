module

public import FormalChemResearch.EnzymeCRNT.Rays65533P00
public import FormalChemResearch.EnzymeCRNT.Rays65533P01
public import FormalChemResearch.EnzymeCRNT.Rays65533P10
public import FormalChemResearch.EnzymeCRNT.Rays65533P11

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked65533_0 : formula65533.low.nonneg = true :=
  Tree.join formula65533.low checked65533_00 checked65533_01
private theorem checked65533_1 : formula65533.high.nonneg = true :=
  Tree.join formula65533.high checked65533_10 checked65533_11
theorem checked65533_all : formula65533.nonneg = true :=
  Tree.join formula65533 checked65533_0 checked65533_1
