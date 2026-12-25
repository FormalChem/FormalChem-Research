module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked65535_100000 : formula65535.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked65535_100001 : formula65535.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked65535_10000 : formula65535.high.low.low.low.low.nonneg = true :=
  Tree.join formula65535.high.low.low.low.low checked65535_100000 checked65535_100001
private theorem checked65535_100010 : formula65535.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked65535_100011 : formula65535.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked65535_10001 : formula65535.high.low.low.low.high.nonneg = true :=
  Tree.join formula65535.high.low.low.low.high checked65535_100010 checked65535_100011
private theorem checked65535_1000 : formula65535.high.low.low.low.nonneg = true :=
  Tree.join formula65535.high.low.low.low checked65535_10000 checked65535_10001
private theorem checked65535_100100 : formula65535.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked65535_100101 : formula65535.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked65535_10010 : formula65535.high.low.low.high.low.nonneg = true :=
  Tree.join formula65535.high.low.low.high.low checked65535_100100 checked65535_100101
private theorem checked65535_100110 : formula65535.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked65535_100111 : formula65535.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked65535_10011 : formula65535.high.low.low.high.high.nonneg = true :=
  Tree.join formula65535.high.low.low.high.high checked65535_100110 checked65535_100111
private theorem checked65535_1001 : formula65535.high.low.low.high.nonneg = true :=
  Tree.join formula65535.high.low.low.high checked65535_10010 checked65535_10011
theorem checked65535_100 : formula65535.high.low.low.nonneg = true :=
  Tree.join formula65535.high.low.low checked65535_1000 checked65535_1001
