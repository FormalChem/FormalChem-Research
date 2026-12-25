module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47741_0000000 : formula47741.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked47741_0000001 : formula47741.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked47741_000000 : formula47741.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula47741.low.low.low.low.low.low checked47741_0000000 checked47741_0000001
private theorem checked47741_0000010 : formula47741.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked47741_0000011 : formula47741.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked47741_000001 : formula47741.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula47741.low.low.low.low.low.high checked47741_0000010 checked47741_0000011
private theorem checked47741_00000 : formula47741.low.low.low.low.low.nonneg = true :=
  Tree.join formula47741.low.low.low.low.low checked47741_000000 checked47741_000001
private theorem checked47741_0000100 : formula47741.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked47741_0000101 : formula47741.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked47741_000010 : formula47741.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula47741.low.low.low.low.high.low checked47741_0000100 checked47741_0000101
private theorem checked47741_0000110 : formula47741.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked47741_0000111 : formula47741.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked47741_000011 : formula47741.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula47741.low.low.low.low.high.high checked47741_0000110 checked47741_0000111
private theorem checked47741_00001 : formula47741.low.low.low.low.high.nonneg = true :=
  Tree.join formula47741.low.low.low.low.high checked47741_000010 checked47741_000011
private theorem checked47741_0000 : formula47741.low.low.low.low.nonneg = true :=
  Tree.join formula47741.low.low.low.low checked47741_00000 checked47741_00001
private theorem checked47741_0001000 : formula47741.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked47741_0001001 : formula47741.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked47741_000100 : formula47741.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula47741.low.low.low.high.low.low checked47741_0001000 checked47741_0001001
private theorem checked47741_0001010 : formula47741.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked47741_0001011 : formula47741.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked47741_000101 : formula47741.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula47741.low.low.low.high.low.high checked47741_0001010 checked47741_0001011
private theorem checked47741_00010 : formula47741.low.low.low.high.low.nonneg = true :=
  Tree.join formula47741.low.low.low.high.low checked47741_000100 checked47741_000101
private theorem checked47741_0001100 : formula47741.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked47741_0001101 : formula47741.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked47741_000110 : formula47741.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula47741.low.low.low.high.high.low checked47741_0001100 checked47741_0001101
private theorem checked47741_0001110 : formula47741.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked47741_0001111 : formula47741.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked47741_000111 : formula47741.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula47741.low.low.low.high.high.high checked47741_0001110 checked47741_0001111
private theorem checked47741_00011 : formula47741.low.low.low.high.high.nonneg = true :=
  Tree.join formula47741.low.low.low.high.high checked47741_000110 checked47741_000111
private theorem checked47741_0001 : formula47741.low.low.low.high.nonneg = true :=
  Tree.join formula47741.low.low.low.high checked47741_00010 checked47741_00011
theorem checked47741_000 : formula47741.low.low.low.nonneg = true :=
  Tree.join formula47741.low.low.low checked47741_0000 checked47741_0001
