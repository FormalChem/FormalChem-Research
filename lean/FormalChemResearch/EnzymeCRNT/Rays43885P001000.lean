module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_00100000000 : formula43885.low.low.high.low.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00100000001 : formula43885.low.low.high.low.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010000000 : formula43885.low.low.high.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.low.low.low.low checked43885_00100000000 checked43885_00100000001
private theorem checked43885_00100000010 : formula43885.low.low.high.low.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00100000011 : formula43885.low.low.high.low.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010000001 : formula43885.low.low.high.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.low.low.low.high checked43885_00100000010 checked43885_00100000011
private theorem checked43885_001000000 : formula43885.low.low.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.low.low.low checked43885_0010000000 checked43885_0010000001
private theorem checked43885_00100000100 : formula43885.low.low.high.low.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00100000101 : formula43885.low.low.high.low.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010000010 : formula43885.low.low.high.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.low.low.high.low checked43885_00100000100 checked43885_00100000101
private theorem checked43885_00100000110 : formula43885.low.low.high.low.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00100000111 : formula43885.low.low.high.low.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010000011 : formula43885.low.low.high.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.low.low.high.high checked43885_00100000110 checked43885_00100000111
private theorem checked43885_001000001 : formula43885.low.low.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.low.low.high checked43885_0010000010 checked43885_0010000011
private theorem checked43885_00100000 : formula43885.low.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.low.low checked43885_001000000 checked43885_001000001
private theorem checked43885_00100001000 : formula43885.low.low.high.low.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00100001001 : formula43885.low.low.high.low.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010000100 : formula43885.low.low.high.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.low.high.low.low checked43885_00100001000 checked43885_00100001001
private theorem checked43885_00100001010 : formula43885.low.low.high.low.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00100001011 : formula43885.low.low.high.low.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010000101 : formula43885.low.low.high.low.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.low.high.low.high checked43885_00100001010 checked43885_00100001011
private theorem checked43885_001000010 : formula43885.low.low.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.low.high.low checked43885_0010000100 checked43885_0010000101
private theorem checked43885_00100001100 : formula43885.low.low.high.low.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00100001101 : formula43885.low.low.high.low.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010000110 : formula43885.low.low.high.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.low.high.high.low checked43885_00100001100 checked43885_00100001101
private theorem checked43885_00100001110 : formula43885.low.low.high.low.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00100001111 : formula43885.low.low.high.low.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010000111 : formula43885.low.low.high.low.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.low.high.high.high checked43885_00100001110 checked43885_00100001111
private theorem checked43885_001000011 : formula43885.low.low.high.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.low.high.high checked43885_0010000110 checked43885_0010000111
private theorem checked43885_00100001 : formula43885.low.low.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.low.high checked43885_001000010 checked43885_001000011
private theorem checked43885_0010000 : formula43885.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.low checked43885_00100000 checked43885_00100001
private theorem checked43885_00100010000 : formula43885.low.low.high.low.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00100010001 : formula43885.low.low.high.low.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010001000 : formula43885.low.low.high.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.high.low.low.low checked43885_00100010000 checked43885_00100010001
private theorem checked43885_00100010010 : formula43885.low.low.high.low.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00100010011 : formula43885.low.low.high.low.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010001001 : formula43885.low.low.high.low.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.high.low.low.high checked43885_00100010010 checked43885_00100010011
private theorem checked43885_001000100 : formula43885.low.low.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.high.low.low checked43885_0010001000 checked43885_0010001001
private theorem checked43885_00100010100 : formula43885.low.low.high.low.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00100010101 : formula43885.low.low.high.low.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010001010 : formula43885.low.low.high.low.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.high.low.high.low checked43885_00100010100 checked43885_00100010101
private theorem checked43885_00100010110 : formula43885.low.low.high.low.low.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00100010111 : formula43885.low.low.high.low.low.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010001011 : formula43885.low.low.high.low.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.high.low.high.high checked43885_00100010110 checked43885_00100010111
private theorem checked43885_001000101 : formula43885.low.low.high.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.high.low.high checked43885_0010001010 checked43885_0010001011
private theorem checked43885_00100010 : formula43885.low.low.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.high.low checked43885_001000100 checked43885_001000101
private theorem checked43885_00100011000 : formula43885.low.low.high.low.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00100011001 : formula43885.low.low.high.low.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010001100 : formula43885.low.low.high.low.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.high.high.low.low checked43885_00100011000 checked43885_00100011001
private theorem checked43885_00100011010 : formula43885.low.low.high.low.low.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00100011011 : formula43885.low.low.high.low.low.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010001101 : formula43885.low.low.high.low.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.high.high.low.high checked43885_00100011010 checked43885_00100011011
private theorem checked43885_001000110 : formula43885.low.low.high.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.high.high.low checked43885_0010001100 checked43885_0010001101
private theorem checked43885_00100011100 : formula43885.low.low.high.low.low.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00100011101 : formula43885.low.low.high.low.low.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010001110 : formula43885.low.low.high.low.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.high.high.high.low checked43885_00100011100 checked43885_00100011101
private theorem checked43885_00100011110 : formula43885.low.low.high.low.low.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00100011111 : formula43885.low.low.high.low.low.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010001111 : formula43885.low.low.high.low.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.high.high.high.high checked43885_00100011110 checked43885_00100011111
private theorem checked43885_001000111 : formula43885.low.low.high.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.high.high.high checked43885_0010001110 checked43885_0010001111
private theorem checked43885_00100011 : formula43885.low.low.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.high.high checked43885_001000110 checked43885_001000111
private theorem checked43885_0010001 : formula43885.low.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low.high checked43885_00100010 checked43885_00100011
theorem checked43885_001000 : formula43885.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.low checked43885_0010000 checked43885_0010001
