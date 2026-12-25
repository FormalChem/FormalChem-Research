module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_10010000000 : formula43885.high.low.low.high.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10010000001 : formula43885.high.low.low.high.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001000000 : formula43885.high.low.low.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.low.low.low.low checked43885_10010000000 checked43885_10010000001
private theorem checked43885_10010000010 : formula43885.high.low.low.high.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10010000011 : formula43885.high.low.low.high.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001000001 : formula43885.high.low.low.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.low.low.low.high checked43885_10010000010 checked43885_10010000011
private theorem checked43885_100100000 : formula43885.high.low.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.low.low.low checked43885_1001000000 checked43885_1001000001
private theorem checked43885_10010000100 : formula43885.high.low.low.high.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10010000101 : formula43885.high.low.low.high.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001000010 : formula43885.high.low.low.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.low.low.high.low checked43885_10010000100 checked43885_10010000101
private theorem checked43885_10010000110 : formula43885.high.low.low.high.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10010000111 : formula43885.high.low.low.high.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001000011 : formula43885.high.low.low.high.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.low.low.high.high checked43885_10010000110 checked43885_10010000111
private theorem checked43885_100100001 : formula43885.high.low.low.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.low.low.high checked43885_1001000010 checked43885_1001000011
private theorem checked43885_10010000 : formula43885.high.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.low.low checked43885_100100000 checked43885_100100001
private theorem checked43885_10010001000 : formula43885.high.low.low.high.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10010001001 : formula43885.high.low.low.high.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001000100 : formula43885.high.low.low.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.low.high.low.low checked43885_10010001000 checked43885_10010001001
private theorem checked43885_10010001010 : formula43885.high.low.low.high.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10010001011 : formula43885.high.low.low.high.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001000101 : formula43885.high.low.low.high.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.low.high.low.high checked43885_10010001010 checked43885_10010001011
private theorem checked43885_100100010 : formula43885.high.low.low.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.low.high.low checked43885_1001000100 checked43885_1001000101
private theorem checked43885_10010001100 : formula43885.high.low.low.high.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10010001101 : formula43885.high.low.low.high.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001000110 : formula43885.high.low.low.high.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.low.high.high.low checked43885_10010001100 checked43885_10010001101
private theorem checked43885_10010001110 : formula43885.high.low.low.high.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10010001111 : formula43885.high.low.low.high.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001000111 : formula43885.high.low.low.high.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.low.high.high.high checked43885_10010001110 checked43885_10010001111
private theorem checked43885_100100011 : formula43885.high.low.low.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.low.high.high checked43885_1001000110 checked43885_1001000111
private theorem checked43885_10010001 : formula43885.high.low.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.low.high checked43885_100100010 checked43885_100100011
private theorem checked43885_1001000 : formula43885.high.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.low checked43885_10010000 checked43885_10010001
private theorem checked43885_10010010000 : formula43885.high.low.low.high.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10010010001 : formula43885.high.low.low.high.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001001000 : formula43885.high.low.low.high.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.high.low.low.low checked43885_10010010000 checked43885_10010010001
private theorem checked43885_10010010010 : formula43885.high.low.low.high.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10010010011 : formula43885.high.low.low.high.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001001001 : formula43885.high.low.low.high.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.high.low.low.high checked43885_10010010010 checked43885_10010010011
private theorem checked43885_100100100 : formula43885.high.low.low.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.high.low.low checked43885_1001001000 checked43885_1001001001
private theorem checked43885_10010010100 : formula43885.high.low.low.high.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10010010101 : formula43885.high.low.low.high.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001001010 : formula43885.high.low.low.high.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.high.low.high.low checked43885_10010010100 checked43885_10010010101
private theorem checked43885_10010010110 : formula43885.high.low.low.high.low.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10010010111 : formula43885.high.low.low.high.low.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001001011 : formula43885.high.low.low.high.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.high.low.high.high checked43885_10010010110 checked43885_10010010111
private theorem checked43885_100100101 : formula43885.high.low.low.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.high.low.high checked43885_1001001010 checked43885_1001001011
private theorem checked43885_10010010 : formula43885.high.low.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.high.low checked43885_100100100 checked43885_100100101
private theorem checked43885_10010011000 : formula43885.high.low.low.high.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10010011001 : formula43885.high.low.low.high.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001001100 : formula43885.high.low.low.high.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.high.high.low.low checked43885_10010011000 checked43885_10010011001
private theorem checked43885_10010011010 : formula43885.high.low.low.high.low.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10010011011 : formula43885.high.low.low.high.low.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001001101 : formula43885.high.low.low.high.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.high.high.low.high checked43885_10010011010 checked43885_10010011011
private theorem checked43885_100100110 : formula43885.high.low.low.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.high.high.low checked43885_1001001100 checked43885_1001001101
private theorem checked43885_10010011100 : formula43885.high.low.low.high.low.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10010011101 : formula43885.high.low.low.high.low.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001001110 : formula43885.high.low.low.high.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.high.high.high.low checked43885_10010011100 checked43885_10010011101
private theorem checked43885_10010011110 : formula43885.high.low.low.high.low.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10010011111 : formula43885.high.low.low.high.low.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001001111 : formula43885.high.low.low.high.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.high.high.high.high checked43885_10010011110 checked43885_10010011111
private theorem checked43885_100100111 : formula43885.high.low.low.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.high.high.high checked43885_1001001110 checked43885_1001001111
private theorem checked43885_10010011 : formula43885.high.low.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.high.high checked43885_100100110 checked43885_100100111
private theorem checked43885_1001001 : formula43885.high.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low.high checked43885_10010010 checked43885_10010011
theorem checked43885_100100 : formula43885.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.low checked43885_1001000 checked43885_1001001
