module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_10001000000 : formula43885.high.low.low.low.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10001000001 : formula43885.high.low.low.low.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000100000 : formula43885.high.low.low.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.low.low.low.low checked43885_10001000000 checked43885_10001000001
private theorem checked43885_10001000010 : formula43885.high.low.low.low.high.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10001000011 : formula43885.high.low.low.low.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000100001 : formula43885.high.low.low.low.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.low.low.low.high checked43885_10001000010 checked43885_10001000011
private theorem checked43885_100010000 : formula43885.high.low.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.low.low.low checked43885_1000100000 checked43885_1000100001
private theorem checked43885_10001000100 : formula43885.high.low.low.low.high.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10001000101 : formula43885.high.low.low.low.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000100010 : formula43885.high.low.low.low.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.low.low.high.low checked43885_10001000100 checked43885_10001000101
private theorem checked43885_10001000110 : formula43885.high.low.low.low.high.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10001000111 : formula43885.high.low.low.low.high.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000100011 : formula43885.high.low.low.low.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.low.low.high.high checked43885_10001000110 checked43885_10001000111
private theorem checked43885_100010001 : formula43885.high.low.low.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.low.low.high checked43885_1000100010 checked43885_1000100011
private theorem checked43885_10001000 : formula43885.high.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.low.low checked43885_100010000 checked43885_100010001
private theorem checked43885_10001001000 : formula43885.high.low.low.low.high.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10001001001 : formula43885.high.low.low.low.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000100100 : formula43885.high.low.low.low.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.low.high.low.low checked43885_10001001000 checked43885_10001001001
private theorem checked43885_10001001010 : formula43885.high.low.low.low.high.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10001001011 : formula43885.high.low.low.low.high.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000100101 : formula43885.high.low.low.low.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.low.high.low.high checked43885_10001001010 checked43885_10001001011
private theorem checked43885_100010010 : formula43885.high.low.low.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.low.high.low checked43885_1000100100 checked43885_1000100101
private theorem checked43885_10001001100 : formula43885.high.low.low.low.high.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10001001101 : formula43885.high.low.low.low.high.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000100110 : formula43885.high.low.low.low.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.low.high.high.low checked43885_10001001100 checked43885_10001001101
private theorem checked43885_10001001110 : formula43885.high.low.low.low.high.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10001001111 : formula43885.high.low.low.low.high.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000100111 : formula43885.high.low.low.low.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.low.high.high.high checked43885_10001001110 checked43885_10001001111
private theorem checked43885_100010011 : formula43885.high.low.low.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.low.high.high checked43885_1000100110 checked43885_1000100111
private theorem checked43885_10001001 : formula43885.high.low.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.low.high checked43885_100010010 checked43885_100010011
private theorem checked43885_1000100 : formula43885.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.low checked43885_10001000 checked43885_10001001
private theorem checked43885_10001010000 : formula43885.high.low.low.low.high.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10001010001 : formula43885.high.low.low.low.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000101000 : formula43885.high.low.low.low.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.high.low.low.low checked43885_10001010000 checked43885_10001010001
private theorem checked43885_10001010010 : formula43885.high.low.low.low.high.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10001010011 : formula43885.high.low.low.low.high.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000101001 : formula43885.high.low.low.low.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.high.low.low.high checked43885_10001010010 checked43885_10001010011
private theorem checked43885_100010100 : formula43885.high.low.low.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.high.low.low checked43885_1000101000 checked43885_1000101001
private theorem checked43885_10001010100 : formula43885.high.low.low.low.high.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10001010101 : formula43885.high.low.low.low.high.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000101010 : formula43885.high.low.low.low.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.high.low.high.low checked43885_10001010100 checked43885_10001010101
private theorem checked43885_10001010110 : formula43885.high.low.low.low.high.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10001010111 : formula43885.high.low.low.low.high.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000101011 : formula43885.high.low.low.low.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.high.low.high.high checked43885_10001010110 checked43885_10001010111
private theorem checked43885_100010101 : formula43885.high.low.low.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.high.low.high checked43885_1000101010 checked43885_1000101011
private theorem checked43885_10001010 : formula43885.high.low.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.high.low checked43885_100010100 checked43885_100010101
private theorem checked43885_10001011000 : formula43885.high.low.low.low.high.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10001011001 : formula43885.high.low.low.low.high.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000101100 : formula43885.high.low.low.low.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.high.high.low.low checked43885_10001011000 checked43885_10001011001
private theorem checked43885_10001011010 : formula43885.high.low.low.low.high.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10001011011 : formula43885.high.low.low.low.high.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000101101 : formula43885.high.low.low.low.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.high.high.low.high checked43885_10001011010 checked43885_10001011011
private theorem checked43885_100010110 : formula43885.high.low.low.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.high.high.low checked43885_1000101100 checked43885_1000101101
private theorem checked43885_10001011100 : formula43885.high.low.low.low.high.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10001011101 : formula43885.high.low.low.low.high.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000101110 : formula43885.high.low.low.low.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.high.high.high.low checked43885_10001011100 checked43885_10001011101
private theorem checked43885_10001011110 : formula43885.high.low.low.low.high.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10001011111 : formula43885.high.low.low.low.high.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000101111 : formula43885.high.low.low.low.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.high.high.high.high checked43885_10001011110 checked43885_10001011111
private theorem checked43885_100010111 : formula43885.high.low.low.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.high.high.high checked43885_1000101110 checked43885_1000101111
private theorem checked43885_10001011 : formula43885.high.low.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.high.high checked43885_100010110 checked43885_100010111
private theorem checked43885_1000101 : formula43885.high.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low.high checked43885_10001010 checked43885_10001011
theorem checked43885_100010 : formula43885.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.low checked43885_1000100 checked43885_1000101
