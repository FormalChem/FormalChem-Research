module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_00110000000 : formula43885.low.low.high.high.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00110000001 : formula43885.low.low.high.high.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011000000 : formula43885.low.low.high.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.low.low.low.low checked43885_00110000000 checked43885_00110000001
private theorem checked43885_00110000010 : formula43885.low.low.high.high.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00110000011 : formula43885.low.low.high.high.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011000001 : formula43885.low.low.high.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.low.low.low.high checked43885_00110000010 checked43885_00110000011
private theorem checked43885_001100000 : formula43885.low.low.high.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.low.low.low checked43885_0011000000 checked43885_0011000001
private theorem checked43885_00110000100 : formula43885.low.low.high.high.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00110000101 : formula43885.low.low.high.high.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011000010 : formula43885.low.low.high.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.low.low.high.low checked43885_00110000100 checked43885_00110000101
private theorem checked43885_00110000110 : formula43885.low.low.high.high.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00110000111 : formula43885.low.low.high.high.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011000011 : formula43885.low.low.high.high.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.low.low.high.high checked43885_00110000110 checked43885_00110000111
private theorem checked43885_001100001 : formula43885.low.low.high.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.low.low.high checked43885_0011000010 checked43885_0011000011
private theorem checked43885_00110000 : formula43885.low.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.low.low checked43885_001100000 checked43885_001100001
private theorem checked43885_00110001000 : formula43885.low.low.high.high.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00110001001 : formula43885.low.low.high.high.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011000100 : formula43885.low.low.high.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.low.high.low.low checked43885_00110001000 checked43885_00110001001
private theorem checked43885_00110001010 : formula43885.low.low.high.high.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00110001011 : formula43885.low.low.high.high.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011000101 : formula43885.low.low.high.high.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.low.high.low.high checked43885_00110001010 checked43885_00110001011
private theorem checked43885_001100010 : formula43885.low.low.high.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.low.high.low checked43885_0011000100 checked43885_0011000101
private theorem checked43885_00110001100 : formula43885.low.low.high.high.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00110001101 : formula43885.low.low.high.high.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011000110 : formula43885.low.low.high.high.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.low.high.high.low checked43885_00110001100 checked43885_00110001101
private theorem checked43885_00110001110 : formula43885.low.low.high.high.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00110001111 : formula43885.low.low.high.high.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011000111 : formula43885.low.low.high.high.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.low.high.high.high checked43885_00110001110 checked43885_00110001111
private theorem checked43885_001100011 : formula43885.low.low.high.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.low.high.high checked43885_0011000110 checked43885_0011000111
private theorem checked43885_00110001 : formula43885.low.low.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.low.high checked43885_001100010 checked43885_001100011
private theorem checked43885_0011000 : formula43885.low.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.low checked43885_00110000 checked43885_00110001
private theorem checked43885_00110010000 : formula43885.low.low.high.high.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00110010001 : formula43885.low.low.high.high.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011001000 : formula43885.low.low.high.high.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.high.low.low.low checked43885_00110010000 checked43885_00110010001
private theorem checked43885_00110010010 : formula43885.low.low.high.high.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00110010011 : formula43885.low.low.high.high.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011001001 : formula43885.low.low.high.high.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.high.low.low.high checked43885_00110010010 checked43885_00110010011
private theorem checked43885_001100100 : formula43885.low.low.high.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.high.low.low checked43885_0011001000 checked43885_0011001001
private theorem checked43885_00110010100 : formula43885.low.low.high.high.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00110010101 : formula43885.low.low.high.high.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011001010 : formula43885.low.low.high.high.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.high.low.high.low checked43885_00110010100 checked43885_00110010101
private theorem checked43885_00110010110 : formula43885.low.low.high.high.low.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00110010111 : formula43885.low.low.high.high.low.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011001011 : formula43885.low.low.high.high.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.high.low.high.high checked43885_00110010110 checked43885_00110010111
private theorem checked43885_001100101 : formula43885.low.low.high.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.high.low.high checked43885_0011001010 checked43885_0011001011
private theorem checked43885_00110010 : formula43885.low.low.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.high.low checked43885_001100100 checked43885_001100101
private theorem checked43885_00110011000 : formula43885.low.low.high.high.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00110011001 : formula43885.low.low.high.high.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011001100 : formula43885.low.low.high.high.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.high.high.low.low checked43885_00110011000 checked43885_00110011001
private theorem checked43885_00110011010 : formula43885.low.low.high.high.low.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00110011011 : formula43885.low.low.high.high.low.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011001101 : formula43885.low.low.high.high.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.high.high.low.high checked43885_00110011010 checked43885_00110011011
private theorem checked43885_001100110 : formula43885.low.low.high.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.high.high.low checked43885_0011001100 checked43885_0011001101
private theorem checked43885_00110011100 : formula43885.low.low.high.high.low.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00110011101 : formula43885.low.low.high.high.low.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011001110 : formula43885.low.low.high.high.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.high.high.high.low checked43885_00110011100 checked43885_00110011101
private theorem checked43885_00110011110 : formula43885.low.low.high.high.low.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00110011111 : formula43885.low.low.high.high.low.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011001111 : formula43885.low.low.high.high.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.high.high.high.high checked43885_00110011110 checked43885_00110011111
private theorem checked43885_001100111 : formula43885.low.low.high.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.high.high.high checked43885_0011001110 checked43885_0011001111
private theorem checked43885_00110011 : formula43885.low.low.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.high.high checked43885_001100110 checked43885_001100111
private theorem checked43885_0011001 : formula43885.low.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low.high checked43885_00110010 checked43885_00110011
theorem checked43885_001100 : formula43885.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.low checked43885_0011000 checked43885_0011001
