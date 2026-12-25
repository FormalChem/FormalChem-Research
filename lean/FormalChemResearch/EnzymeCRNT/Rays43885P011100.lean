module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_01110000000 : formula43885.low.high.high.high.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01110000001 : formula43885.low.high.high.high.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111000000 : formula43885.low.high.high.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.low.low.low.low checked43885_01110000000 checked43885_01110000001
private theorem checked43885_01110000010 : formula43885.low.high.high.high.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01110000011 : formula43885.low.high.high.high.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111000001 : formula43885.low.high.high.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.low.low.low.high checked43885_01110000010 checked43885_01110000011
private theorem checked43885_011100000 : formula43885.low.high.high.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.low.low.low checked43885_0111000000 checked43885_0111000001
private theorem checked43885_01110000100 : formula43885.low.high.high.high.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01110000101 : formula43885.low.high.high.high.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111000010 : formula43885.low.high.high.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.low.low.high.low checked43885_01110000100 checked43885_01110000101
private theorem checked43885_01110000110 : formula43885.low.high.high.high.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01110000111 : formula43885.low.high.high.high.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111000011 : formula43885.low.high.high.high.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.low.low.high.high checked43885_01110000110 checked43885_01110000111
private theorem checked43885_011100001 : formula43885.low.high.high.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.low.low.high checked43885_0111000010 checked43885_0111000011
private theorem checked43885_01110000 : formula43885.low.high.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.low.low checked43885_011100000 checked43885_011100001
private theorem checked43885_01110001000 : formula43885.low.high.high.high.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01110001001 : formula43885.low.high.high.high.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111000100 : formula43885.low.high.high.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.low.high.low.low checked43885_01110001000 checked43885_01110001001
private theorem checked43885_01110001010 : formula43885.low.high.high.high.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01110001011 : formula43885.low.high.high.high.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111000101 : formula43885.low.high.high.high.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.low.high.low.high checked43885_01110001010 checked43885_01110001011
private theorem checked43885_011100010 : formula43885.low.high.high.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.low.high.low checked43885_0111000100 checked43885_0111000101
private theorem checked43885_01110001100 : formula43885.low.high.high.high.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01110001101 : formula43885.low.high.high.high.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111000110 : formula43885.low.high.high.high.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.low.high.high.low checked43885_01110001100 checked43885_01110001101
private theorem checked43885_01110001110 : formula43885.low.high.high.high.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01110001111 : formula43885.low.high.high.high.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111000111 : formula43885.low.high.high.high.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.low.high.high.high checked43885_01110001110 checked43885_01110001111
private theorem checked43885_011100011 : formula43885.low.high.high.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.low.high.high checked43885_0111000110 checked43885_0111000111
private theorem checked43885_01110001 : formula43885.low.high.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.low.high checked43885_011100010 checked43885_011100011
private theorem checked43885_0111000 : formula43885.low.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.low checked43885_01110000 checked43885_01110001
private theorem checked43885_01110010000 : formula43885.low.high.high.high.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01110010001 : formula43885.low.high.high.high.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111001000 : formula43885.low.high.high.high.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.high.low.low.low checked43885_01110010000 checked43885_01110010001
private theorem checked43885_01110010010 : formula43885.low.high.high.high.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01110010011 : formula43885.low.high.high.high.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111001001 : formula43885.low.high.high.high.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.high.low.low.high checked43885_01110010010 checked43885_01110010011
private theorem checked43885_011100100 : formula43885.low.high.high.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.high.low.low checked43885_0111001000 checked43885_0111001001
private theorem checked43885_01110010100 : formula43885.low.high.high.high.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01110010101 : formula43885.low.high.high.high.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111001010 : formula43885.low.high.high.high.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.high.low.high.low checked43885_01110010100 checked43885_01110010101
private theorem checked43885_01110010110 : formula43885.low.high.high.high.low.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01110010111 : formula43885.low.high.high.high.low.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111001011 : formula43885.low.high.high.high.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.high.low.high.high checked43885_01110010110 checked43885_01110010111
private theorem checked43885_011100101 : formula43885.low.high.high.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.high.low.high checked43885_0111001010 checked43885_0111001011
private theorem checked43885_01110010 : formula43885.low.high.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.high.low checked43885_011100100 checked43885_011100101
private theorem checked43885_01110011000 : formula43885.low.high.high.high.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01110011001 : formula43885.low.high.high.high.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111001100 : formula43885.low.high.high.high.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.high.high.low.low checked43885_01110011000 checked43885_01110011001
private theorem checked43885_01110011010 : formula43885.low.high.high.high.low.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01110011011 : formula43885.low.high.high.high.low.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111001101 : formula43885.low.high.high.high.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.high.high.low.high checked43885_01110011010 checked43885_01110011011
private theorem checked43885_011100110 : formula43885.low.high.high.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.high.high.low checked43885_0111001100 checked43885_0111001101
private theorem checked43885_01110011100 : formula43885.low.high.high.high.low.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01110011101 : formula43885.low.high.high.high.low.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111001110 : formula43885.low.high.high.high.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.high.high.high.low checked43885_01110011100 checked43885_01110011101
private theorem checked43885_01110011110 : formula43885.low.high.high.high.low.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01110011111 : formula43885.low.high.high.high.low.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111001111 : formula43885.low.high.high.high.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.high.high.high.high checked43885_01110011110 checked43885_01110011111
private theorem checked43885_011100111 : formula43885.low.high.high.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.high.high.high checked43885_0111001110 checked43885_0111001111
private theorem checked43885_01110011 : formula43885.low.high.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.high.high checked43885_011100110 checked43885_011100111
private theorem checked43885_0111001 : formula43885.low.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low.high checked43885_01110010 checked43885_01110011
theorem checked43885_011100 : formula43885.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.low checked43885_0111000 checked43885_0111001
