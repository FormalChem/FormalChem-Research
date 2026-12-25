module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11001100000 : formula43885.high.high.low.low.high.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11001100001 : formula43885.high.high.low.low.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100110000 : formula43885.high.high.low.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.low.low.low.low checked43885_11001100000 checked43885_11001100001
private theorem checked43885_11001100010 : formula43885.high.high.low.low.high.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11001100011 : formula43885.high.high.low.low.high.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100110001 : formula43885.high.high.low.low.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.low.low.low.high checked43885_11001100010 checked43885_11001100011
private theorem checked43885_110011000 : formula43885.high.high.low.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.low.low.low checked43885_1100110000 checked43885_1100110001
private theorem checked43885_11001100100 : formula43885.high.high.low.low.high.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11001100101 : formula43885.high.high.low.low.high.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100110010 : formula43885.high.high.low.low.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.low.low.high.low checked43885_11001100100 checked43885_11001100101
private theorem checked43885_11001100110 : formula43885.high.high.low.low.high.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11001100111 : formula43885.high.high.low.low.high.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100110011 : formula43885.high.high.low.low.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.low.low.high.high checked43885_11001100110 checked43885_11001100111
private theorem checked43885_110011001 : formula43885.high.high.low.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.low.low.high checked43885_1100110010 checked43885_1100110011
private theorem checked43885_11001100 : formula43885.high.high.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.low.low checked43885_110011000 checked43885_110011001
private theorem checked43885_11001101000 : formula43885.high.high.low.low.high.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11001101001 : formula43885.high.high.low.low.high.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100110100 : formula43885.high.high.low.low.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.low.high.low.low checked43885_11001101000 checked43885_11001101001
private theorem checked43885_11001101010 : formula43885.high.high.low.low.high.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11001101011 : formula43885.high.high.low.low.high.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100110101 : formula43885.high.high.low.low.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.low.high.low.high checked43885_11001101010 checked43885_11001101011
private theorem checked43885_110011010 : formula43885.high.high.low.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.low.high.low checked43885_1100110100 checked43885_1100110101
private theorem checked43885_11001101100 : formula43885.high.high.low.low.high.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11001101101 : formula43885.high.high.low.low.high.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100110110 : formula43885.high.high.low.low.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.low.high.high.low checked43885_11001101100 checked43885_11001101101
private theorem checked43885_11001101110 : formula43885.high.high.low.low.high.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11001101111 : formula43885.high.high.low.low.high.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100110111 : formula43885.high.high.low.low.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.low.high.high.high checked43885_11001101110 checked43885_11001101111
private theorem checked43885_110011011 : formula43885.high.high.low.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.low.high.high checked43885_1100110110 checked43885_1100110111
private theorem checked43885_11001101 : formula43885.high.high.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.low.high checked43885_110011010 checked43885_110011011
private theorem checked43885_1100110 : formula43885.high.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.low checked43885_11001100 checked43885_11001101
private theorem checked43885_11001110000 : formula43885.high.high.low.low.high.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11001110001 : formula43885.high.high.low.low.high.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100111000 : formula43885.high.high.low.low.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.high.low.low.low checked43885_11001110000 checked43885_11001110001
private theorem checked43885_11001110010 : formula43885.high.high.low.low.high.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11001110011 : formula43885.high.high.low.low.high.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100111001 : formula43885.high.high.low.low.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.high.low.low.high checked43885_11001110010 checked43885_11001110011
private theorem checked43885_110011100 : formula43885.high.high.low.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.high.low.low checked43885_1100111000 checked43885_1100111001
private theorem checked43885_11001110100 : formula43885.high.high.low.low.high.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11001110101 : formula43885.high.high.low.low.high.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100111010 : formula43885.high.high.low.low.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.high.low.high.low checked43885_11001110100 checked43885_11001110101
private theorem checked43885_11001110110 : formula43885.high.high.low.low.high.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11001110111 : formula43885.high.high.low.low.high.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100111011 : formula43885.high.high.low.low.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.high.low.high.high checked43885_11001110110 checked43885_11001110111
private theorem checked43885_110011101 : formula43885.high.high.low.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.high.low.high checked43885_1100111010 checked43885_1100111011
private theorem checked43885_11001110 : formula43885.high.high.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.high.low checked43885_110011100 checked43885_110011101
private theorem checked43885_11001111000 : formula43885.high.high.low.low.high.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11001111001 : formula43885.high.high.low.low.high.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100111100 : formula43885.high.high.low.low.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.high.high.low.low checked43885_11001111000 checked43885_11001111001
private theorem checked43885_11001111010 : formula43885.high.high.low.low.high.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11001111011 : formula43885.high.high.low.low.high.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100111101 : formula43885.high.high.low.low.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.high.high.low.high checked43885_11001111010 checked43885_11001111011
private theorem checked43885_110011110 : formula43885.high.high.low.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.high.high.low checked43885_1100111100 checked43885_1100111101
private theorem checked43885_11001111100 : formula43885.high.high.low.low.high.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11001111101 : formula43885.high.high.low.low.high.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100111110 : formula43885.high.high.low.low.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.high.high.high.low checked43885_11001111100 checked43885_11001111101
private theorem checked43885_11001111110 : formula43885.high.high.low.low.high.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11001111111 : formula43885.high.high.low.low.high.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100111111 : formula43885.high.high.low.low.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.high.high.high.high checked43885_11001111110 checked43885_11001111111
private theorem checked43885_110011111 : formula43885.high.high.low.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.high.high.high checked43885_1100111110 checked43885_1100111111
private theorem checked43885_11001111 : formula43885.high.high.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.high.high checked43885_110011110 checked43885_110011111
private theorem checked43885_1100111 : formula43885.high.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high.high checked43885_11001110 checked43885_11001111
theorem checked43885_110011 : formula43885.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.high checked43885_1100110 checked43885_1100111
