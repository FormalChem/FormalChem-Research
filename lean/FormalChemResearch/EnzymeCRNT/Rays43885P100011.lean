module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_10001100000 : formula43885.high.low.low.low.high.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10001100001 : formula43885.high.low.low.low.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000110000 : formula43885.high.low.low.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.low.low.low.low checked43885_10001100000 checked43885_10001100001
private theorem checked43885_10001100010 : formula43885.high.low.low.low.high.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10001100011 : formula43885.high.low.low.low.high.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000110001 : formula43885.high.low.low.low.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.low.low.low.high checked43885_10001100010 checked43885_10001100011
private theorem checked43885_100011000 : formula43885.high.low.low.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.low.low.low checked43885_1000110000 checked43885_1000110001
private theorem checked43885_10001100100 : formula43885.high.low.low.low.high.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10001100101 : formula43885.high.low.low.low.high.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000110010 : formula43885.high.low.low.low.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.low.low.high.low checked43885_10001100100 checked43885_10001100101
private theorem checked43885_10001100110 : formula43885.high.low.low.low.high.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10001100111 : formula43885.high.low.low.low.high.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000110011 : formula43885.high.low.low.low.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.low.low.high.high checked43885_10001100110 checked43885_10001100111
private theorem checked43885_100011001 : formula43885.high.low.low.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.low.low.high checked43885_1000110010 checked43885_1000110011
private theorem checked43885_10001100 : formula43885.high.low.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.low.low checked43885_100011000 checked43885_100011001
private theorem checked43885_10001101000 : formula43885.high.low.low.low.high.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10001101001 : formula43885.high.low.low.low.high.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000110100 : formula43885.high.low.low.low.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.low.high.low.low checked43885_10001101000 checked43885_10001101001
private theorem checked43885_10001101010 : formula43885.high.low.low.low.high.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10001101011 : formula43885.high.low.low.low.high.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000110101 : formula43885.high.low.low.low.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.low.high.low.high checked43885_10001101010 checked43885_10001101011
private theorem checked43885_100011010 : formula43885.high.low.low.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.low.high.low checked43885_1000110100 checked43885_1000110101
private theorem checked43885_10001101100 : formula43885.high.low.low.low.high.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10001101101 : formula43885.high.low.low.low.high.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000110110 : formula43885.high.low.low.low.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.low.high.high.low checked43885_10001101100 checked43885_10001101101
private theorem checked43885_10001101110 : formula43885.high.low.low.low.high.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10001101111 : formula43885.high.low.low.low.high.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000110111 : formula43885.high.low.low.low.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.low.high.high.high checked43885_10001101110 checked43885_10001101111
private theorem checked43885_100011011 : formula43885.high.low.low.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.low.high.high checked43885_1000110110 checked43885_1000110111
private theorem checked43885_10001101 : formula43885.high.low.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.low.high checked43885_100011010 checked43885_100011011
private theorem checked43885_1000110 : formula43885.high.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.low checked43885_10001100 checked43885_10001101
private theorem checked43885_10001110000 : formula43885.high.low.low.low.high.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10001110001 : formula43885.high.low.low.low.high.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000111000 : formula43885.high.low.low.low.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.high.low.low.low checked43885_10001110000 checked43885_10001110001
private theorem checked43885_10001110010 : formula43885.high.low.low.low.high.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10001110011 : formula43885.high.low.low.low.high.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000111001 : formula43885.high.low.low.low.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.high.low.low.high checked43885_10001110010 checked43885_10001110011
private theorem checked43885_100011100 : formula43885.high.low.low.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.high.low.low checked43885_1000111000 checked43885_1000111001
private theorem checked43885_10001110100 : formula43885.high.low.low.low.high.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10001110101 : formula43885.high.low.low.low.high.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000111010 : formula43885.high.low.low.low.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.high.low.high.low checked43885_10001110100 checked43885_10001110101
private theorem checked43885_10001110110 : formula43885.high.low.low.low.high.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10001110111 : formula43885.high.low.low.low.high.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000111011 : formula43885.high.low.low.low.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.high.low.high.high checked43885_10001110110 checked43885_10001110111
private theorem checked43885_100011101 : formula43885.high.low.low.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.high.low.high checked43885_1000111010 checked43885_1000111011
private theorem checked43885_10001110 : formula43885.high.low.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.high.low checked43885_100011100 checked43885_100011101
private theorem checked43885_10001111000 : formula43885.high.low.low.low.high.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10001111001 : formula43885.high.low.low.low.high.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000111100 : formula43885.high.low.low.low.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.high.high.low.low checked43885_10001111000 checked43885_10001111001
private theorem checked43885_10001111010 : formula43885.high.low.low.low.high.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10001111011 : formula43885.high.low.low.low.high.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000111101 : formula43885.high.low.low.low.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.high.high.low.high checked43885_10001111010 checked43885_10001111011
private theorem checked43885_100011110 : formula43885.high.low.low.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.high.high.low checked43885_1000111100 checked43885_1000111101
private theorem checked43885_10001111100 : formula43885.high.low.low.low.high.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10001111101 : formula43885.high.low.low.low.high.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000111110 : formula43885.high.low.low.low.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.high.high.high.low checked43885_10001111100 checked43885_10001111101
private theorem checked43885_10001111110 : formula43885.high.low.low.low.high.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10001111111 : formula43885.high.low.low.low.high.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000111111 : formula43885.high.low.low.low.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.high.high.high.high checked43885_10001111110 checked43885_10001111111
private theorem checked43885_100011111 : formula43885.high.low.low.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.high.high.high checked43885_1000111110 checked43885_1000111111
private theorem checked43885_10001111 : formula43885.high.low.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.high.high checked43885_100011110 checked43885_100011111
private theorem checked43885_1000111 : formula43885.high.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high.high checked43885_10001110 checked43885_10001111
theorem checked43885_100011 : formula43885.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high.high checked43885_1000110 checked43885_1000111
