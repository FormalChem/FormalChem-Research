module

public import FormalChemResearch.EnzymeCRNT.Rays43885P000000
public import FormalChemResearch.EnzymeCRNT.Rays43885P000001
public import FormalChemResearch.EnzymeCRNT.Rays43885P000010
public import FormalChemResearch.EnzymeCRNT.Rays43885P000011
public import FormalChemResearch.EnzymeCRNT.Rays43885P000100
public import FormalChemResearch.EnzymeCRNT.Rays43885P000101
public import FormalChemResearch.EnzymeCRNT.Rays43885P000110
public import FormalChemResearch.EnzymeCRNT.Rays43885P000111
public import FormalChemResearch.EnzymeCRNT.Rays43885P001000
public import FormalChemResearch.EnzymeCRNT.Rays43885P001001
public import FormalChemResearch.EnzymeCRNT.Rays43885P001010
public import FormalChemResearch.EnzymeCRNT.Rays43885P001011
public import FormalChemResearch.EnzymeCRNT.Rays43885P001100
public import FormalChemResearch.EnzymeCRNT.Rays43885P001101
public import FormalChemResearch.EnzymeCRNT.Rays43885P001110
public import FormalChemResearch.EnzymeCRNT.Rays43885P001111
public import FormalChemResearch.EnzymeCRNT.Rays43885P010000
public import FormalChemResearch.EnzymeCRNT.Rays43885P010001
public import FormalChemResearch.EnzymeCRNT.Rays43885P010010
public import FormalChemResearch.EnzymeCRNT.Rays43885P010011
public import FormalChemResearch.EnzymeCRNT.Rays43885P010100
public import FormalChemResearch.EnzymeCRNT.Rays43885P010101
public import FormalChemResearch.EnzymeCRNT.Rays43885P010110
public import FormalChemResearch.EnzymeCRNT.Rays43885P010111
public import FormalChemResearch.EnzymeCRNT.Rays43885P011000
public import FormalChemResearch.EnzymeCRNT.Rays43885P011001
public import FormalChemResearch.EnzymeCRNT.Rays43885P011010
public import FormalChemResearch.EnzymeCRNT.Rays43885P011011
public import FormalChemResearch.EnzymeCRNT.Rays43885P011100
public import FormalChemResearch.EnzymeCRNT.Rays43885P011101
public import FormalChemResearch.EnzymeCRNT.Rays43885P011110
public import FormalChemResearch.EnzymeCRNT.Rays43885P011111
public import FormalChemResearch.EnzymeCRNT.Rays43885P100000
public import FormalChemResearch.EnzymeCRNT.Rays43885P100001
public import FormalChemResearch.EnzymeCRNT.Rays43885P100010
public import FormalChemResearch.EnzymeCRNT.Rays43885P100011
public import FormalChemResearch.EnzymeCRNT.Rays43885P100100
public import FormalChemResearch.EnzymeCRNT.Rays43885P100101
public import FormalChemResearch.EnzymeCRNT.Rays43885P100110
public import FormalChemResearch.EnzymeCRNT.Rays43885P100111
public import FormalChemResearch.EnzymeCRNT.Rays43885P101000
public import FormalChemResearch.EnzymeCRNT.Rays43885P101001
public import FormalChemResearch.EnzymeCRNT.Rays43885P101010
public import FormalChemResearch.EnzymeCRNT.Rays43885P101011
public import FormalChemResearch.EnzymeCRNT.Rays43885P101100
public import FormalChemResearch.EnzymeCRNT.Rays43885P101101
public import FormalChemResearch.EnzymeCRNT.Rays43885P101110
public import FormalChemResearch.EnzymeCRNT.Rays43885P101111
public import FormalChemResearch.EnzymeCRNT.Rays43885P110000
public import FormalChemResearch.EnzymeCRNT.Rays43885P110001
public import FormalChemResearch.EnzymeCRNT.Rays43885P110010
public import FormalChemResearch.EnzymeCRNT.Rays43885P110011
public import FormalChemResearch.EnzymeCRNT.Rays43885P110100
public import FormalChemResearch.EnzymeCRNT.Rays43885P110101
public import FormalChemResearch.EnzymeCRNT.Rays43885P110110
public import FormalChemResearch.EnzymeCRNT.Rays43885P110111
public import FormalChemResearch.EnzymeCRNT.Rays43885P111000
public import FormalChemResearch.EnzymeCRNT.Rays43885P111001
public import FormalChemResearch.EnzymeCRNT.Rays43885P111010
public import FormalChemResearch.EnzymeCRNT.Rays43885P111011
public import FormalChemResearch.EnzymeCRNT.Rays43885P111100
public import FormalChemResearch.EnzymeCRNT.Rays43885P111101
public import FormalChemResearch.EnzymeCRNT.Rays43885P111110
public import FormalChemResearch.EnzymeCRNT.Rays43885P111111

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_00000 : formula43885.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low checked43885_000000 checked43885_000001
private theorem checked43885_00001 : formula43885.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high checked43885_000010 checked43885_000011
private theorem checked43885_0000 : formula43885.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low checked43885_00000 checked43885_00001
private theorem checked43885_00010 : formula43885.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low checked43885_000100 checked43885_000101
private theorem checked43885_00011 : formula43885.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high checked43885_000110 checked43885_000111
private theorem checked43885_0001 : formula43885.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high checked43885_00010 checked43885_00011
private theorem checked43885_000 : formula43885.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low checked43885_0000 checked43885_0001
private theorem checked43885_00100 : formula43885.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low checked43885_001000 checked43885_001001
private theorem checked43885_00101 : formula43885.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high checked43885_001010 checked43885_001011
private theorem checked43885_0010 : formula43885.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low checked43885_00100 checked43885_00101
private theorem checked43885_00110 : formula43885.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low checked43885_001100 checked43885_001101
private theorem checked43885_00111 : formula43885.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high checked43885_001110 checked43885_001111
private theorem checked43885_0011 : formula43885.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high checked43885_00110 checked43885_00111
private theorem checked43885_001 : formula43885.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high checked43885_0010 checked43885_0011
private theorem checked43885_00 : formula43885.low.low.nonneg = true :=
  Tree.join formula43885.low.low checked43885_000 checked43885_001
private theorem checked43885_01000 : formula43885.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low checked43885_010000 checked43885_010001
private theorem checked43885_01001 : formula43885.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high checked43885_010010 checked43885_010011
private theorem checked43885_0100 : formula43885.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low checked43885_01000 checked43885_01001
private theorem checked43885_01010 : formula43885.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low checked43885_010100 checked43885_010101
private theorem checked43885_01011 : formula43885.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high checked43885_010110 checked43885_010111
private theorem checked43885_0101 : formula43885.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high checked43885_01010 checked43885_01011
private theorem checked43885_010 : formula43885.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low checked43885_0100 checked43885_0101
private theorem checked43885_01100 : formula43885.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low checked43885_011000 checked43885_011001
private theorem checked43885_01101 : formula43885.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high checked43885_011010 checked43885_011011
private theorem checked43885_0110 : formula43885.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low checked43885_01100 checked43885_01101
private theorem checked43885_01110 : formula43885.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low checked43885_011100 checked43885_011101
private theorem checked43885_01111 : formula43885.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high checked43885_011110 checked43885_011111
private theorem checked43885_0111 : formula43885.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high checked43885_01110 checked43885_01111
private theorem checked43885_011 : formula43885.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high checked43885_0110 checked43885_0111
private theorem checked43885_01 : formula43885.low.high.nonneg = true :=
  Tree.join formula43885.low.high checked43885_010 checked43885_011
private theorem checked43885_0 : formula43885.low.nonneg = true :=
  Tree.join formula43885.low checked43885_00 checked43885_01
private theorem checked43885_10000 : formula43885.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low checked43885_100000 checked43885_100001
private theorem checked43885_10001 : formula43885.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.high checked43885_100010 checked43885_100011
private theorem checked43885_1000 : formula43885.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low checked43885_10000 checked43885_10001
private theorem checked43885_10010 : formula43885.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low checked43885_100100 checked43885_100101
private theorem checked43885_10011 : formula43885.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high checked43885_100110 checked43885_100111
private theorem checked43885_1001 : formula43885.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high checked43885_10010 checked43885_10011
private theorem checked43885_100 : formula43885.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low checked43885_1000 checked43885_1001
private theorem checked43885_10100 : formula43885.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.low checked43885_101000 checked43885_101001
private theorem checked43885_10101 : formula43885.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high checked43885_101010 checked43885_101011
private theorem checked43885_1010 : formula43885.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low checked43885_10100 checked43885_10101
private theorem checked43885_10110 : formula43885.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low checked43885_101100 checked43885_101101
private theorem checked43885_10111 : formula43885.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high checked43885_101110 checked43885_101111
private theorem checked43885_1011 : formula43885.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high checked43885_10110 checked43885_10111
private theorem checked43885_101 : formula43885.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high checked43885_1010 checked43885_1011
private theorem checked43885_10 : formula43885.high.low.nonneg = true :=
  Tree.join formula43885.high.low checked43885_100 checked43885_101
private theorem checked43885_11000 : formula43885.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low checked43885_110000 checked43885_110001
private theorem checked43885_11001 : formula43885.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high checked43885_110010 checked43885_110011
private theorem checked43885_1100 : formula43885.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low checked43885_11000 checked43885_11001
private theorem checked43885_11010 : formula43885.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low checked43885_110100 checked43885_110101
private theorem checked43885_11011 : formula43885.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high checked43885_110110 checked43885_110111
private theorem checked43885_1101 : formula43885.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high checked43885_11010 checked43885_11011
private theorem checked43885_110 : formula43885.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low checked43885_1100 checked43885_1101
private theorem checked43885_11100 : formula43885.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low checked43885_111000 checked43885_111001
private theorem checked43885_11101 : formula43885.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high checked43885_111010 checked43885_111011
private theorem checked43885_1110 : formula43885.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low checked43885_11100 checked43885_11101
private theorem checked43885_11110 : formula43885.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.low checked43885_111100 checked43885_111101
private theorem checked43885_11111 : formula43885.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high checked43885_111110 checked43885_111111
private theorem checked43885_1111 : formula43885.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high checked43885_11110 checked43885_11111
private theorem checked43885_111 : formula43885.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high checked43885_1110 checked43885_1111
private theorem checked43885_11 : formula43885.high.high.nonneg = true :=
  Tree.join formula43885.high.high checked43885_110 checked43885_111
private theorem checked43885_1 : formula43885.high.nonneg = true :=
  Tree.join formula43885.high checked43885_10 checked43885_11
theorem checked43885_all : formula43885.nonneg = true :=
  Tree.join formula43885 checked43885_0 checked43885_1
