import Stage7CClosure.Sign80Data132
import Stage7CClosure.Sign80Cached

namespace Stage7C.Sign80.Lobatto.Band132.At10
open Phase Phase.Vector
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

def w : Packed.Row := packedAt% 2114678200 2147483648 10 10
def v : Matrices := matrixAt% 2114678200 2147483648 10 10
def t := axisT 2114678200 2147483648 10 10
def r := rounded (restore t v)

private theorem mat : agrees t v = true := by decide +kernel
private theorem adm : admissible t = true := by decide +kernel
private theorem y : Packed.screenOK r w = true := by decide +kernel
private theorem g0 : Packed.rowOK r w 0 = true := by decide +kernel
private theorem g1 : Packed.rowOK r w 1 = true := by decide +kernel
private theorem g2 : Packed.rowOK r w 2 = true := by decide +kernel
private theorem g3 : Packed.rowOK r w 3 = true := by decide +kernel
private theorem g4 : Packed.rowOK r w 4 = true := by decide +kernel
private theorem g5 : Packed.rowOK r w 5 = true := by decide +kernel
private theorem g6 : Packed.rowOK r w 6 = true := by decide +kernel
private theorem g7 : Packed.rowOK r w 7 = true := by decide +kernel
private theorem part0 : fastBatch w 10 10 cells0 = true := by decide +kernel
private theorem part1 : fastBatch w 10 10 cells1 = true := by decide +kernel
private theorem part2 : fastBatch w 10 10 cells2 = true := by decide +kernel
private theorem part3 : fastBatch w 10 10 cells3 = true := by decide +kernel
private theorem part4 : fastBatch w 10 10 cells4 = true := by decide +kernel
private theorem part5 : fastBatch w 10 10 cells5 = true := by decide +kernel
private theorem part6 : fastBatch w 10 10 cells6 = true := by decide +kernel
private theorem part7 : fastBatch w 10 10 cells7 = true := by decide +kernel
private theorem part8 : fastBatch w 10 10 cells8 = true := by decide +kernel
private theorem part9 : fastBatch w 10 10 cells9 = true := by decide +kernel
private theorem part10 : fastBatch w 10 10 cells10 = true := by decide +kernel
private theorem part11 : fastBatch w 10 10 cells11 = true := by decide +kernel
private theorem part12 : fastBatch w 10 10 cells12 = true := by decide +kernel
private theorem part13 : fastBatch w 10 10 cells13 = true := by decide +kernel
private theorem part14 : fastBatch w 10 10 cells14 = true := by decide +kernel
private theorem part15 : fastBatch w 10 10 cells15 = true := by decide +kernel

theorem valid : ValidRow 2114678200 2147483648 10 cells 10 :=
  ⟨v,w,mat,adm,Bool.and_eq_true_iff.mpr ⟨y, Packed.eight g0 g1 g2 g3 g4 g5 g6 g7⟩,
    batch_of_fast (by decide) (fast_append (fast_append (fast_append (fast_append (fast_append (fast_append (fast_append (fast_append (fast_append (fast_append (fast_append (fast_append (fast_append (fast_append (fast_append (part0) part1) part2) part3) part4) part5) part6) part7) part8) part9) part10) part11) part12) part13) part14) part15)⟩

end Stage7C.Sign80.Lobatto.Band132.At10
