import Stage7CClosure.Sign80Data125

namespace Stage7C.Sign80.Packed.Band125.At10
open Phase Phase.Vector
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

def w : Packed.Row := radial80% 1544252856 1628138936 10
def v : Matrices := matrices% 1544252856 1628138936 10
def t := argT 1544252856 1628138936 10
def r := rounded (restore t v)

private theorem mat : agrees t v = true := by decide +kernel
private theorem adm : admissible t = true := by decide +kernel
private theorem y : screenOK r w = true := by decide +kernel
private theorem g0 : rowOK r w 0 = true := by decide +kernel
private theorem g1 : rowOK r w 1 = true := by decide +kernel
private theorem g2 : rowOK r w 2 = true := by decide +kernel
private theorem g3 : rowOK r w 3 = true := by decide +kernel
private theorem g4 : rowOK r w 4 = true := by decide +kernel
private theorem g5 : rowOK r w 5 = true := by decide +kernel
private theorem g6 : rowOK r w 6 = true := by decide +kernel
private theorem g7 : rowOK r w 7 = true := by decide +kernel
private theorem part0 : batch w 10 cells0 = true := by decide +kernel
private theorem part1 : batch w 10 cells1 = true := by decide +kernel
private theorem part2 : batch w 10 cells2 = true := by decide +kernel
private theorem part3 : batch w 10 cells3 = true := by decide +kernel
private theorem part4 : batch w 10 cells4 = true := by decide +kernel
private theorem part5 : batch w 10 cells5 = true := by decide +kernel
private theorem part6 : batch w 10 cells6 = true := by decide +kernel
private theorem part7 : batch w 10 cells7 = true := by decide +kernel
private theorem part8 : batch w 10 cells8 = true := by decide +kernel
private theorem part9 : batch w 10 cells9 = true := by decide +kernel

theorem valid : ValidRow 1544252856 1628138936 cells 10 :=
  ⟨v,w,mat,adm,Bool.and_eq_true_iff.mpr ⟨y, Packed.eight g0 g1 g2 g3 g4 g5 g6 g7⟩,
    batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (part0) part1) part2) part3) part4) part5) part6) part7) part8) part9⟩

end Stage7C.Sign80.Packed.Band125.At10
