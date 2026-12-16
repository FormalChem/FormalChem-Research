import Stage7CClosure.PhaseOrigin
namespace Stage7C.Phase
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768
def data100 : Edge := ⟨277573048,311127480,⟨42137669859471105473851127976085037930790260470859639205053868887852299169415,42137669859471105473851127976085037930790260470859639205053868887852299169416⟩,⟨42404183946986641125127287793074236698534642599147666909591533962285951414911,42404183946986641125127287793074236698534642599147666909591533962285951414912⟩,0x5e01e0f1cae95a2dc158d23100000000000000005e1e7d954916d74b0c4081a4f1940000000000005e3bb8dadc5549233538d5d268520000000000005e596a0df3256098ee1dfa5db1ca0000000000005e77674a40a5394da544831809b30000000000005e9585b7d68d3fa45bfac39585490000000000005eb399ccc8af73d583cc27036c3b0000000000005ed17794172a7dce646f4e6684890000000000005eeef2f980de91a4cee48e209dee0000000000005f0be019c18e82b885c6e4dc8c590000000000005f2813969ec2c482e2fd89095d390000000000005f4362ee047bc9eb52f5407b3f6b0000000000005f5da4d34fbb6414754f8d6218fd0000000000005f76b189c1e38178e5511ef1f1880000000000005f8e633ef6238589c2c6424e20b60000000000005fa49664134533162f0e5e45d1e80000000000005fb92a0459fd9b76246fee7f0000⟩

private theorem node100_00 : onEdge data100 0 = true := by decide +kernel
private theorem node100_01 : onEdge data100 1 = true := by decide +kernel
private theorem node100_02 : onEdge data100 2 = true := by decide +kernel
private theorem node100_03 : onEdge data100 3 = true := by decide +kernel
private theorem node100_04 : onEdge data100 4 = true := by decide +kernel
private theorem node100_05 : onEdge data100 5 = true := by decide +kernel
private theorem node100_06 : onEdge data100 6 = true := by decide +kernel
private theorem node100_07 : onEdge data100 7 = true := by decide +kernel
private theorem node100_08 : onEdge data100 8 = true := by decide +kernel
private theorem node100_09 : onEdge data100 9 = true := by decide +kernel
private theorem node100_10 : onEdge data100 10 = true := by decide +kernel
private theorem node100_11 : onEdge data100 11 = true := by decide +kernel
private theorem node100_12 : onEdge data100 12 = true := by decide +kernel
private theorem node100_13 : onEdge data100 13 = true := by decide +kernel
private theorem node100_14 : onEdge data100 14 = true := by decide +kernel
private theorem node100_15 : onEdge data100 15 = true := by decide +kernel
private theorem node100_16 : onEdge data100 16 = true := by decide +kernel

theorem origin100 : each (onEdge data100) 17 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,node100_00⟩,node100_01⟩,node100_02⟩,node100_03⟩,node100_04⟩,node100_05⟩,node100_06⟩,node100_07⟩,node100_08⟩,node100_09⟩,node100_10⟩,node100_11⟩,node100_12⟩,node100_13⟩,node100_14⟩,node100_15⟩,node100_16⟩

end Stage7C.Phase
