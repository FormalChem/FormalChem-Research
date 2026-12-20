import Stage8Universal.Core.GridValues

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false

def simple0 : List Nat := simpleIndices 0
theorem simple0_eq : simple0.all (simpleCheck 0) = true := by decide +kernel
def simple1 : List Nat := simpleIndices 1
theorem simple1_eq : simple1.all (simpleCheck 1) = true := by decide +kernel
def simple2 : List Nat := simpleIndices 2
theorem simple2_eq : simple2.all (simpleCheck 2) = true := by decide +kernel
def simple3 : List Nat := simpleIndices 3
theorem simple3_eq : simple3.all (simpleCheck 3) = true := by decide +kernel
def simple4 : List Nat := simpleIndices 4
theorem simple4_eq : simple4.all (simpleCheck 4) = true := by decide +kernel
def simple5 : List Nat := simpleIndices 5
theorem simple5_eq : simple5.all (simpleCheck 5) = true := by decide +kernel
def simple6 : List Nat := simpleIndices 6
theorem simple6_eq : simple6.all (simpleCheck 6) = true := by decide +kernel
def simple7 : List Nat := simpleIndices 7
theorem simple7_eq : simple7.all (simpleCheck 7) = true := by decide +kernel
def simple8 : List Nat := simpleIndices 8
theorem simple8_eq : simple8.all (simpleCheck 8) = true := by decide +kernel
def simple9 : List Nat := simpleIndices 9
theorem simple9_eq : simple9.all (simpleCheck 9) = true := by decide +kernel
def simple10 : List Nat := simpleIndices 10
theorem simple10_eq : simple10.all (simpleCheck 10) = true := by decide +kernel
def simple11 : List Nat := simpleIndices 11
theorem simple11_eq : simple11.all (simpleCheck 11) = true := by decide +kernel
def simple12 : List Nat := simpleIndices 12
theorem simple12_eq : simple12.all (simpleCheck 12) = true := by decide +kernel
def simple13 : List Nat := simpleIndices 13
theorem simple13_eq : simple13.all (simpleCheck 13) = true := by decide +kernel
def simple14 : List Nat := simpleIndices 14
theorem simple14_eq : simple14.all (simpleCheck 14) = true := by decide +kernel
def simple15 : List Nat := simpleIndices 15
theorem simple15_eq : simple15.all (simpleCheck 15) = true := by decide +kernel
def simple16 : List Nat := simpleIndices 16
theorem simple16_eq : simple16.all (simpleCheck 16) = true := by decide +kernel
def simple17 : List Nat := simpleIndices 17
theorem simple17_eq : simple17.all (simpleCheck 17) = true := by decide +kernel
def simple18 : List Nat := simpleIndices 18
theorem simple18_eq : simple18.all (simpleCheck 18) = true := by decide +kernel
def simple19 : List Nat := simpleIndices 19
theorem simple19_eq : simple19.all (simpleCheck 19) = true := by decide +kernel
def simple20 : List Nat := simpleIndices 20
theorem simple20_eq : simple20.all (simpleCheck 20) = true := by decide +kernel
def simple21 : List Nat := simpleIndices 21
theorem simple21_eq : simple21.all (simpleCheck 21) = true := by decide +kernel
def simple22 : List Nat := simpleIndices 22
theorem simple22_eq : simple22.all (simpleCheck 22) = true := by decide +kernel
def simple23 : List Nat := simpleIndices 23
theorem simple23_eq : simple23.all (simpleCheck 23) = true := by decide +kernel

def simpleRows := [simple0, simple1, simple2, simple3, simple4, simple5, simple6, simple7, simple8, simple9, simple10, simple11, simple12, simple13, simple14, simple15, simple16, simple17, simple18, simple19, simple20, simple21, simple22, simple23]

theorem simpleRows_ok : (List.range 24).all (fun i =>
    (simpleRows[i]?.getD []).all (simpleCheck i)) = true := by
  rw [show List.range 24 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨simple0_eq, simple1_eq, simple2_eq, simple3_eq, simple4_eq, simple5_eq, simple6_eq, simple7_eq, simple8_eq, simple9_eq, simple10_eq, simple11_eq, simple12_eq, simple13_eq, simple14_eq, simple15_eq, simple16_eq, simple17_eq, simple18_eq, simple19_eq, simple20_eq, simple21_eq, simple22_eq, simple23_eq,True.intro⟩

theorem simple_count : (simpleRows.map List.length).sum = 652 ∧
    (simpleRows.all fun js => decide (js.Nodup ∧ ∀ j ∈ js, j < 50)) = true := by
  decide +kernel

end Stage8Universal.D128
