import Stage8Universal.Core.AxesD128_0
import Stage8Universal.Core.AxesD128_1
import Stage8Universal.Core.AxesD128_2
import Stage8Universal.Core.AxesD128_3
import Stage8Universal.Core.AxesD128_4
import Stage8Universal.Core.AxesD128_5
import Stage8Universal.Core.AxesD128_6
import Stage8Universal.Core.AxesD128_7

namespace Stage8Universal.D128.Basis
open Core Core.Contraction Lean
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000

private theorem extend {n : Nat} (h : every agrees n = true) (u : agrees n = true) :
    every agrees (n+1) = true := Bool.and_eq_true_iff.mpr ⟨h,u⟩

theorem all_rows : every agrees 130 = true := by
  refine extend ?_ row129_ok
  refine extend ?_ row128_ok
  refine extend ?_ row127_ok
  refine extend ?_ row126_ok
  refine extend ?_ row125_ok
  refine extend ?_ row124_ok
  refine extend ?_ row123_ok
  refine extend ?_ row122_ok
  refine extend ?_ row121_ok
  refine extend ?_ row120_ok
  refine extend ?_ row119_ok
  refine extend ?_ row118_ok
  refine extend ?_ row117_ok
  refine extend ?_ row116_ok
  refine extend ?_ row115_ok
  refine extend ?_ row114_ok
  refine extend ?_ row113_ok
  refine extend ?_ row112_ok
  refine extend ?_ row111_ok
  refine extend ?_ row110_ok
  refine extend ?_ row109_ok
  refine extend ?_ row108_ok
  refine extend ?_ row107_ok
  refine extend ?_ row106_ok
  refine extend ?_ row105_ok
  refine extend ?_ row104_ok
  refine extend ?_ row103_ok
  refine extend ?_ row102_ok
  refine extend ?_ row101_ok
  refine extend ?_ row100_ok
  refine extend ?_ row99_ok
  refine extend ?_ row98_ok
  refine extend ?_ row97_ok
  refine extend ?_ row96_ok
  refine extend ?_ row95_ok
  refine extend ?_ row94_ok
  refine extend ?_ row93_ok
  refine extend ?_ row92_ok
  refine extend ?_ row91_ok
  refine extend ?_ row90_ok
  refine extend ?_ row89_ok
  refine extend ?_ row88_ok
  refine extend ?_ row87_ok
  refine extend ?_ row86_ok
  refine extend ?_ row85_ok
  refine extend ?_ row84_ok
  refine extend ?_ row83_ok
  refine extend ?_ row82_ok
  refine extend ?_ row81_ok
  refine extend ?_ row80_ok
  refine extend ?_ row79_ok
  refine extend ?_ row78_ok
  refine extend ?_ row77_ok
  refine extend ?_ row76_ok
  refine extend ?_ row75_ok
  refine extend ?_ row74_ok
  refine extend ?_ row73_ok
  refine extend ?_ row72_ok
  refine extend ?_ row71_ok
  refine extend ?_ row70_ok
  refine extend ?_ row69_ok
  refine extend ?_ row68_ok
  refine extend ?_ row67_ok
  refine extend ?_ row66_ok
  refine extend ?_ row65_ok
  refine extend ?_ row64_ok
  refine extend ?_ row63_ok
  refine extend ?_ row62_ok
  refine extend ?_ row61_ok
  refine extend ?_ row60_ok
  refine extend ?_ row59_ok
  refine extend ?_ row58_ok
  refine extend ?_ row57_ok
  refine extend ?_ row56_ok
  refine extend ?_ row55_ok
  refine extend ?_ row54_ok
  refine extend ?_ row53_ok
  refine extend ?_ row52_ok
  refine extend ?_ row51_ok
  refine extend ?_ row50_ok
  refine extend ?_ row49_ok
  refine extend ?_ row48_ok
  refine extend ?_ row47_ok
  refine extend ?_ row46_ok
  refine extend ?_ row45_ok
  refine extend ?_ row44_ok
  refine extend ?_ row43_ok
  refine extend ?_ row42_ok
  refine extend ?_ row41_ok
  refine extend ?_ row40_ok
  refine extend ?_ row39_ok
  refine extend ?_ row38_ok
  refine extend ?_ row37_ok
  refine extend ?_ row36_ok
  refine extend ?_ row35_ok
  refine extend ?_ row34_ok
  refine extend ?_ row33_ok
  refine extend ?_ row32_ok
  refine extend ?_ row31_ok
  refine extend ?_ row30_ok
  refine extend ?_ row29_ok
  refine extend ?_ row28_ok
  refine extend ?_ row27_ok
  refine extend ?_ row26_ok
  refine extend ?_ row25_ok
  refine extend ?_ row24_ok
  refine extend ?_ row23_ok
  refine extend ?_ row22_ok
  refine extend ?_ row21_ok
  refine extend ?_ row20_ok
  refine extend ?_ row19_ok
  refine extend ?_ row18_ok
  refine extend ?_ row17_ok
  refine extend ?_ row16_ok
  refine extend ?_ row15_ok
  refine extend ?_ row14_ok
  refine extend ?_ row13_ok
  refine extend ?_ row12_ok
  refine extend ?_ row11_ok
  refine extend ?_ row10_ok
  refine extend ?_ row9_ok
  refine extend ?_ row8_ok
  refine extend ?_ row7_ok
  refine extend ?_ row6_ok
  refine extend ?_ row5_ok
  refine extend ?_ row4_ok
  refine extend ?_ row3_ok
  refine extend ?_ row2_ok
  refine extend ?_ row1_ok
  refine extend ?_ row0_ok
  rfl

theorem packedC_eq : packedC = matrixRows := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 130
  · rw [matrixRows,List.getElem?_map,List.getElem?_range hi]
    have hv := every_of_lt all_rows hi
    unfold agrees at hv
    exact beq_iff_eq.mp hv
  · rw [List.getElem?_eq_none (by rw [row_count]; omega),
        List.getElem?_eq_none (by simp [matrixRows];omega)]

def xs := [
  radial0, radial1, radial2, radial3, radial4, radial5,
  radial6, radial7, radial8, radial9, radial10, radial11,
  radial12, radial13, radial14, radial15, radial16, radial17,
  radial18, radial19, radial20, radial21, radial22, radial23]

def ys := [
  angular0, angular1, angular2, angular3, angular4, angular5,
  angular6, angular7, angular8, angular9, angular10, angular11,
  angular12, angular13, angular14, angular15, angular16, angular17,
  angular18, angular19, angular20, angular21, angular22, angular23,
  angular24, angular25, angular26, angular27, angular28, angular29,
  angular30, angular31, angular32, angular33, angular34, angular35,
  angular36, angular37, angular38, angular39, angular40, angular41,
  angular42, angular43, angular44, angular45, angular46, angular47,
  angular48, angular49]

def ms := [
  pre0, pre1, pre2, pre3, pre4, pre5,
  pre6, pre7, pre8, pre9, pre10, pre11,
  pre12, pre13, pre14, pre15, pre16, pre17,
  pre18, pre19, pre20, pre21, pre22, pre23,
  pre24, pre25, pre26, pre27, pre28, pre29,
  pre30, pre31, pre32, pre33, pre34, pre35,
  pre36, pre37, pre38, pre39, pre40, pre41,
  pre42, pre43, pre44, pre45, pre46, pre47,
  pre48, pre49]

theorem precomputed : ys.map precontract = ms := by
  simp only [ys, ms, List.map_cons, List.map_nil,
    pre0_eq, pre1_eq, pre2_eq, pre3_eq, pre4_eq, pre5_eq,
    pre6_eq, pre7_eq, pre8_eq, pre9_eq, pre10_eq, pre11_eq,
    pre12_eq, pre13_eq, pre14_eq, pre15_eq, pre16_eq, pre17_eq,
    pre18_eq, pre19_eq, pre20_eq, pre21_eq, pre22_eq, pre23_eq,
    pre24_eq, pre25_eq, pre26_eq, pre27_eq, pre28_eq, pre29_eq,
    pre30_eq, pre31_eq, pre32_eq, pre33_eq, pre34_eq, pre35_eq,
    pre36_eq, pre37_eq, pre38_eq, pre39_eq, pre40_eq, pre41_eq,
    pre42_eq, pre43_eq, pre44_eq, pre45_eq, pre46_eq, pre47_eq,
    pre48_eq, pre49_eq]

def xrow (i : Nat) := xs[i]?.getD []
def mrow (j : Nat) := ms[j]?.getD []

def gridTable (i j : Nat) :=
  (xrow i).map fun x => product 144 132 62 x.1 x.2 (mrow j)

def checkGrid (i j : Nat) (g : List Nat) := check 144 132 62 (mrow j) (xrow i) g

theorem grid_checked (i j : Nat) (g : List Nat) (h : checkGrid i j g = true) :
    gridTable i j = g := (check_iff _ _ _ _ _ _).mp h

macro "givenRoot " i:num j:num : term => do
  let rows := gridTable i.getNat j.getNat
  let data ← rows.toArray.mapM fun n => `($(quote n))
  `([$data,*])

def positive (rs : List Row) := rs.all fun r => decide (0 < r.2)
theorem offsets_ok : positive packedC = true ∧ xs.all positive = true ∧
    ys.all positive = true ∧ ms.all positive = true := by decide +kernel
end Stage8Universal.D128.Basis
