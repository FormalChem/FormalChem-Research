import BoxHardReplay
import BoxLaneBlock

namespace RefinedBMV.AllNCubic.Interior
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def boxHardExpected : Array BoxIntegerJet :=
  #[BoxHard48Jet18_88,BoxHard48Jet18_89,BoxHard48Jet18_90,BoxHard48Jet18_91,
    BoxHard48Jet18_92,BoxHard48Jet18_93,BoxHard48Jet18_94,BoxHard48Jet18_95,
    BoxHard48Jet18_96,BoxHard48Jet18_97,BoxHard48Jet18_98]

private def modulus : ℤ := (1 <<< (952*14355):ℕ)
private def bias : ℤ := ((1 <<< (952-1):ℕ):ℤ)*((modulus-1)/(((1 <<< 952:ℕ):ℤ)-1))
def boxHardResultWord : ℤ := boxRowTriple modulus boxHardGRows boxHardHRows 18 -
  boxRowTriple modulus boxHardPRows boxHardQRows 18

private theorem bias_eq : bias = boxLaneBias 952 14355 := by decide +kernel
private theorem read_payload : ∀ i : Fin 11, ∀ j : Fin 49,
    boxBlockDigit 952 j.val (boxUnsignedBlock 952 (boxHardExpected[i.val]?.getD default).coeffs) =
      (boxHardExpected[i.val]?.getD default).atDegree j.val := by decide +kernel

theorem box_hard_signed_lane (i : Fin 11) (j : Fin 49) :
    boxLane 952 14355 (145*(88+i.val)+j.val) boxHardResultWord =
      (boxHardExpected[i.val]?.getD default).atDegree j.val := by
  have h := List.all_eq_true.mp box_hard_signed_replay i.val (List.mem_range.mpr i.isLt)
  have H : ((boxHardResultWord+bias)/((1 <<< (952*(145*(88+i.val))):ℕ):ℤ)) %
      ((1 <<< (952*49):ℕ):ℤ) = boxUnsignedBlock 952 (boxHardExpected[i.val]?.getD default).coeffs :=
    beq_iff_eq.mp h
  rw [bias_eq] at H
  change boxLaneBlock 952 14355 (145*(88+i.val)) 49 boxHardResultWord = _ at H
  rw [← box_block_digit_eq_lane 952 14355 (145*(88+i.val)) 48 j.val (by have := j.isLt; omega),H]
  exact read_payload i j

end RefinedBMV.AllNCubic.Interior
