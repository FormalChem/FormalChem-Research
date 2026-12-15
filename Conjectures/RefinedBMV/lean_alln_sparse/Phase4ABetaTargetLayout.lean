import Phase4ABetaTargetPart0
import Phase4ABetaTargetPart1
import Phase4ABetaTargetPart2
import Phase4ABetaTargetPart3
import Phase4ABetaTargetPart4
import Phase4ABetaTargetPart5
import Phase4ABetaTargetPart6
import Phase4ABetaTargetPart7
import Phase4ABetaTargetPart8
import Phase4ABetaTargetPart9
import Phase4ABetaTargetPart10
import Phase4ABetaTargetPart11
import Phase4ABetaTargetPart12
import Phase4ABetaTargetPart13
import Phase4ABetaTargetPart14
import Phase4ABetaTargetPart15
import Phase4ABetaTargetPart16
import Phase4ABetaTargetPart17
import Phase4ABetaTargetPart18
import Phase4ABetaTargetPart19
import Phase4ABetaTargetPart20
import Phase4ABetaTargetPart21
import Phase4ABetaTargetPart22
import Phase4ABetaTargetPart23
import Phase4ABetaTargetPart24
import Phase4ABetaTargetPart25
import Phase4ABetaTargetPart26
import Phase4ABetaAxesData
import Phase4AFootprint
import Phase4ABetaCoverage0
import Phase4ABetaCoverage1
import Phase4ABetaCoverage2
import Phase4ABetaCoverage3
import Phase4ABetaCoverage4
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip.Beta
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def targets : List Target := targets0 ++ (targets1 ++ (targets2 ++ (targets3 ++ (targets4 ++ (targets5 ++ (targets6 ++ (targets7 ++ (targets8 ++ (targets9 ++ (targets10 ++ (targets11 ++ (targets12 ++ (targets13 ++ (targets14 ++ (targets15 ++ (targets16 ++ (targets17 ++ (targets18 ++ (targets19 ++ (targets20 ++ (targets21 ++ (targets22 ++ (targets23 ++ (targets24 ++ (targets25 ++ (targets26))))))))))))))))))))))))))
theorem targets_valid : ∀ g ∈ targets,∀ b∈g.blocks,b.Valid false g.axis := List.forall_mem_append.mpr ⟨targets0_valid,List.forall_mem_append.mpr ⟨targets1_valid,List.forall_mem_append.mpr ⟨targets2_valid,List.forall_mem_append.mpr ⟨targets3_valid,List.forall_mem_append.mpr ⟨targets4_valid,List.forall_mem_append.mpr ⟨targets5_valid,List.forall_mem_append.mpr ⟨targets6_valid,List.forall_mem_append.mpr ⟨targets7_valid,List.forall_mem_append.mpr ⟨targets8_valid,List.forall_mem_append.mpr ⟨targets9_valid,List.forall_mem_append.mpr ⟨targets10_valid,List.forall_mem_append.mpr ⟨targets11_valid,List.forall_mem_append.mpr ⟨targets12_valid,List.forall_mem_append.mpr ⟨targets13_valid,List.forall_mem_append.mpr ⟨targets14_valid,List.forall_mem_append.mpr ⟨targets15_valid,List.forall_mem_append.mpr ⟨targets16_valid,List.forall_mem_append.mpr ⟨targets17_valid,List.forall_mem_append.mpr ⟨targets18_valid,List.forall_mem_append.mpr ⟨targets19_valid,List.forall_mem_append.mpr ⟨targets20_valid,List.forall_mem_append.mpr ⟨targets21_valid,List.forall_mem_append.mpr ⟨targets22_valid,List.forall_mem_append.mpr ⟨targets23_valid,List.forall_mem_append.mpr ⟨targets24_valid,List.forall_mem_append.mpr ⟨targets25_valid,targets26_valid⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem targets_positive : targets.all (fun g => g.Positive 4)=true := by
  simp only [targets,List.all_append,targets0_positive,targets1_positive,targets2_positive,targets3_positive,targets4_positive,targets5_positive,targets6_positive,targets7_positive,targets8_positive,targets9_positive,targets10_positive,targets11_positive,targets12_positive,targets13_positive,targets14_positive,targets15_positive,targets16_positive,targets17_positive,targets18_positive,targets19_positive,targets20_positive,targets21_positive,targets22_positive,targets23_positive,targets24_positive,targets25_positive,targets26_positive,Bool.and_self]
theorem targets_axes : (targets.map Target.axis).toArray=allAxes.asArray := by decide +kernel
theorem targets_cover : (targets.flatMap Target.ids).mergeSort = List.range 146747 := by
  apply Phase4AAddresses.sorted_range
  apply Phase4AAddresses.perm_range
  · simp only [targets,List.flatMap_append,Phase4AAddresses.bits_append,addressMask0_bits,addressMask1_bits,addressMask2_bits,addressMask3_bits,addressMask4_bits,addressMask5_bits,addressMask6_bits,addressMask7_bits,addressMask8_bits,addressMask9_bits,addressMask10_bits,addressMask11_bits,addressMask12_bits,addressMask13_bits,addressMask14_bits,addressMask15_bits,addressMask16_bits,addressMask17_bits,addressMask18_bits,addressMask19_bits,addressMask20_bits,addressMask21_bits,addressMask22_bits,addressMask23_bits,addressMask24_bits,addressMask25_bits,addressMask26_bits] <;> decide +kernel
  · simp only [targets,List.flatMap_append,List.length_append,addressMask0_size,addressMask1_size,addressMask2_size,addressMask3_size,addressMask4_size,addressMask5_size,addressMask6_size,addressMask7_size,addressMask8_size,addressMask9_size,addressMask10_size,addressMask11_size,addressMask12_size,addressMask13_size,addressMask14_size,addressMask15_size,addressMask16_size,addressMask17_size,addressMask18_size,addressMask19_size,addressMask20_size,addressMask21_size,addressMask22_size,addressMask23_size,addressMask24_size,addressMask25_size,addressMask26_size] <;> decide +kernel
end RefinedBMV.AllNCubic.Interior.Phase4AStrip.Beta
