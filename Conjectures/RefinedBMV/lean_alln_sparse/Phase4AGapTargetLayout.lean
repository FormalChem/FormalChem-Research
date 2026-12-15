import Phase4AGapAxisRange0
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip.Gap
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def targets : List Target := layoutSuffix0
theorem targets_valid : ∀ g ∈ targets,∀ b∈g.blocks,b.Valid true g.axis := layoutSuffix0_valid
theorem targets_positive : targets.all (fun g => g.Positive 20)=true := layoutSuffix0_positive
theorem targets_axes : (targets.map Target.axis).toArray=allAxes.asArray := target_axes_array layoutAxes0
theorem targets_cover : (targets.flatMap Target.ids).mergeSort=List.range 149732 := by
  apply Phase4AAddresses.sorted_range
  apply Phase4AAddresses.perm_range
  · rw [targets,layoutSuffix0_bits] <;> decide +kernel
  · rw [targets,layoutSuffix0_size]
end RefinedBMV.AllNCubic.Interior.Phase4AStrip.Gap
