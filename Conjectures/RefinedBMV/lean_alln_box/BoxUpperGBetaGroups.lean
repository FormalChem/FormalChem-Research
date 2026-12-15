import BoxUpperGBetaGroupsCheck0
import BoxUpperGBetaGroupsCheck1
import BoxUpperGBetaGroupsCheck2
import BoxUpperGBetaGroupsCheck3
import BoxUpperGBetaGroupsCheck4

namespace RefinedBMV.AllNCubic.Interior

set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem BoxUpperGBetaGroups_at (i : Fin 38) : boxUpperBetaGroup BoxLeading18GSource.terms i.val=BoxUpperGBetaGroups[i.val]?.getD [] := by
  have hi := i.isLt
  by_cases hh0 : i.val<8
  · have E : 0+(i.val-0)=i.val := by omega
    simpa only [E] using BoxUpperGBetaGroups_part0 (⟨i.val-0,by omega⟩ : Fin 8)
  by_cases hh8 : i.val<16
  · have E : 8+(i.val-8)=i.val := by omega
    simpa only [E] using BoxUpperGBetaGroups_part8 (⟨i.val-8,by omega⟩ : Fin 8)
  by_cases hh16 : i.val<24
  · have E : 16+(i.val-16)=i.val := by omega
    simpa only [E] using BoxUpperGBetaGroups_part16 (⟨i.val-16,by omega⟩ : Fin 8)
  by_cases hh24 : i.val<32
  · have E : 24+(i.val-24)=i.val := by omega
    simpa only [E] using BoxUpperGBetaGroups_part24 (⟨i.val-24,by omega⟩ : Fin 8)
  have E : 32+(i.val-32)=i.val := by omega
  simpa only [E] using BoxUpperGBetaGroups_part32 (⟨i.val-32,by omega⟩ : Fin 6)

end RefinedBMV.AllNCubic.Interior
