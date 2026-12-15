import AffineRow122_3_2_032
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check122_3_2_032_187 : directCheck row122_3_2_032 187 (2^2688) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
