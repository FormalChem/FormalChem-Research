import Stage8Universal.D512.Core.ProfileCheck
import Stage8Universal.D512.Core.LeavesD512_93_0
import Stage8Universal.D512.Core.LeavesD512_93_1
import Stage8Universal.D512.Core.LeavesD512_93_2
import Stage8Universal.D512.Core.LeavesD512_93_3
import Stage8Universal.D512.Core.LeavesD512_93_4
import Stage8Universal.D512.Core.LeavesD512_93_5
import Stage8Universal.D512.Core.LeavesD512_93_6
import Stage8Universal.D512.Core.LeavesD512_93_7
import Stage8Universal.D512.Core.LeavesD512_93_8
import Stage8Universal.D512.Core.LeavesD512_93_9
import Stage8Universal.D512.Core.LeavesD512_93_10
import Stage8Universal.D512.Core.LeavesD512_93_11
import Stage8Universal.D512.Core.LeavesD512_93_12
namespace Stage8Universal.D512.Candidate
open Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

theorem pr93_0_0 : Plan (.leaf .profile) (((boxAt 93 0).child true false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide true false base93_0)) :=
  .profile ⟨488716417910,977791044777,142695490654790781773497117444314,49122023830914298011312138488026,39838170457504183663621695867098,20279403379660377536012922390746,16643147536259400313220044949722,11186964801195720731820513822938⟩ ⟨179104477,716417911,13667637440718021298121736269,6274676075209747271593099341,15292334387933604747071062093,13826978686346312926606262349,-6320865935512223837579771827,33570647442727246363350138957⟩ (by decide +kernel)
theorem pr93_0_1 : Plan (.leaf .profile) ((boxAt 93 0).child true true) (Core.Bisect.divide true true base93_0) :=
  .profile ⟨244358208955,488895522389,142989657351670064353097642958388,142989657351670064353097642958388,142989657351670064353097642958388,142989657351670064353097642958388,142989657351670064353097642958388,142989657351670064353097642958388⟩ ⟨89552238,358208956,10968386580932196423241302016,10968386580932196423241302016,10968386580932196423241302016,10968386580932196423241302016,10968386580932196423241302016,10968386580932196423241302016⟩ (by decide +kernel)
theorem plan93_0 : Plan (treeAt 93 0) (boxAt 93 0) base93_0 := by
  rw [treeAt_row 93 (by decide) 0 (by decide)]
  exact (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tail _ _) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) pr93_0_0) pr93_0_1)

end Stage8Universal.D512.Candidate
