import Stage8Universal.Core.ProfileCheck
import Stage8Universal.Core.LeavesD128_22

namespace Stage8Universal.D128.Candidate
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

theorem pr22_0_0 : Plan (.leaf .profile) ((boxAt 22 0).child true true) (Core.Bisect.divide true true base22_0) :=
  .profile ⟨61193245778,122814258912,3619347773569181040378365264011965,2894702063614114034911845696938685,1676766866386426919641782975210173,1355906967035448070403769512239805,937820430949839322027622527935165,721338732143290404601219698926269⟩ ⟨71294559,570356473,5827284697198822145228527189514,9320490872106323714668469501450,21421954005687432840852753169930,3367158659314152841928324759050,-8664941010948792854382597292534,16864426357347774301687986863626⟩ (by decide +kernel)
theorem plan22_0 : Plan (treeAt 22 0) (boxAt 22 0) base22_0 :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tail _ _) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) pr22_0_0)

end Stage8Universal.D128.Candidate
