import M1IntJetReal
import M1IntJetD4R6G1105
import M1IntJetD4R6G1115
import M1IntJetD4R7G1105
import M1IntJetD4R7G1115
import M1IntJetD6R6G1105
import M1IntJetD6R6G1115
import M1IntJetD6R7G10999
import M1IntJetD6R7G1105
import M1IntJetD6R7G1115
import M1IntJetD8R7G10999
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
noncomputable section
open PerdewSunSchurPSD.M1IntJet
namespace PerdewSunSchurPSD.M1IntSampleRows
theorem real_M1IntJetD4R6G1105 :
    (M1IntJetD4R6G1105.g0.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g0, Encloses 445645 8589934592 r) ∧
    (M1IntJetD4R6G1105.g1.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g1, Encloses 428264845 8796093022208 r) ∧
    (M1IntJetD4R6G1105.g2.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g2, Encloses 85652969 3410204033024 r) ∧
    (M1IntJetD4R6G1105.g3.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g3, Encloses 2395142665891615 54006928369331994624 r) ∧
    (M1IntJetD4R6G1105.g4.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g4, Encloses 395501299562965 7829712813533691904 r) ∧
    (M1IntJetD4R6G1105.g5.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g5, Encloses 8993561745 174101138243584 r) ∧
    (M1IntJetD4R6G1105.g6.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g6, Encloses 5592667 17179869184 r) ∧
    (M1IntJetD4R6G1105.g7.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g7, Encloses 5374552987 17592186044416 r) ∧
    (M1IntJetD4R6G1105.g8.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g8, Encloses 2395142665891615 56551153187438985216 r) ∧
    (M1IntJetD4R6G1105.g9.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g9, Encloses 5374552987 34102040330240 r) ∧
    (M1IntJetD4R6G1105.g10.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g10, Encloses 94304287636875241 338882836338749472768 r) ∧
    (M1IntJetD4R6G1105.g11.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g11, Encloses 564328063635 1780449391149056 r) ∧
    (M1IntJetD4R6G1105.g12.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g12, Encloses 17546443 8589934592 r) ∧
    (M1IntJetD4R6G1105.g13.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g13, Encloses 16862131723 8796093022208 r) ∧
    (M1IntJetD4R6G1105.g14.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g14, Encloses 20815857871735 437725517571948544 r) ∧
    (M1IntJetD4R6G1105.g15.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g15, Encloses 94304287636875241 354847348293309038592 r) ∧
    (M1IntJetD4R6G1105.g16.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g16, Encloses 16862131723 17051020165120 r) ∧
    (M1IntJetD4R6G1105.g17.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g17, Encloses 1770523830915 1013957582127104 r) ∧
    (M1IntJetD4R6G1105.g18.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g18, Encloses 105 8192 r) ∧
    (M1IntJetD4R6G1105.g19.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g19, Encloses 100905 8388608 r) ∧
    (M1IntJetD4R6G1105.g20.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g20, Encloses 8993561745 185419622588416 r) ∧
    (M1IntJetD4R6G1105.g21.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g21, Encloses 564328063635 1891207872733184 r) ∧
    (M1IntJetD4R6G1105.g22.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g22, Encloses 1770523830915 1061724350406656 r) ∧
    (M1IntJetD4R6G1105.g23.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1105.g23, Encloses 20181 3252224 r) :=
  ⟨check_sound M1IntJetD4R6G1105.ok0,
    check_sound M1IntJetD4R6G1105.ok1,
    check_sound M1IntJetD4R6G1105.ok2,
    check_sound M1IntJetD4R6G1105.ok3,
    check_sound M1IntJetD4R6G1105.ok4,
    check_sound M1IntJetD4R6G1105.ok5,
    check_sound M1IntJetD4R6G1105.ok6,
    check_sound M1IntJetD4R6G1105.ok7,
    check_sound M1IntJetD4R6G1105.ok8,
    check_sound M1IntJetD4R6G1105.ok9,
    check_sound M1IntJetD4R6G1105.ok10,
    check_sound M1IntJetD4R6G1105.ok11,
    check_sound M1IntJetD4R6G1105.ok12,
    check_sound M1IntJetD4R6G1105.ok13,
    check_sound M1IntJetD4R6G1105.ok14,
    check_sound M1IntJetD4R6G1105.ok15,
    check_sound M1IntJetD4R6G1105.ok16,
    check_sound M1IntJetD4R6G1105.ok17,
    check_sound M1IntJetD4R6G1105.ok18,
    check_sound M1IntJetD4R6G1105.ok19,
    check_sound M1IntJetD4R6G1105.ok20,
    check_sound M1IntJetD4R6G1105.ok21,
    check_sound M1IntJetD4R6G1105.ok22,
    check_sound M1IntJetD4R6G1105.ok23⟩
theorem real_M1IntJetD4R6G1115 :
    (M1IntJetD4R6G1115.g0.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g0, Encloses 445645 8589934592 r) ∧
    (M1IntJetD4R6G1115.g1.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g1, Encloses 100270125 2199023255552 r) ∧
    (M1IntJetD4R6G1115.g2.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g2, Encloses 100270125 4131758538752 r) ∧
    (M1IntJetD4R6G1115.g3.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g3, Encloses 112155483834675 2553822455105847296 r) ∧
    (M1IntJetD4R6G1115.g4.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g4, Encloses 18519831925425 367290665257664512 r) ∧
    (M1IntJetD4R6G1115.g5.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g5, Encloses 2105672625 40774358007808 r) ∧
    (M1IntJetD4R6G1115.g6.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g6, Encloses 5592667 17179869184 r) ∧
    (M1IntJetD4R6G1115.g7.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g7, Encloses 1258350075 4398046511104 r) ∧
    (M1IntJetD4R6G1115.g8.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g8, Encloses 560777419173375 14021032424121565184 r) ∧
    (M1IntJetD4R6G1115.g9.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g9, Encloses 1258350075 8263517077504 r) ∧
    (M1IntJetD4R6G1115.g10.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g10, Encloses 22079567865033225 80123663755073552384 r) ∧
    (M1IntJetD4R6G1115.g11.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g11, Encloses 132126757875 417603082256384 r) ∧
    (M1IntJetD4R6G1115.g12.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g12, Encloses 17546443 8589934592 r) ∧
    (M1IntJetD4R6G1115.g13.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g13, Encloses 3947949675 2199023255552 r) ∧
    (M1IntJetD4R6G1115.g14.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g14, Encloses 92599159627125 2076123685499961344 r) ∧
    (M1IntJetD4R6G1115.g15.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g15, Encloses 22079567865033225 87979217256523497472 r) ∧
    (M1IntJetD4R6G1115.g16.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g16, Encloses 3947949675 4131758538752 r) ∧
    (M1IntJetD4R6G1115.g17.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g17, Encloses 414534715875 239734762766336 r) ∧
    (M1IntJetD4R6G1115.g18.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g18, Encloses 105 8192 r) ∧
    (M1IntJetD4R6G1115.g19.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g19, Encloses 23625 2097152 r) ∧
    (M1IntJetD4R6G1115.g20.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g20, Encloses 701890875 15447923646464 r) ∧
    (M1IntJetD4R6G1115.g21.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g21, Encloses 8808450525 31473552498688 r) ∧
    (M1IntJetD4R6G1115.g22.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g22, Encloses 27635647725 17549269704704 r) ∧
    (M1IntJetD4R6G1115.g23.length = 15 ∧ ∀ r ∈ M1IntJetD4R6G1115.g23, Encloses 23625 3940352 r) :=
  ⟨check_sound M1IntJetD4R6G1115.ok0,
    check_sound M1IntJetD4R6G1115.ok1,
    check_sound M1IntJetD4R6G1115.ok2,
    check_sound M1IntJetD4R6G1115.ok3,
    check_sound M1IntJetD4R6G1115.ok4,
    check_sound M1IntJetD4R6G1115.ok5,
    check_sound M1IntJetD4R6G1115.ok6,
    check_sound M1IntJetD4R6G1115.ok7,
    check_sound M1IntJetD4R6G1115.ok8,
    check_sound M1IntJetD4R6G1115.ok9,
    check_sound M1IntJetD4R6G1115.ok10,
    check_sound M1IntJetD4R6G1115.ok11,
    check_sound M1IntJetD4R6G1115.ok12,
    check_sound M1IntJetD4R6G1115.ok13,
    check_sound M1IntJetD4R6G1115.ok14,
    check_sound M1IntJetD4R6G1115.ok15,
    check_sound M1IntJetD4R6G1115.ok16,
    check_sound M1IntJetD4R6G1115.ok17,
    check_sound M1IntJetD4R6G1115.ok18,
    check_sound M1IntJetD4R6G1115.ok19,
    check_sound M1IntJetD4R6G1115.ok20,
    check_sound M1IntJetD4R6G1115.ok21,
    check_sound M1IntJetD4R6G1115.ok22,
    check_sound M1IntJetD4R6G1115.ok23⟩
theorem real_M1IntJetD4R7G1105 :
    (M1IntJetD4R7G1105.g0.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g0, Encloses 445645 8589934592 r) ∧
    (M1IntJetD4R7G1105.g1.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g1, Encloses 428264845 8796093022208 r) ∧
    (M1IntJetD4R7G1105.g2.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g2, Encloses 85652969 3410204033024 r) ∧
    (M1IntJetD4R7G1105.g3.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g3, Encloses 2395142665891615 54006928369331994624 r) ∧
    (M1IntJetD4R7G1105.g4.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g4, Encloses 395501299562965 7829712813533691904 r) ∧
    (M1IntJetD4R7G1105.g5.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g5, Encloses 8993561745 174101138243584 r) ∧
    (M1IntJetD4R7G1105.g6.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g6, Encloses 5592667 17179869184 r) ∧
    (M1IntJetD4R7G1105.g7.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g7, Encloses 5374552987 17592186044416 r) ∧
    (M1IntJetD4R7G1105.g8.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g8, Encloses 2395142665891615 56551153187438985216 r) ∧
    (M1IntJetD4R7G1105.g9.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g9, Encloses 5374552987 34102040330240 r) ∧
    (M1IntJetD4R7G1105.g10.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g10, Encloses 94304287636875241 338882836338749472768 r) ∧
    (M1IntJetD4R7G1105.g11.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g11, Encloses 564328063635 1780449391149056 r) ∧
    (M1IntJetD4R7G1105.g12.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g12, Encloses 17546443 8589934592 r) ∧
    (M1IntJetD4R7G1105.g13.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g13, Encloses 16862131723 8796093022208 r) ∧
    (M1IntJetD4R7G1105.g14.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g14, Encloses 20815857871735 437725517571948544 r) ∧
    (M1IntJetD4R7G1105.g15.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g15, Encloses 94304287636875241 354847348293309038592 r) ∧
    (M1IntJetD4R7G1105.g16.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g16, Encloses 16862131723 17051020165120 r) ∧
    (M1IntJetD4R7G1105.g17.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g17, Encloses 1770523830915 1013957582127104 r) ∧
    (M1IntJetD4R7G1105.g18.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g18, Encloses 105 8192 r) ∧
    (M1IntJetD4R7G1105.g19.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g19, Encloses 100905 8388608 r) ∧
    (M1IntJetD4R7G1105.g20.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g20, Encloses 8993561745 185419622588416 r) ∧
    (M1IntJetD4R7G1105.g21.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g21, Encloses 564328063635 1891207872733184 r) ∧
    (M1IntJetD4R7G1105.g22.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g22, Encloses 1770523830915 1061724350406656 r) ∧
    (M1IntJetD4R7G1105.g23.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1105.g23, Encloses 20181 3252224 r) :=
  ⟨check_sound M1IntJetD4R7G1105.ok0,
    check_sound M1IntJetD4R7G1105.ok1,
    check_sound M1IntJetD4R7G1105.ok2,
    check_sound M1IntJetD4R7G1105.ok3,
    check_sound M1IntJetD4R7G1105.ok4,
    check_sound M1IntJetD4R7G1105.ok5,
    check_sound M1IntJetD4R7G1105.ok6,
    check_sound M1IntJetD4R7G1105.ok7,
    check_sound M1IntJetD4R7G1105.ok8,
    check_sound M1IntJetD4R7G1105.ok9,
    check_sound M1IntJetD4R7G1105.ok10,
    check_sound M1IntJetD4R7G1105.ok11,
    check_sound M1IntJetD4R7G1105.ok12,
    check_sound M1IntJetD4R7G1105.ok13,
    check_sound M1IntJetD4R7G1105.ok14,
    check_sound M1IntJetD4R7G1105.ok15,
    check_sound M1IntJetD4R7G1105.ok16,
    check_sound M1IntJetD4R7G1105.ok17,
    check_sound M1IntJetD4R7G1105.ok18,
    check_sound M1IntJetD4R7G1105.ok19,
    check_sound M1IntJetD4R7G1105.ok20,
    check_sound M1IntJetD4R7G1105.ok21,
    check_sound M1IntJetD4R7G1105.ok22,
    check_sound M1IntJetD4R7G1105.ok23⟩
theorem real_M1IntJetD4R7G1115 :
    (M1IntJetD4R7G1115.g0.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g0, Encloses 445645 8589934592 r) ∧
    (M1IntJetD4R7G1115.g1.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g1, Encloses 100270125 2199023255552 r) ∧
    (M1IntJetD4R7G1115.g2.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g2, Encloses 100270125 4131758538752 r) ∧
    (M1IntJetD4R7G1115.g3.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g3, Encloses 112155483834675 2553822455105847296 r) ∧
    (M1IntJetD4R7G1115.g4.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g4, Encloses 18519831925425 367290665257664512 r) ∧
    (M1IntJetD4R7G1115.g5.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g5, Encloses 2105672625 40774358007808 r) ∧
    (M1IntJetD4R7G1115.g6.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g6, Encloses 5592667 17179869184 r) ∧
    (M1IntJetD4R7G1115.g7.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g7, Encloses 1258350075 4398046511104 r) ∧
    (M1IntJetD4R7G1115.g8.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g8, Encloses 560777419173375 14021032424121565184 r) ∧
    (M1IntJetD4R7G1115.g9.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g9, Encloses 1258350075 8263517077504 r) ∧
    (M1IntJetD4R7G1115.g10.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g10, Encloses 22079567865033225 80123663755073552384 r) ∧
    (M1IntJetD4R7G1115.g11.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g11, Encloses 132126757875 417603082256384 r) ∧
    (M1IntJetD4R7G1115.g12.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g12, Encloses 17546443 8589934592 r) ∧
    (M1IntJetD4R7G1115.g13.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g13, Encloses 3947949675 2199023255552 r) ∧
    (M1IntJetD4R7G1115.g14.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g14, Encloses 92599159627125 2076123685499961344 r) ∧
    (M1IntJetD4R7G1115.g15.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g15, Encloses 22079567865033225 87979217256523497472 r) ∧
    (M1IntJetD4R7G1115.g16.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g16, Encloses 3947949675 4131758538752 r) ∧
    (M1IntJetD4R7G1115.g17.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g17, Encloses 414534715875 239734762766336 r) ∧
    (M1IntJetD4R7G1115.g18.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g18, Encloses 105 8192 r) ∧
    (M1IntJetD4R7G1115.g19.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g19, Encloses 23625 2097152 r) ∧
    (M1IntJetD4R7G1115.g20.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g20, Encloses 701890875 15447923646464 r) ∧
    (M1IntJetD4R7G1115.g21.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g21, Encloses 8808450525 31473552498688 r) ∧
    (M1IntJetD4R7G1115.g22.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g22, Encloses 27635647725 17549269704704 r) ∧
    (M1IntJetD4R7G1115.g23.length = 15 ∧ ∀ r ∈ M1IntJetD4R7G1115.g23, Encloses 23625 3940352 r) :=
  ⟨check_sound M1IntJetD4R7G1115.ok0,
    check_sound M1IntJetD4R7G1115.ok1,
    check_sound M1IntJetD4R7G1115.ok2,
    check_sound M1IntJetD4R7G1115.ok3,
    check_sound M1IntJetD4R7G1115.ok4,
    check_sound M1IntJetD4R7G1115.ok5,
    check_sound M1IntJetD4R7G1115.ok6,
    check_sound M1IntJetD4R7G1115.ok7,
    check_sound M1IntJetD4R7G1115.ok8,
    check_sound M1IntJetD4R7G1115.ok9,
    check_sound M1IntJetD4R7G1115.ok10,
    check_sound M1IntJetD4R7G1115.ok11,
    check_sound M1IntJetD4R7G1115.ok12,
    check_sound M1IntJetD4R7G1115.ok13,
    check_sound M1IntJetD4R7G1115.ok14,
    check_sound M1IntJetD4R7G1115.ok15,
    check_sound M1IntJetD4R7G1115.ok16,
    check_sound M1IntJetD4R7G1115.ok17,
    check_sound M1IntJetD4R7G1115.ok18,
    check_sound M1IntJetD4R7G1115.ok19,
    check_sound M1IntJetD4R7G1115.ok20,
    check_sound M1IntJetD4R7G1115.ok21,
    check_sound M1IntJetD4R7G1115.ok22,
    check_sound M1IntJetD4R7G1115.ok23⟩
theorem real_M1IntJetD6R6G1105 :
    (M1IntJetD6R6G1105.g0.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g0, Encloses 445645 8589934592 r) ∧
    (M1IntJetD6R6G1105.g1.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g1, Encloses 100270125 2199023255552 r) ∧
    (M1IntJetD6R6G1105.g2.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g2, Encloses 100270125 4131758538752 r) ∧
    (M1IntJetD6R6G1105.g3.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g3, Encloses 112155483834675 2553822455105847296 r) ∧
    (M1IntJetD6R6G1105.g4.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g4, Encloses 18519831925425 367290665257664512 r) ∧
    (M1IntJetD6R6G1105.g5.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g5, Encloses 2105672625 40774358007808 r) ∧
    (M1IntJetD6R6G1105.g6.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g6, Encloses 5592667 17179869184 r) ∧
    (M1IntJetD6R6G1105.g7.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g7, Encloses 1258350075 4398046511104 r) ∧
    (M1IntJetD6R6G1105.g8.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g8, Encloses 560777419173375 14021032424121565184 r) ∧
    (M1IntJetD6R6G1105.g9.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g9, Encloses 1258350075 8263517077504 r) ∧
    (M1IntJetD6R6G1105.g10.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g10, Encloses 22079567865033225 80123663755073552384 r) ∧
    (M1IntJetD6R6G1105.g11.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g11, Encloses 132126757875 417603082256384 r) ∧
    (M1IntJetD6R6G1105.g12.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g12, Encloses 17546443 8589934592 r) ∧
    (M1IntJetD6R6G1105.g13.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g13, Encloses 3947949675 2199023255552 r) ∧
    (M1IntJetD6R6G1105.g14.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g14, Encloses 92599159627125 2076123685499961344 r) ∧
    (M1IntJetD6R6G1105.g15.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g15, Encloses 22079567865033225 87979217256523497472 r) ∧
    (M1IntJetD6R6G1105.g16.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g16, Encloses 3947949675 4131758538752 r) ∧
    (M1IntJetD6R6G1105.g17.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g17, Encloses 414534715875 239734762766336 r) ∧
    (M1IntJetD6R6G1105.g18.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g18, Encloses 105 8192 r) ∧
    (M1IntJetD6R6G1105.g19.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g19, Encloses 23625 2097152 r) ∧
    (M1IntJetD6R6G1105.g20.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g20, Encloses 701890875 15447923646464 r) ∧
    (M1IntJetD6R6G1105.g21.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g21, Encloses 8808450525 31473552498688 r) ∧
    (M1IntJetD6R6G1105.g22.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g22, Encloses 27635647725 17549269704704 r) ∧
    (M1IntJetD6R6G1105.g23.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1105.g23, Encloses 23625 3940352 r) :=
  ⟨check_sound M1IntJetD6R6G1105.ok0,
    check_sound M1IntJetD6R6G1105.ok1,
    check_sound M1IntJetD6R6G1105.ok2,
    check_sound M1IntJetD6R6G1105.ok3,
    check_sound M1IntJetD6R6G1105.ok4,
    check_sound M1IntJetD6R6G1105.ok5,
    check_sound M1IntJetD6R6G1105.ok6,
    check_sound M1IntJetD6R6G1105.ok7,
    check_sound M1IntJetD6R6G1105.ok8,
    check_sound M1IntJetD6R6G1105.ok9,
    check_sound M1IntJetD6R6G1105.ok10,
    check_sound M1IntJetD6R6G1105.ok11,
    check_sound M1IntJetD6R6G1105.ok12,
    check_sound M1IntJetD6R6G1105.ok13,
    check_sound M1IntJetD6R6G1105.ok14,
    check_sound M1IntJetD6R6G1105.ok15,
    check_sound M1IntJetD6R6G1105.ok16,
    check_sound M1IntJetD6R6G1105.ok17,
    check_sound M1IntJetD6R6G1105.ok18,
    check_sound M1IntJetD6R6G1105.ok19,
    check_sound M1IntJetD6R6G1105.ok20,
    check_sound M1IntJetD6R6G1105.ok21,
    check_sound M1IntJetD6R6G1105.ok22,
    check_sound M1IntJetD6R6G1105.ok23⟩
theorem real_M1IntJetD6R6G1115 :
    (M1IntJetD6R6G1115.g0.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g0, Encloses 445645 2147483648 r) ∧
    (M1IntJetD6R6G1115.g1.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g1, Encloses 100270125 549755813888 r) ∧
    (M1IntJetD6R6G1115.g2.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g2, Encloses 100270125 1032939634688 r) ∧
    (M1IntJetD6R6G1115.g3.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g3, Encloses 112155483834675 638455613776461824 r) ∧
    (M1IntJetD6R6G1115.g4.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g4, Encloses 18519831925425 91822666314416128 r) ∧
    (M1IntJetD6R6G1115.g5.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g5, Encloses 2105672625 10193589501952 r) ∧
    (M1IntJetD6R6G1115.g6.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g6, Encloses 5592667 4294967296 r) ∧
    (M1IntJetD6R6G1115.g7.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g7, Encloses 1258350075 1099511627776 r) ∧
    (M1IntJetD6R6G1115.g8.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g8, Encloses 560777419173375 3505258106030391296 r) ∧
    (M1IntJetD6R6G1115.g9.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g9, Encloses 1258350075 2065879269376 r) ∧
    (M1IntJetD6R6G1115.g10.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g10, Encloses 22079567865033225 20030915938768388096 r) ∧
    (M1IntJetD6R6G1115.g11.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g11, Encloses 132126757875 104400770564096 r) ∧
    (M1IntJetD6R6G1115.g12.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g12, Encloses 17546443 2147483648 r) ∧
    (M1IntJetD6R6G1115.g13.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g13, Encloses 3947949675 549755813888 r) ∧
    (M1IntJetD6R6G1115.g14.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g14, Encloses 92599159627125 519030921374990336 r) ∧
    (M1IntJetD6R6G1115.g15.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g15, Encloses 22079567865033225 21994804314130874368 r) ∧
    (M1IntJetD6R6G1115.g16.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g16, Encloses 3947949675 1032939634688 r) ∧
    (M1IntJetD6R6G1115.g17.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g17, Encloses 414534715875 59933690691584 r) ∧
    (M1IntJetD6R6G1115.g18.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g18, Encloses 105 2048 r) ∧
    (M1IntJetD6R6G1115.g19.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g19, Encloses 23625 524288 r) ∧
    (M1IntJetD6R6G1115.g20.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g20, Encloses 701890875 3861980911616 r) ∧
    (M1IntJetD6R6G1115.g21.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g21, Encloses 8808450525 7868388124672 r) ∧
    (M1IntJetD6R6G1115.g22.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g22, Encloses 27635647725 4387317426176 r) ∧
    (M1IntJetD6R6G1115.g23.length = 28 ∧ ∀ r ∈ M1IntJetD6R6G1115.g23, Encloses 23625 985088 r) :=
  ⟨check_sound M1IntJetD6R6G1115.ok0,
    check_sound M1IntJetD6R6G1115.ok1,
    check_sound M1IntJetD6R6G1115.ok2,
    check_sound M1IntJetD6R6G1115.ok3,
    check_sound M1IntJetD6R6G1115.ok4,
    check_sound M1IntJetD6R6G1115.ok5,
    check_sound M1IntJetD6R6G1115.ok6,
    check_sound M1IntJetD6R6G1115.ok7,
    check_sound M1IntJetD6R6G1115.ok8,
    check_sound M1IntJetD6R6G1115.ok9,
    check_sound M1IntJetD6R6G1115.ok10,
    check_sound M1IntJetD6R6G1115.ok11,
    check_sound M1IntJetD6R6G1115.ok12,
    check_sound M1IntJetD6R6G1115.ok13,
    check_sound M1IntJetD6R6G1115.ok14,
    check_sound M1IntJetD6R6G1115.ok15,
    check_sound M1IntJetD6R6G1115.ok16,
    check_sound M1IntJetD6R6G1115.ok17,
    check_sound M1IntJetD6R6G1115.ok18,
    check_sound M1IntJetD6R6G1115.ok19,
    check_sound M1IntJetD6R6G1115.ok20,
    check_sound M1IntJetD6R6G1115.ok21,
    check_sound M1IntJetD6R6G1115.ok22,
    check_sound M1IntJetD6R6G1115.ok23⟩
theorem real_M1IntJetD6R7G10999 :
    (M1IntJetD6R7G10999.g0.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g0, Encloses 160877845 134217728 r) ∧
    (M1IntJetD6R7G10999.g1.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g1, Encloses 135298267645 8796093022208 r) ∧
    (M1IntJetD6R7G10999.g2.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g2, Encloses 135298267645 8908970131456 r) ∧
    (M1IntJetD6R7G10999.g3.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g3, Encloses 756678156615359215 8471153833710452736 r) ∧
    (M1IntJetD6R7G10999.g4.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g4, Encloses 124947544275354565 310554033595088896 r) ∧
    (M1IntJetD6R7G10999.g5.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g5, Encloses 568252724109 623617507328 r) ∧
    (M1IntJetD6R7G10999.g6.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g6, Encloses 2018952787 268435456 r) ∧
    (M1IntJetD6R7G10999.g7.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g7, Encloses 1697939293867 17592186044416 r) ∧
    (M1IntJetD6R7G10999.g8.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g8, Encloses 756678156615359215 49294225412934598656 r) ∧
    (M1IntJetD6R7G10999.g9.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g9, Encloses 1697939293867 17817940262912 r) ∧
    (M1IntJetD6R7G10999.g10.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g10, Encloses 29792795037297565081 53154802701082558464 r) ∧
    (M1IntJetD6R7G10999.g11.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g11, Encloses 178283625856035 70618884079616 r) ∧
    (M1IntJetD6R7G10999.g12.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g12, Encloses 6334265923 134217728 r) ∧
    (M1IntJetD6R7G10999.g13.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g13, Encloses 5327117641243 8796093022208 r) ∧
    (M1IntJetD6R7G10999.g14.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g14, Encloses 124947544275354565 8125813050327433216 r) ∧
    (M1IntJetD6R7G10999.g15.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g15, Encloses 29792795037297565081 309311573757687496704 r) ∧
    (M1IntJetD6R7G10999.g16.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g16, Encloses 5327117641243 8908970131456 r) ∧
    (M1IntJetD6R7G10999.g17.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g17, Encloses 559347352330515 159042328592384 r) ∧
    (M1IntJetD6R7G10999.g18.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g18, Encloses 37905 128 r) ∧
    (M1IntJetD6R7G10999.g19.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g19, Encloses 31878105 8388608 r) ∧
    (M1IntJetD6R7G10999.g20.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g20, Encloses 568252724109 36945509604992 r) ∧
    (M1IntJetD6R7G10999.g21.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g21, Encloses 178283625856035 1847781574080896 r) ∧
    (M1IntJetD6R7G10999.g22.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g22, Encloses 559347352330515 925478606827904 r) ∧
    (M1IntJetD6R7G10999.g23.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G10999.g23, Encloses 31878105 8496256 r) :=
  ⟨check_sound M1IntJetD6R7G10999.ok0,
    check_sound M1IntJetD6R7G10999.ok1,
    check_sound M1IntJetD6R7G10999.ok2,
    check_sound M1IntJetD6R7G10999.ok3,
    check_sound M1IntJetD6R7G10999.ok4,
    check_sound M1IntJetD6R7G10999.ok5,
    check_sound M1IntJetD6R7G10999.ok6,
    check_sound M1IntJetD6R7G10999.ok7,
    check_sound M1IntJetD6R7G10999.ok8,
    check_sound M1IntJetD6R7G10999.ok9,
    check_sound M1IntJetD6R7G10999.ok10,
    check_sound M1IntJetD6R7G10999.ok11,
    check_sound M1IntJetD6R7G10999.ok12,
    check_sound M1IntJetD6R7G10999.ok13,
    check_sound M1IntJetD6R7G10999.ok14,
    check_sound M1IntJetD6R7G10999.ok15,
    check_sound M1IntJetD6R7G10999.ok16,
    check_sound M1IntJetD6R7G10999.ok17,
    check_sound M1IntJetD6R7G10999.ok18,
    check_sound M1IntJetD6R7G10999.ok19,
    check_sound M1IntJetD6R7G10999.ok20,
    check_sound M1IntJetD6R7G10999.ok21,
    check_sound M1IntJetD6R7G10999.ok22,
    check_sound M1IntJetD6R7G10999.ok23⟩
theorem real_M1IntJetD6R7G1105 :
    (M1IntJetD6R7G1105.g0.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g0, Encloses 445645 8589934592 r) ∧
    (M1IntJetD6R7G1105.g1.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g1, Encloses 100270125 2199023255552 r) ∧
    (M1IntJetD6R7G1105.g2.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g2, Encloses 100270125 4131758538752 r) ∧
    (M1IntJetD6R7G1105.g3.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g3, Encloses 112155483834675 2553822455105847296 r) ∧
    (M1IntJetD6R7G1105.g4.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g4, Encloses 18519831925425 367290665257664512 r) ∧
    (M1IntJetD6R7G1105.g5.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g5, Encloses 2105672625 40774358007808 r) ∧
    (M1IntJetD6R7G1105.g6.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g6, Encloses 5592667 17179869184 r) ∧
    (M1IntJetD6R7G1105.g7.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g7, Encloses 1258350075 4398046511104 r) ∧
    (M1IntJetD6R7G1105.g8.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g8, Encloses 560777419173375 14021032424121565184 r) ∧
    (M1IntJetD6R7G1105.g9.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g9, Encloses 1258350075 8263517077504 r) ∧
    (M1IntJetD6R7G1105.g10.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g10, Encloses 22079567865033225 80123663755073552384 r) ∧
    (M1IntJetD6R7G1105.g11.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g11, Encloses 132126757875 417603082256384 r) ∧
    (M1IntJetD6R7G1105.g12.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g12, Encloses 17546443 8589934592 r) ∧
    (M1IntJetD6R7G1105.g13.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g13, Encloses 3947949675 2199023255552 r) ∧
    (M1IntJetD6R7G1105.g14.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g14, Encloses 92599159627125 2076123685499961344 r) ∧
    (M1IntJetD6R7G1105.g15.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g15, Encloses 22079567865033225 87979217256523497472 r) ∧
    (M1IntJetD6R7G1105.g16.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g16, Encloses 3947949675 4131758538752 r) ∧
    (M1IntJetD6R7G1105.g17.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g17, Encloses 414534715875 239734762766336 r) ∧
    (M1IntJetD6R7G1105.g18.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g18, Encloses 105 8192 r) ∧
    (M1IntJetD6R7G1105.g19.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g19, Encloses 23625 2097152 r) ∧
    (M1IntJetD6R7G1105.g20.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g20, Encloses 701890875 15447923646464 r) ∧
    (M1IntJetD6R7G1105.g21.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g21, Encloses 8808450525 31473552498688 r) ∧
    (M1IntJetD6R7G1105.g22.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g22, Encloses 27635647725 17549269704704 r) ∧
    (M1IntJetD6R7G1105.g23.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1105.g23, Encloses 23625 3940352 r) :=
  ⟨check_sound M1IntJetD6R7G1105.ok0,
    check_sound M1IntJetD6R7G1105.ok1,
    check_sound M1IntJetD6R7G1105.ok2,
    check_sound M1IntJetD6R7G1105.ok3,
    check_sound M1IntJetD6R7G1105.ok4,
    check_sound M1IntJetD6R7G1105.ok5,
    check_sound M1IntJetD6R7G1105.ok6,
    check_sound M1IntJetD6R7G1105.ok7,
    check_sound M1IntJetD6R7G1105.ok8,
    check_sound M1IntJetD6R7G1105.ok9,
    check_sound M1IntJetD6R7G1105.ok10,
    check_sound M1IntJetD6R7G1105.ok11,
    check_sound M1IntJetD6R7G1105.ok12,
    check_sound M1IntJetD6R7G1105.ok13,
    check_sound M1IntJetD6R7G1105.ok14,
    check_sound M1IntJetD6R7G1105.ok15,
    check_sound M1IntJetD6R7G1105.ok16,
    check_sound M1IntJetD6R7G1105.ok17,
    check_sound M1IntJetD6R7G1105.ok18,
    check_sound M1IntJetD6R7G1105.ok19,
    check_sound M1IntJetD6R7G1105.ok20,
    check_sound M1IntJetD6R7G1105.ok21,
    check_sound M1IntJetD6R7G1105.ok22,
    check_sound M1IntJetD6R7G1105.ok23⟩
theorem real_M1IntJetD6R7G1115 :
    (M1IntJetD6R7G1115.g0.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g0, Encloses 445645 2147483648 r) ∧
    (M1IntJetD6R7G1115.g1.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g1, Encloses 100270125 549755813888 r) ∧
    (M1IntJetD6R7G1115.g2.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g2, Encloses 100270125 1032939634688 r) ∧
    (M1IntJetD6R7G1115.g3.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g3, Encloses 112155483834675 638455613776461824 r) ∧
    (M1IntJetD6R7G1115.g4.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g4, Encloses 18519831925425 91822666314416128 r) ∧
    (M1IntJetD6R7G1115.g5.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g5, Encloses 2105672625 10193589501952 r) ∧
    (M1IntJetD6R7G1115.g6.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g6, Encloses 5592667 4294967296 r) ∧
    (M1IntJetD6R7G1115.g7.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g7, Encloses 1258350075 1099511627776 r) ∧
    (M1IntJetD6R7G1115.g8.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g8, Encloses 560777419173375 3505258106030391296 r) ∧
    (M1IntJetD6R7G1115.g9.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g9, Encloses 1258350075 2065879269376 r) ∧
    (M1IntJetD6R7G1115.g10.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g10, Encloses 22079567865033225 20030915938768388096 r) ∧
    (M1IntJetD6R7G1115.g11.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g11, Encloses 132126757875 104400770564096 r) ∧
    (M1IntJetD6R7G1115.g12.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g12, Encloses 17546443 2147483648 r) ∧
    (M1IntJetD6R7G1115.g13.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g13, Encloses 3947949675 549755813888 r) ∧
    (M1IntJetD6R7G1115.g14.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g14, Encloses 92599159627125 519030921374990336 r) ∧
    (M1IntJetD6R7G1115.g15.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g15, Encloses 22079567865033225 21994804314130874368 r) ∧
    (M1IntJetD6R7G1115.g16.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g16, Encloses 3947949675 1032939634688 r) ∧
    (M1IntJetD6R7G1115.g17.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g17, Encloses 414534715875 59933690691584 r) ∧
    (M1IntJetD6R7G1115.g18.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g18, Encloses 105 2048 r) ∧
    (M1IntJetD6R7G1115.g19.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g19, Encloses 23625 524288 r) ∧
    (M1IntJetD6R7G1115.g20.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g20, Encloses 701890875 3861980911616 r) ∧
    (M1IntJetD6R7G1115.g21.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g21, Encloses 8808450525 7868388124672 r) ∧
    (M1IntJetD6R7G1115.g22.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g22, Encloses 27635647725 4387317426176 r) ∧
    (M1IntJetD6R7G1115.g23.length = 28 ∧ ∀ r ∈ M1IntJetD6R7G1115.g23, Encloses 23625 985088 r) :=
  ⟨check_sound M1IntJetD6R7G1115.ok0,
    check_sound M1IntJetD6R7G1115.ok1,
    check_sound M1IntJetD6R7G1115.ok2,
    check_sound M1IntJetD6R7G1115.ok3,
    check_sound M1IntJetD6R7G1115.ok4,
    check_sound M1IntJetD6R7G1115.ok5,
    check_sound M1IntJetD6R7G1115.ok6,
    check_sound M1IntJetD6R7G1115.ok7,
    check_sound M1IntJetD6R7G1115.ok8,
    check_sound M1IntJetD6R7G1115.ok9,
    check_sound M1IntJetD6R7G1115.ok10,
    check_sound M1IntJetD6R7G1115.ok11,
    check_sound M1IntJetD6R7G1115.ok12,
    check_sound M1IntJetD6R7G1115.ok13,
    check_sound M1IntJetD6R7G1115.ok14,
    check_sound M1IntJetD6R7G1115.ok15,
    check_sound M1IntJetD6R7G1115.ok16,
    check_sound M1IntJetD6R7G1115.ok17,
    check_sound M1IntJetD6R7G1115.ok18,
    check_sound M1IntJetD6R7G1115.ok19,
    check_sound M1IntJetD6R7G1115.ok20,
    check_sound M1IntJetD6R7G1115.ok21,
    check_sound M1IntJetD6R7G1115.ok22,
    check_sound M1IntJetD6R7G1115.ok23⟩
theorem real_M1IntJetD8R7G10999 :
    (M1IntJetD8R7G10999.g0.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g0, Encloses 36097245 33554432 r) ∧
    (M1IntJetD8R7G10999.g1.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g1, Encloses 22560778125 2199023255552 r) ∧
    (M1IntJetD8R7G10999.g2.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g2, Encloses 22560778125 2219994775552 r) ∧
    (M1IntJetD8R7G10999.g3.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g3, Encloses 8411661287600625 138483611018985472 r) ∧
    (M1IntJetD8R7G10999.g4.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g4, Encloses 4166962183220625 14189045252882432 r) ∧
    (M1IntJetD8R7G10999.g5.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g5, Encloses 473776340625 627318980608 r) ∧
    (M1IntJetD8R7G10999.g6.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g6, Encloses 453006027 67108864 r) ∧
    (M1IntJetD8R7G10999.g7.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g7, Encloses 283128766875 4398046511104 r) ∧
    (M1IntJetD8R7G10999.g8.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g8, Encloses 14019435479334375 1368566277735448576 r) ∧
    (M1IntJetD8R7G10999.g9.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g9, Encloses 283128766875 4439989551104 r) ∧
    (M1IntJetD8R7G10999.g10.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g10, Encloses 1655967589877491875 4344785318054985728 r) ∧
    (M1IntJetD8R7G10999.g11.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g11, Encloses 29728520521875 16132691984384 r) ∧
    (M1IntJetD8R7G10999.g12.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g12, Encloses 1421261883 33554432 r) ∧
    (M1IntJetD8R7G10999.g13.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g13, Encloses 888288676875 2199023255552 r) ∧
    (M1IntJetD8R7G10999.g14.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g14, Encloses 20834810916103125 2031283266434105344 r) ∧
    (M1IntJetD8R7G10999.g15.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g15, Encloses 1655967589877491875 25762453048759681024 r) ∧
    (M1IntJetD8R7G10999.g16.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g16, Encloses 888288676875 2219994775552 r) ∧
    (M1IntJetD8R7G10999.g17.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g17, Encloses 93270311071875 38999567630336 r) ∧
    (M1IntJetD8R7G10999.g18.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g18, Encloses 8505 32 r) ∧
    (M1IntJetD8R7G10999.g19.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g19, Encloses 5315625 2097152 r) ∧
    (M1IntJetD8R7G10999.g20.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g20, Encloses 473776340625 46181270946592 r) ∧
    (M1IntJetD8R7G10999.g21.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g21, Encloses 5945704104375 92381347401184 r) ∧
    (M1IntJetD8R7G10999.g22.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g22, Encloses 18654062214375 46249674138592 r) ∧
    (M1IntJetD8R7G10999.g23.length = 45 ∧ ∀ r ∈ M1IntJetD8R7G10999.g23, Encloses 5315625 2117152 r) :=
  ⟨check_sound M1IntJetD8R7G10999.ok0,
    check_sound M1IntJetD8R7G10999.ok1,
    check_sound M1IntJetD8R7G10999.ok2,
    check_sound M1IntJetD8R7G10999.ok3,
    check_sound M1IntJetD8R7G10999.ok4,
    check_sound M1IntJetD8R7G10999.ok5,
    check_sound M1IntJetD8R7G10999.ok6,
    check_sound M1IntJetD8R7G10999.ok7,
    check_sound M1IntJetD8R7G10999.ok8,
    check_sound M1IntJetD8R7G10999.ok9,
    check_sound M1IntJetD8R7G10999.ok10,
    check_sound M1IntJetD8R7G10999.ok11,
    check_sound M1IntJetD8R7G10999.ok12,
    check_sound M1IntJetD8R7G10999.ok13,
    check_sound M1IntJetD8R7G10999.ok14,
    check_sound M1IntJetD8R7G10999.ok15,
    check_sound M1IntJetD8R7G10999.ok16,
    check_sound M1IntJetD8R7G10999.ok17,
    check_sound M1IntJetD8R7G10999.ok18,
    check_sound M1IntJetD8R7G10999.ok19,
    check_sound M1IntJetD8R7G10999.ok20,
    check_sound M1IntJetD8R7G10999.ok21,
    check_sound M1IntJetD8R7G10999.ok22,
    check_sound M1IntJetD8R7G10999.ok23⟩
end PerdewSunSchurPSD.M1IntSampleRows
