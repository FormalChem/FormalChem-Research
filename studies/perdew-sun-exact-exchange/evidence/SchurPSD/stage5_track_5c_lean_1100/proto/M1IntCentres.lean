import M1IntJetReal
import M1IntAnchors
import M1IntJetD4
import M1IntJetD6
import M1IntJetD8
import M1IntJetD10
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
noncomputable section
open PerdewSunSchurPSD.M1IntJet PerdewSunSchurPSD.M1IntExp M1IntAnchors
namespace PerdewSunSchurPSD.M1IntCentres
theorem rows4 :
    (M1IntJetD4.g0.length = 15 ∧ ∀ r ∈ M1IntJetD4.g0, Encloses 445645 34359738368 r) ∧
    (M1IntJetD4.g1.length = 15 ∧ ∀ r ∈ M1IntJetD4.g1, Encloses 428264845 35184372088832 r) ∧
    (M1IntJetD4.g2.length = 15 ∧ ∀ r ∈ M1IntJetD4.g2, Encloses 85652969 13640816132096 r) ∧
    (M1IntJetD4.g3.length = 15 ∧ ∀ r ∈ M1IntJetD4.g3, Encloses 2395142665891615 216027713477327978496 r) ∧
    (M1IntJetD4.g4.length = 15 ∧ ∀ r ∈ M1IntJetD4.g4, Encloses 395501299562965 31318851254134767616 r) ∧
    (M1IntJetD4.g5.length = 15 ∧ ∀ r ∈ M1IntJetD4.g5, Encloses 8993561745 696404552974336 r) ∧
    (M1IntJetD4.g6.length = 15 ∧ ∀ r ∈ M1IntJetD4.g6, Encloses 5592667 68719476736 r) ∧
    (M1IntJetD4.g7.length = 15 ∧ ∀ r ∈ M1IntJetD4.g7, Encloses 5374552987 70368744177664 r) ∧
    (M1IntJetD4.g8.length = 15 ∧ ∀ r ∈ M1IntJetD4.g8, Encloses 2395142665891615 226204612749755940864 r) ∧
    (M1IntJetD4.g9.length = 15 ∧ ∀ r ∈ M1IntJetD4.g9, Encloses 5374552987 136408161320960 r) ∧
    (M1IntJetD4.g10.length = 15 ∧ ∀ r ∈ M1IntJetD4.g10, Encloses 94304287636875241 1355531345354997891072 r) ∧
    (M1IntJetD4.g11.length = 15 ∧ ∀ r ∈ M1IntJetD4.g11, Encloses 564328063635 7121797564596224 r) ∧
    (M1IntJetD4.g12.length = 15 ∧ ∀ r ∈ M1IntJetD4.g12, Encloses 17546443 34359738368 r) ∧
    (M1IntJetD4.g13.length = 15 ∧ ∀ r ∈ M1IntJetD4.g13, Encloses 16862131723 35184372088832 r) ∧
    (M1IntJetD4.g14.length = 15 ∧ ∀ r ∈ M1IntJetD4.g14, Encloses 20815857871735 1750902070287794176 r) ∧
    (M1IntJetD4.g15.length = 15 ∧ ∀ r ∈ M1IntJetD4.g15, Encloses 94304287636875241 1419389393173236154368 r) ∧
    (M1IntJetD4.g16.length = 15 ∧ ∀ r ∈ M1IntJetD4.g16, Encloses 16862131723 68204080660480 r) ∧
    (M1IntJetD4.g17.length = 15 ∧ ∀ r ∈ M1IntJetD4.g17, Encloses 1770523830915 4055830328508416 r) ∧
    (M1IntJetD4.g18.length = 15 ∧ ∀ r ∈ M1IntJetD4.g18, Encloses 105 32768 r) ∧
    (M1IntJetD4.g19.length = 15 ∧ ∀ r ∈ M1IntJetD4.g19, Encloses 100905 33554432 r) ∧
    (M1IntJetD4.g20.length = 15 ∧ ∀ r ∈ M1IntJetD4.g20, Encloses 8993561745 741678490353664 r) ∧
    (M1IntJetD4.g21.length = 15 ∧ ∀ r ∈ M1IntJetD4.g21, Encloses 564328063635 7564831490932736 r) ∧
    (M1IntJetD4.g22.length = 15 ∧ ∀ r ∈ M1IntJetD4.g22, Encloses 1770523830915 4246897401626624 r) ∧
    (M1IntJetD4.g23.length = 15 ∧ ∀ r ∈ M1IntJetD4.g23, Encloses 20181 13008896 r) :=
  ⟨check_sound M1IntJetD4.ok0,
    check_sound M1IntJetD4.ok1,
    check_sound M1IntJetD4.ok2,
    check_sound M1IntJetD4.ok3,
    check_sound M1IntJetD4.ok4,
    check_sound M1IntJetD4.ok5,
    check_sound M1IntJetD4.ok6,
    check_sound M1IntJetD4.ok7,
    check_sound M1IntJetD4.ok8,
    check_sound M1IntJetD4.ok9,
    check_sound M1IntJetD4.ok10,
    check_sound M1IntJetD4.ok11,
    check_sound M1IntJetD4.ok12,
    check_sound M1IntJetD4.ok13,
    check_sound M1IntJetD4.ok14,
    check_sound M1IntJetD4.ok15,
    check_sound M1IntJetD4.ok16,
    check_sound M1IntJetD4.ok17,
    check_sound M1IntJetD4.ok18,
    check_sound M1IntJetD4.ok19,
    check_sound M1IntJetD4.ok20,
    check_sound M1IntJetD4.ok21,
    check_sound M1IntJetD4.ok22,
    check_sound M1IntJetD4.ok23⟩
theorem rows6 :
    (M1IntJetD6.g0.length = 28 ∧ ∀ r ∈ M1IntJetD6.g0, Encloses 445645 34359738368 r) ∧
    (M1IntJetD6.g1.length = 28 ∧ ∀ r ∈ M1IntJetD6.g1, Encloses 428264845 35184372088832 r) ∧
    (M1IntJetD6.g2.length = 28 ∧ ∀ r ∈ M1IntJetD6.g2, Encloses 85652969 13640816132096 r) ∧
    (M1IntJetD6.g3.length = 28 ∧ ∀ r ∈ M1IntJetD6.g3, Encloses 2395142665891615 216027713477327978496 r) ∧
    (M1IntJetD6.g4.length = 28 ∧ ∀ r ∈ M1IntJetD6.g4, Encloses 395501299562965 31318851254134767616 r) ∧
    (M1IntJetD6.g5.length = 28 ∧ ∀ r ∈ M1IntJetD6.g5, Encloses 8993561745 696404552974336 r) ∧
    (M1IntJetD6.g6.length = 28 ∧ ∀ r ∈ M1IntJetD6.g6, Encloses 5592667 68719476736 r) ∧
    (M1IntJetD6.g7.length = 28 ∧ ∀ r ∈ M1IntJetD6.g7, Encloses 5374552987 70368744177664 r) ∧
    (M1IntJetD6.g8.length = 28 ∧ ∀ r ∈ M1IntJetD6.g8, Encloses 2395142665891615 226204612749755940864 r) ∧
    (M1IntJetD6.g9.length = 28 ∧ ∀ r ∈ M1IntJetD6.g9, Encloses 5374552987 136408161320960 r) ∧
    (M1IntJetD6.g10.length = 28 ∧ ∀ r ∈ M1IntJetD6.g10, Encloses 94304287636875241 1355531345354997891072 r) ∧
    (M1IntJetD6.g11.length = 28 ∧ ∀ r ∈ M1IntJetD6.g11, Encloses 564328063635 7121797564596224 r) ∧
    (M1IntJetD6.g12.length = 28 ∧ ∀ r ∈ M1IntJetD6.g12, Encloses 17546443 34359738368 r) ∧
    (M1IntJetD6.g13.length = 28 ∧ ∀ r ∈ M1IntJetD6.g13, Encloses 16862131723 35184372088832 r) ∧
    (M1IntJetD6.g14.length = 28 ∧ ∀ r ∈ M1IntJetD6.g14, Encloses 20815857871735 1750902070287794176 r) ∧
    (M1IntJetD6.g15.length = 28 ∧ ∀ r ∈ M1IntJetD6.g15, Encloses 94304287636875241 1419389393173236154368 r) ∧
    (M1IntJetD6.g16.length = 28 ∧ ∀ r ∈ M1IntJetD6.g16, Encloses 16862131723 68204080660480 r) ∧
    (M1IntJetD6.g17.length = 28 ∧ ∀ r ∈ M1IntJetD6.g17, Encloses 1770523830915 4055830328508416 r) ∧
    (M1IntJetD6.g18.length = 28 ∧ ∀ r ∈ M1IntJetD6.g18, Encloses 105 32768 r) ∧
    (M1IntJetD6.g19.length = 28 ∧ ∀ r ∈ M1IntJetD6.g19, Encloses 100905 33554432 r) ∧
    (M1IntJetD6.g20.length = 28 ∧ ∀ r ∈ M1IntJetD6.g20, Encloses 8993561745 741678490353664 r) ∧
    (M1IntJetD6.g21.length = 28 ∧ ∀ r ∈ M1IntJetD6.g21, Encloses 564328063635 7564831490932736 r) ∧
    (M1IntJetD6.g22.length = 28 ∧ ∀ r ∈ M1IntJetD6.g22, Encloses 1770523830915 4246897401626624 r) ∧
    (M1IntJetD6.g23.length = 28 ∧ ∀ r ∈ M1IntJetD6.g23, Encloses 20181 13008896 r) :=
  ⟨check_sound M1IntJetD6.ok0,
    check_sound M1IntJetD6.ok1,
    check_sound M1IntJetD6.ok2,
    check_sound M1IntJetD6.ok3,
    check_sound M1IntJetD6.ok4,
    check_sound M1IntJetD6.ok5,
    check_sound M1IntJetD6.ok6,
    check_sound M1IntJetD6.ok7,
    check_sound M1IntJetD6.ok8,
    check_sound M1IntJetD6.ok9,
    check_sound M1IntJetD6.ok10,
    check_sound M1IntJetD6.ok11,
    check_sound M1IntJetD6.ok12,
    check_sound M1IntJetD6.ok13,
    check_sound M1IntJetD6.ok14,
    check_sound M1IntJetD6.ok15,
    check_sound M1IntJetD6.ok16,
    check_sound M1IntJetD6.ok17,
    check_sound M1IntJetD6.ok18,
    check_sound M1IntJetD6.ok19,
    check_sound M1IntJetD6.ok20,
    check_sound M1IntJetD6.ok21,
    check_sound M1IntJetD6.ok22,
    check_sound M1IntJetD6.ok23⟩
theorem rows8 :
    (M1IntJetD8.g0.length = 45 ∧ ∀ r ∈ M1IntJetD8.g0, Encloses 445645 34359738368 r) ∧
    (M1IntJetD8.g1.length = 45 ∧ ∀ r ∈ M1IntJetD8.g1, Encloses 428264845 35184372088832 r) ∧
    (M1IntJetD8.g2.length = 45 ∧ ∀ r ∈ M1IntJetD8.g2, Encloses 85652969 13640816132096 r) ∧
    (M1IntJetD8.g3.length = 45 ∧ ∀ r ∈ M1IntJetD8.g3, Encloses 2395142665891615 216027713477327978496 r) ∧
    (M1IntJetD8.g4.length = 45 ∧ ∀ r ∈ M1IntJetD8.g4, Encloses 395501299562965 31318851254134767616 r) ∧
    (M1IntJetD8.g5.length = 45 ∧ ∀ r ∈ M1IntJetD8.g5, Encloses 8993561745 696404552974336 r) ∧
    (M1IntJetD8.g6.length = 45 ∧ ∀ r ∈ M1IntJetD8.g6, Encloses 5592667 68719476736 r) ∧
    (M1IntJetD8.g7.length = 45 ∧ ∀ r ∈ M1IntJetD8.g7, Encloses 5374552987 70368744177664 r) ∧
    (M1IntJetD8.g8.length = 45 ∧ ∀ r ∈ M1IntJetD8.g8, Encloses 2395142665891615 226204612749755940864 r) ∧
    (M1IntJetD8.g9.length = 45 ∧ ∀ r ∈ M1IntJetD8.g9, Encloses 5374552987 136408161320960 r) ∧
    (M1IntJetD8.g10.length = 45 ∧ ∀ r ∈ M1IntJetD8.g10, Encloses 94304287636875241 1355531345354997891072 r) ∧
    (M1IntJetD8.g11.length = 45 ∧ ∀ r ∈ M1IntJetD8.g11, Encloses 564328063635 7121797564596224 r) ∧
    (M1IntJetD8.g12.length = 45 ∧ ∀ r ∈ M1IntJetD8.g12, Encloses 17546443 34359738368 r) ∧
    (M1IntJetD8.g13.length = 45 ∧ ∀ r ∈ M1IntJetD8.g13, Encloses 16862131723 35184372088832 r) ∧
    (M1IntJetD8.g14.length = 45 ∧ ∀ r ∈ M1IntJetD8.g14, Encloses 20815857871735 1750902070287794176 r) ∧
    (M1IntJetD8.g15.length = 45 ∧ ∀ r ∈ M1IntJetD8.g15, Encloses 94304287636875241 1419389393173236154368 r) ∧
    (M1IntJetD8.g16.length = 45 ∧ ∀ r ∈ M1IntJetD8.g16, Encloses 16862131723 68204080660480 r) ∧
    (M1IntJetD8.g17.length = 45 ∧ ∀ r ∈ M1IntJetD8.g17, Encloses 1770523830915 4055830328508416 r) ∧
    (M1IntJetD8.g18.length = 45 ∧ ∀ r ∈ M1IntJetD8.g18, Encloses 105 32768 r) ∧
    (M1IntJetD8.g19.length = 45 ∧ ∀ r ∈ M1IntJetD8.g19, Encloses 100905 33554432 r) ∧
    (M1IntJetD8.g20.length = 45 ∧ ∀ r ∈ M1IntJetD8.g20, Encloses 8993561745 741678490353664 r) ∧
    (M1IntJetD8.g21.length = 45 ∧ ∀ r ∈ M1IntJetD8.g21, Encloses 564328063635 7564831490932736 r) ∧
    (M1IntJetD8.g22.length = 45 ∧ ∀ r ∈ M1IntJetD8.g22, Encloses 1770523830915 4246897401626624 r) ∧
    (M1IntJetD8.g23.length = 45 ∧ ∀ r ∈ M1IntJetD8.g23, Encloses 20181 13008896 r) :=
  ⟨check_sound M1IntJetD8.ok0,
    check_sound M1IntJetD8.ok1,
    check_sound M1IntJetD8.ok2,
    check_sound M1IntJetD8.ok3,
    check_sound M1IntJetD8.ok4,
    check_sound M1IntJetD8.ok5,
    check_sound M1IntJetD8.ok6,
    check_sound M1IntJetD8.ok7,
    check_sound M1IntJetD8.ok8,
    check_sound M1IntJetD8.ok9,
    check_sound M1IntJetD8.ok10,
    check_sound M1IntJetD8.ok11,
    check_sound M1IntJetD8.ok12,
    check_sound M1IntJetD8.ok13,
    check_sound M1IntJetD8.ok14,
    check_sound M1IntJetD8.ok15,
    check_sound M1IntJetD8.ok16,
    check_sound M1IntJetD8.ok17,
    check_sound M1IntJetD8.ok18,
    check_sound M1IntJetD8.ok19,
    check_sound M1IntJetD8.ok20,
    check_sound M1IntJetD8.ok21,
    check_sound M1IntJetD8.ok22,
    check_sound M1IntJetD8.ok23⟩
theorem rows10 :
    (M1IntJetD10.g0.length = 66 ∧ ∀ r ∈ M1IntJetD10.g0, Encloses 53923045 2147483648 r) ∧
    (M1IntJetD10.g1.length = 66 ∧ ∀ r ∈ M1IntJetD10.g1, Encloses 51820046245 2199023255552 r) ∧
    (M1IntJetD10.g2.length = 66 ∧ ∀ r ∈ M1IntJetD10.g2, Encloses 10364009249 852551008256 r) ∧
    (M1IntJetD10.g3.length = 66 ∧ ∀ r ∈ M1IntJetD10.g3, Encloses 289812262572885415 13501732092332998656 r) ∧
    (M1IntJetD10.g4.length = 66 ∧ ∀ r ∈ M1IntJetD10.g4, Encloses 47855657247118765 1957428203383422976 r) ∧
    (M1IntJetD10.g5.length = 66 ∧ ∀ r ∈ M1IntJetD10.g5, Encloses 1088220971145 43525284560896 r) ∧
    (M1IntJetD10.g6.length = 66 ∧ ∀ r ∈ M1IntJetD10.g6, Encloses 676712707 4294967296 r) ∧
    (M1IntJetD10.g7.length = 66 ∧ ∀ r ∈ M1IntJetD10.g7, Encloses 650320911427 4398046511104 r) ∧
    (M1IntJetD10.g8.length = 66 ∧ ∀ r ∈ M1IntJetD10.g8, Encloses 289812262572885415 14137788296859746304 r) ∧
    (M1IntJetD10.g9.length = 66 ∧ ∀ r ∈ M1IntJetD10.g9, Encloses 650320911427 8525510082560 r) ∧
    (M1IntJetD10.g10.length = 66 ∧ ∀ r ∈ M1IntJetD10.g10, Encloses 11410818804061904161 84720709084687368192 r) ∧
    (M1IntJetD10.g11.length = 66 ∧ ∀ r ∈ M1IntJetD10.g11, Encloses 68283695699835 445112347787264 r) ∧
    (M1IntJetD10.g12.length = 66 ∧ ∀ r ∈ M1IntJetD10.g12, Encloses 2123119603 2147483648 r) ∧
    (M1IntJetD10.g13.length = 66 ∧ ∀ r ∈ M1IntJetD10.g13, Encloses 2040317938483 2199023255552 r) ∧
    (M1IntJetD10.g14.length = 66 ∧ ∀ r ∈ M1IntJetD10.g14, Encloses 2518718802479935 109431379392987136 r) ∧
    (M1IntJetD10.g15.length = 66 ∧ ∀ r ∈ M1IntJetD10.g15, Encloses 11410818804061904161 88711837073327259648 r) ∧
    (M1IntJetD10.g16.length = 66 ∧ ∀ r ∈ M1IntJetD10.g16, Encloses 2040317938483 4262755041280 r) ∧
    (M1IntJetD10.g17.length = 66 ∧ ∀ r ∈ M1IntJetD10.g17, Encloses 214233383540715 253489395531776 r) ∧
    (M1IntJetD10.g18.length = 66 ∧ ∀ r ∈ M1IntJetD10.g18, Encloses 12705 2048 r) ∧
    (M1IntJetD10.g19.length = 66 ∧ ∀ r ∈ M1IntJetD10.g19, Encloses 12209505 2097152 r) ∧
    (M1IntJetD10.g20.length = 66 ∧ ∀ r ∈ M1IntJetD10.g20, Encloses 1088220971145 46354905647104 r) ∧
    (M1IntJetD10.g21.length = 66 ∧ ∀ r ∈ M1IntJetD10.g21, Encloses 68283695699835 472801968183296 r) ∧
    (M1IntJetD10.g22.length = 66 ∧ ∀ r ∈ M1IntJetD10.g22, Encloses 214233383540715 265431087601664 r) ∧
    (M1IntJetD10.g23.length = 66 ∧ ∀ r ∈ M1IntJetD10.g23, Encloses 2441901 813056 r) :=
  ⟨check_sound M1IntJetD10.ok0,
    check_sound M1IntJetD10.ok1,
    check_sound M1IntJetD10.ok2,
    check_sound M1IntJetD10.ok3,
    check_sound M1IntJetD10.ok4,
    check_sound M1IntJetD10.ok5,
    check_sound M1IntJetD10.ok6,
    check_sound M1IntJetD10.ok7,
    check_sound M1IntJetD10.ok8,
    check_sound M1IntJetD10.ok9,
    check_sound M1IntJetD10.ok10,
    check_sound M1IntJetD10.ok11,
    check_sound M1IntJetD10.ok12,
    check_sound M1IntJetD10.ok13,
    check_sound M1IntJetD10.ok14,
    check_sound M1IntJetD10.ok15,
    check_sound M1IntJetD10.ok16,
    check_sound M1IntJetD10.ok17,
    check_sound M1IntJetD10.ok18,
    check_sound M1IntJetD10.ok19,
    check_sound M1IntJetD10.ok20,
    check_sound M1IntJetD10.ok21,
    check_sound M1IntJetD10.ok22,
    check_sound M1IntJetD10.ok23⟩
theorem exp0 :
    (readQ item0.lo ≤ Real.exp (-(item0.num/(item0.den:ℝ))) ∧ Real.exp (-(item0.num/(item0.den:ℝ))) ≤ readQ item0.hi) ∧
    (readQ item1.lo ≤ Real.exp (-(item1.num/(item1.den:ℝ))) ∧ Real.exp (-(item1.num/(item1.den:ℝ))) ≤ readQ item1.hi) ∧
    (readQ item2.lo ≤ Real.exp (-(item2.num/(item2.den:ℝ))) ∧ Real.exp (-(item2.num/(item2.den:ℝ))) ≤ readQ item2.hi) ∧
    (readQ item3.lo ≤ Real.exp (-(item3.num/(item3.den:ℝ))) ∧ Real.exp (-(item3.num/(item3.den:ℝ))) ≤ readQ item3.hi) ∧
    (readQ item4.lo ≤ Real.exp (-(item4.num/(item4.den:ℝ))) ∧ Real.exp (-(item4.num/(item4.den:ℝ))) ≤ readQ item4.hi) ∧
    (readQ item5.lo ≤ Real.exp (-(item5.num/(item5.den:ℝ))) ∧ Real.exp (-(item5.num/(item5.den:ℝ))) ≤ readQ item5.hi) ∧
    (readQ item6.lo ≤ Real.exp (-(item6.num/(item6.den:ℝ))) ∧ Real.exp (-(item6.num/(item6.den:ℝ))) ≤ readQ item6.hi) ∧
    (readQ item7.lo ≤ Real.exp (-(item7.num/(item7.den:ℝ))) ∧ Real.exp (-(item7.num/(item7.den:ℝ))) ≤ readQ item7.hi) :=
  ⟨anchor_sound item0 M1IntAnchors.ok0,
    anchor_sound item1 M1IntAnchors.ok1,
    anchor_sound item2 M1IntAnchors.ok2,
    anchor_sound item3 M1IntAnchors.ok3,
    anchor_sound item4 M1IntAnchors.ok4,
    anchor_sound item5 M1IntAnchors.ok5,
    anchor_sound item6 M1IntAnchors.ok6,
    anchor_sound item7 M1IntAnchors.ok7⟩
theorem exp8 :
    (readQ item8.lo ≤ Real.exp (-(item8.num/(item8.den:ℝ))) ∧ Real.exp (-(item8.num/(item8.den:ℝ))) ≤ readQ item8.hi) ∧
    (readQ item9.lo ≤ Real.exp (-(item9.num/(item9.den:ℝ))) ∧ Real.exp (-(item9.num/(item9.den:ℝ))) ≤ readQ item9.hi) ∧
    (readQ item10.lo ≤ Real.exp (-(item10.num/(item10.den:ℝ))) ∧ Real.exp (-(item10.num/(item10.den:ℝ))) ≤ readQ item10.hi) ∧
    (readQ item11.lo ≤ Real.exp (-(item11.num/(item11.den:ℝ))) ∧ Real.exp (-(item11.num/(item11.den:ℝ))) ≤ readQ item11.hi) ∧
    (readQ item12.lo ≤ Real.exp (-(item12.num/(item12.den:ℝ))) ∧ Real.exp (-(item12.num/(item12.den:ℝ))) ≤ readQ item12.hi) ∧
    (readQ item13.lo ≤ Real.exp (-(item13.num/(item13.den:ℝ))) ∧ Real.exp (-(item13.num/(item13.den:ℝ))) ≤ readQ item13.hi) ∧
    (readQ item14.lo ≤ Real.exp (-(item14.num/(item14.den:ℝ))) ∧ Real.exp (-(item14.num/(item14.den:ℝ))) ≤ readQ item14.hi) ∧
    (readQ item15.lo ≤ Real.exp (-(item15.num/(item15.den:ℝ))) ∧ Real.exp (-(item15.num/(item15.den:ℝ))) ≤ readQ item15.hi) :=
  ⟨anchor_sound item8 M1IntAnchors.ok8,
    anchor_sound item9 M1IntAnchors.ok9,
    anchor_sound item10 M1IntAnchors.ok10,
    anchor_sound item11 M1IntAnchors.ok11,
    anchor_sound item12 M1IntAnchors.ok12,
    anchor_sound item13 M1IntAnchors.ok13,
    anchor_sound item14 M1IntAnchors.ok14,
    anchor_sound item15 M1IntAnchors.ok15⟩
theorem exp16 :
    (readQ item16.lo ≤ Real.exp (-(item16.num/(item16.den:ℝ))) ∧ Real.exp (-(item16.num/(item16.den:ℝ))) ≤ readQ item16.hi) ∧
    (readQ item17.lo ≤ Real.exp (-(item17.num/(item17.den:ℝ))) ∧ Real.exp (-(item17.num/(item17.den:ℝ))) ≤ readQ item17.hi) ∧
    (readQ item18.lo ≤ Real.exp (-(item18.num/(item18.den:ℝ))) ∧ Real.exp (-(item18.num/(item18.den:ℝ))) ≤ readQ item18.hi) ∧
    (readQ item19.lo ≤ Real.exp (-(item19.num/(item19.den:ℝ))) ∧ Real.exp (-(item19.num/(item19.den:ℝ))) ≤ readQ item19.hi) ∧
    (readQ item20.lo ≤ Real.exp (-(item20.num/(item20.den:ℝ))) ∧ Real.exp (-(item20.num/(item20.den:ℝ))) ≤ readQ item20.hi) ∧
    (readQ item21.lo ≤ Real.exp (-(item21.num/(item21.den:ℝ))) ∧ Real.exp (-(item21.num/(item21.den:ℝ))) ≤ readQ item21.hi) ∧
    (readQ item22.lo ≤ Real.exp (-(item22.num/(item22.den:ℝ))) ∧ Real.exp (-(item22.num/(item22.den:ℝ))) ≤ readQ item22.hi) ∧
    (readQ item23.lo ≤ Real.exp (-(item23.num/(item23.den:ℝ))) ∧ Real.exp (-(item23.num/(item23.den:ℝ))) ≤ readQ item23.hi) :=
  ⟨anchor_sound item16 M1IntAnchors.ok16,
    anchor_sound item17 M1IntAnchors.ok17,
    anchor_sound item18 M1IntAnchors.ok18,
    anchor_sound item19 M1IntAnchors.ok19,
    anchor_sound item20 M1IntAnchors.ok20,
    anchor_sound item21 M1IntAnchors.ok21,
    anchor_sound item22 M1IntAnchors.ok22,
    anchor_sound item23 M1IntAnchors.ok23⟩
theorem exp24 :
    (readQ item24.lo ≤ Real.exp (-(item24.num/(item24.den:ℝ))) ∧ Real.exp (-(item24.num/(item24.den:ℝ))) ≤ readQ item24.hi) ∧
    (readQ item25.lo ≤ Real.exp (-(item25.num/(item25.den:ℝ))) ∧ Real.exp (-(item25.num/(item25.den:ℝ))) ≤ readQ item25.hi) ∧
    (readQ item26.lo ≤ Real.exp (-(item26.num/(item26.den:ℝ))) ∧ Real.exp (-(item26.num/(item26.den:ℝ))) ≤ readQ item26.hi) ∧
    (readQ item27.lo ≤ Real.exp (-(item27.num/(item27.den:ℝ))) ∧ Real.exp (-(item27.num/(item27.den:ℝ))) ≤ readQ item27.hi) ∧
    (readQ item28.lo ≤ Real.exp (-(item28.num/(item28.den:ℝ))) ∧ Real.exp (-(item28.num/(item28.den:ℝ))) ≤ readQ item28.hi) ∧
    (readQ item29.lo ≤ Real.exp (-(item29.num/(item29.den:ℝ))) ∧ Real.exp (-(item29.num/(item29.den:ℝ))) ≤ readQ item29.hi) ∧
    (readQ item30.lo ≤ Real.exp (-(item30.num/(item30.den:ℝ))) ∧ Real.exp (-(item30.num/(item30.den:ℝ))) ≤ readQ item30.hi) ∧
    (readQ item31.lo ≤ Real.exp (-(item31.num/(item31.den:ℝ))) ∧ Real.exp (-(item31.num/(item31.den:ℝ))) ≤ readQ item31.hi) :=
  ⟨anchor_sound item24 M1IntAnchors.ok24,
    anchor_sound item25 M1IntAnchors.ok25,
    anchor_sound item26 M1IntAnchors.ok26,
    anchor_sound item27 M1IntAnchors.ok27,
    anchor_sound item28 M1IntAnchors.ok28,
    anchor_sound item29 M1IntAnchors.ok29,
    anchor_sound item30 M1IntAnchors.ok30,
    anchor_sound item31 M1IntAnchors.ok31⟩
theorem pref0 : (57312300314338521386639/1208925819614629174706176:ℝ) ≤ ((85652969/208142336:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((85652969/208142336:ℝ) / Real.pi)^(3/2:ℝ) ≤ (57312300314338521386913/1208925819614629174706176:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref1 : (62749409008783014410031/604462909807314587353088:ℝ) ≤ ((2395142665891615/3451608470913024:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((2395142665891615/3451608470913024:ℝ) / Real.pi)^(3/2:ℝ) ≤ (62749409008783014410331/604462909807314587353088:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref2 : (33617671260005071534845/302231454903657293676544:ℝ) ≤ ((2395142665891615/3296321311604736:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((2395142665891615/3296321311604736:ℝ) / Real.pi)^(3/2:ℝ) ≤ (134470685040020286140023/1208925819614629174706176:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref3 : (149311557784725153089061/1208925819614629174706176:ℝ) ≤ ((20815857871735/26716645359616:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((20815857871735/26716645359616:ℝ) / Real.pi)^(3/2:ℝ) ≤ (149311557784725153089775/1208925819614629174706176:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref4 : (9612775774780452280605/75557863725914323419136:ℝ) ≤ ((17987123490/22634231273:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((17987123490/22634231273:ℝ) / Real.pi)^(3/2:ℝ) ≤ (153804412396487236490415/1208925819614629174706176:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref5 : (77340802824208832453699/604462909807314587353088:ℝ) ≤ ((428264845/536870912:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((428264845/536870912:ℝ) / Real.pi)^(3/2:ℝ) ≤ (77340802824208832454069/604462909807314587353088:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref6 : (163458638065788072558385/1208925819614629174706176:ℝ) ≤ ((395501299562965/477887744966656:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((395501299562965/477887744966656:ℝ) / Real.pi)^(3/2:ℝ) ≤ (163458638065788072559167/1208925819614629174706176:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref7 : (169044061353304625530087/1208925819614629174706176:ℝ) ≤ ((8993561745/10626290176:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((8993561745/10626290176:ℝ) / Real.pi)^(3/2:ℝ) ≤ (10565253834581539095681/75557863725914323419136:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref8 : (170138862538597228816945/1208925819614629174706176:ℝ) ≤ ((445645/524288:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((445645/524288:ℝ) / Real.pi)^(3/2:ℝ) ≤ (170138862538597228817759/1208925819614629174706176:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref9 : (900840142992132440910463/1208925819614629174706176:ℝ) ≤ ((5374552987/2081423360:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((5374552987/2081423360:ℝ) / Real.pi)^(3/2:ℝ) ≤ (450420071496066220457383/604462909807314587353088:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref10 : (1972602435389789540286199/1208925819614629174706176:ℝ) ≤ ((94304287636875241/21658163347980288:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((94304287636875241/21658163347980288:ℝ) / Real.pi)^(3/2:ℝ) ≤ (986301217694894770147809/604462909807314587353088:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref11 : (528405780443021576471875/302231454903657293676544:ℝ) ≤ ((94304287636875241/20683766866378752:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((94304287636875241/20683766866378752:ℝ) / Real.pi)^(3/2:ℝ) ≤ (2113623121772086305897593/1208925819614629174706176:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref12 : (2346893187633555030603233/1208925819614629174706176:ℝ) ≤ ((1128656127270/230860336027:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((1128656127270/230860336027:ℝ) / Real.pi)^(3/2:ℝ) ≤ (2346893187633555030614439/1208925819614629174706176:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref13 : (2431300069728870440387099/1208925819614629174706176:ℝ) ≤ ((5374552987/1073741824:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((5374552987/1073741824:ℝ) / Real.pi)^(3/2:ℝ) ≤ (607825017432217610099677/302231454903657293676544:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref14 : (1284629169441214140330051/604462909807314587353088:ℝ) ≤ ((564328063635/108670006784:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((564328063635/108670006784:ℝ) / Real.pi)^(3/2:ℝ) ≤ (1284629169441214140336185/604462909807314587353088:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref15 : (2674258691714800664314875/1208925819614629174706176:ℝ) ≤ ((5592667/1048576:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((5592667/1048576:ℝ) / Real.pi)^(3/2:ℝ) ≤ (2674258691714800664327645/1208925819614629174706176:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref16 : (14159499985544036039116781/1208925819614629174706176:ℝ) ≤ ((16862131723/1040711680:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((16862131723/1040711680:ℝ) / Real.pi)^(3/2:ℝ) ≤ (14159499985544036039184389/1208925819614629174706176:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref17 : (15502786120574143733055869/604462909807314587353088:ℝ) ≤ ((3541047661830/129605023243:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((3541047661830/129605023243:ℝ) / Real.pi)^(3/2:ℝ) ≤ (7751393060287071866564945/302231454903657293676544:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref18 : (8305537549076148845557047/302231454903657293676544:ℝ) ≤ ((1770523830915/61887059456:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((1770523830915/61887059456:ℝ) / Real.pi)^(3/2:ℝ) ≤ (33222150196304595382386813/1208925819614629174706176:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref19 : (9553857465719036281653005/302231454903657293676544:ℝ) ≤ ((16862131723/536870912:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((16862131723/536870912:ℝ) / Real.pi)^(3/2:ℝ) ≤ (19107714931438072563397243/604462909807314587353088:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref20 : (21017139500968841655345955/604462909807314587353088:ℝ) ≤ ((17546443/524288:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((17546443/524288:ℝ) / Real.pi)^(3/2:ℝ) ≤ (21017139500968841655446305/604462909807314587353088:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref21 : (222560506511304403339522763/1208925819614629174706176:ℝ) ≤ ((40362/397:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((40362/397:ℝ) / Real.pi)^(3/2:ℝ) ≤ (55640126627826100835146353/302231454903657293676544:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref22 : (300337068240837130842303879/604462909807314587353088:ℝ) ≤ ((100905/512:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((100905/512:ℝ) / Real.pi)^(3/2:ℝ) ≤ (600674136481674261687475767/1208925819614629174706176:ℝ) := by
  apply pref_enclosure <;> norm_num
theorem pref23 : (330349603978240109544513897/604462909807314587353088:ℝ) ≤ ((210/1:ℝ) / Real.pi)^(3/2:ℝ) ∧ ((210/1:ℝ) / Real.pi)^(3/2:ℝ) ≤ (660699207956480219092182401/1208925819614629174706176:ℝ) := by
  apply pref_enclosure <;> norm_num
end PerdewSunSchurPSD.M1IntCentres
