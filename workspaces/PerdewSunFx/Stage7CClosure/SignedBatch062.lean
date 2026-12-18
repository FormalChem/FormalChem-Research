import Stage7CClosure.SignedColumns0620
import Stage7CClosure.SignedColumns0621
import Stage7CClosure.SignedColumns0622
import Stage7CClosure.SignedGrid
import Stage7CClosure.RefinedBatch060

namespace Stage7C.Signed
open Dyad
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

def signed062 : RowPlan :=
  (refined060[2]'(by decide +kernel),
   ⟨[signed062Span0, signed062Span1, signed062Span2, signed062Span3, signed062Span4, signed062Span5, signed062Span6, signed062Span7, signed062Span8, signed062Span9, signed062Span10, signed062Span11, signed062Span12, signed062Span13, signed062Span14, signed062Span15, signed062Span16, signed062Span17, signed062Span18, signed062Span19, signed062Span20, signed062Span21, signed062Span22, signed062Span23, signed062Span24, signed062Span25, signed062Span26, signed062Span27, signed062Span28, signed062Span29, signed062Span30], 0x1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001700000000000000000000000000000000001600000000000000000000000000000000001500000000000000000000000000000000001400000000000000000000000000000000001300000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000000001000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000e00000000000000000000000000000000000d00000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000b00000000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000008000000000000000000000000000000000007000000000000000000000000000000000006000000000000000000000000000000000005000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [[(3392, 5575461474066238646902734378610495767290592, [(4, false)])],
    [(4032, 5575481412619318594018823574154507185025317, [(4, false)])],
    [(31552, 5576421153039206316791221008517040357017741, [(4, false)]),
      (32832, 5576443749813626993097959815916747587653263, [(4, false)]),
      (33472, 5576455712816590428186520509844195590897610, [(4, false)]),
      (33792, 5576461029703758378492685931924296272140461, [(4, false)]),
      (33952, 5576463688147546489838996200302008445727429, [(4, false)]),
      (34112, 5576465017363677728873652321601104165552993, [(0, false), (5, false), (6, false), (8, false), (9, false), (12, false), (13, false), (15, false), (16, false), (20, false), (21, false), (23, false), (24, false), (27, false), (28, false), (30, false)])],
    [(41792, 5576512869217142163611406687425831796667038, [(4, false)])],
    [(44352, 5576536795285867157720243178988810452149431, [(4, false)])],
    [(54592, 5576559392156418721124414886935258904657920, [(4, false)])],
    [(64832, 5576612561294466128297947736328813463139751, [(4, false)])],
    [(75072, 5576660413499404860193157198508802168274364, [(3, false), (19, false)])],
    [(85312, 5576741496393596716283013903758343062683648, [(4, false)]),
      (95552, 5576819920845388520772166284668533106679706, [(4, false)])],
    [(110912, 5576982086658656613432299891634475553989112, [(3, false), (19, false)])],
    [(116032, 5577016646583709885258256851028601595083357, [(4, false)])],
    [(118592, 5577059181879256378313257244092446020392816, [(4, false)]),
      (119872, 5577080449527076979813798870906815652523106, [(4, false)]),
      (121152, 5577088424894900179491604303934208585704825, [(2, false), (10, false), (14, false), (17, false), (22, false), (25, false), (29, false)])],
    [(127552, 5577128301734718614410830455318154064469262, [(3, false), (18, false), (26, false)]),
      (128192, 5577134947874672150916556656964889294667776, [(2, false), (11, false), (17, false), (22, false), (25, false), (29, false)]),
      (128832, 5577145581698641064727912757024969000484864, [(2, false), (11, false), (17, false), (22, false), (25, false), (29, false)])],
    [(131392, 5577149569382640898225973701438162510380488, [(2, false), (11, false), (17, false), (22, false), (25, false), (29, false)])],
    [(156992, 5577206726187680591522898503747983317663744, [(3, false), (19, false)])],
    [(167232, 5577366233546084292461273356041454184789251, [(3, false), (19, false)])],
    [(177472, 5577445987225700837170917686088493499940864, [(3, false), (19, false)])],
    [(197952, 5577606823813585678034334883150117220646912, [(4, false)])],
    [(218432, 5577669297531045443840194525792926580080640, [(4, false)])],
    [(228672, 5577679931353378398746064246431648872462782, [(4, false)])],
    [(238912, 5577683919037157404760220035483308776226816, [(4, false)])],
    [(249152, 5577689235948922986931281623233341318081360, [(4, false)])],
    [(251712, 5577693223632754284318518635922007995646783, [(2, false), (11, false), (19, false)])],
    [(264512, 5577697211316708569003218007491123824745846, [(1, false), (7, false), (10, false), (14, false), (17, false), (22, false), (25, false), (29, false)]),
      (267072, 5577699869772696210146182642025067522823853, [(1, false), (7, false), (10, false), (14, false), (17, false), (22, false), (25, false), (29, false)]),
      (269632, 5577699869772694239271465818225836060030595, [(0, false), (5, false), (6, false), (8, false), (10, true), (14, true), (17, false), (22, false), (25, false), (29, false)]),
      (272192, 5577701199000688955609978995575066671124730, [(0, false), (5, false), (6, false), (8, false), (9, false), (12, false), (13, false), (15, false), (16, false), (20, false), (21, false), (23, false), (25, true), (29, true)]),
      (274752, 5577702528228684351078258736746791895798223, [(0, false), (5, false), (6, false), (8, false), (9, false), (12, false), (13, false), (15, false), (16, false), (20, false), (21, false), (23, false), (24, false), (27, false), (29, true)]),
      (277312, 5577702528228683985423097000410124209921729, [(0, false), (5, false), (6, false), (8, false), (9, false), (12, false), (13, false), (15, false), (16, false), (20, false), (21, false), (23, false), (24, false), (27, false), (28, false), (30, false)]),
      (279872, 5577703857456679415544020112395178195504206, [(0, false), (5, false), (6, false), (8, false), (9, false), (12, false), (13, false), (15, false), (16, false), (20, false), (21, false), (23, false), (24, false), (27, false), (28, false), (30, false)])]]⟩)

private theorem phases : signed062.2.spans.all Span.check = true :=
  span_cons signed062Span0_ok (span_cons signed062Span1_ok (span_cons signed062Span2_ok (span_cons signed062Span3_ok (span_cons signed062Span4_ok (span_cons signed062Span5_ok (span_cons signed062Span6_ok (span_cons signed062Span7_ok (span_cons signed062Span8_ok (span_cons signed062Span9_ok (span_cons signed062Span10_ok (span_cons signed062Span11_ok (span_cons signed062Span12_ok (span_cons signed062Span13_ok (span_cons signed062Span14_ok (span_cons signed062Span15_ok (span_cons signed062Span16_ok (span_cons signed062Span17_ok (span_cons signed062Span18_ok (span_cons signed062Span19_ok (span_cons signed062Span20_ok (span_cons signed062Span21_ok (span_cons signed062Span22_ok (span_cons signed062Span23_ok (span_cons signed062Span24_ok (span_cons signed062Span25_ok (span_cons signed062Span26_ok (span_cons signed062Span27_ok (span_cons signed062Span28_ok (span_cons signed062Span29_ok (span_cons signed062Span30_ok (rfl)))))))))))))))))))))))))))))))

private theorem step0 : ((checks signed062).take 22).all id = true := by decide +kernel
private theorem step1 : (((checks signed062).drop 22).take 10).all id = true := by decide +kernel
private theorem step2 : ((((checks signed062).drop 22).drop 10).take 8).all id = true := by decide +kernel
private theorem step3 : (((((checks signed062).drop 22).drop 10).drop 8).take 25).all id = true := by decide +kernel
private theorem step4 : ((((((checks signed062).drop 22).drop 10).drop 8).drop 25).take 22).all id = true := by decide +kernel
private theorem step5 : (((((((checks signed062).drop 22).drop 10).drop 8).drop 25).drop 22).take 11).all id = true := by decide +kernel
private theorem step6 : ((((((((checks signed062).drop 22).drop 10).drop 8).drop 25).drop 22).drop 11).take 12).all id = true := by decide +kernel
private theorem step7 : (((((((((checks signed062).drop 22).drop 10).drop 8).drop 25).drop 22).drop 11).drop 12).take 11).all id = true := by decide +kernel
private theorem step8 : ((((((((((checks signed062).drop 22).drop 10).drop 8).drop 25).drop 22).drop 11).drop 12).drop 11).take 17).all id = true := by decide +kernel
private theorem step9 : (((((((((((checks signed062).drop 22).drop 10).drop 8).drop 25).drop 22).drop 11).drop 12).drop 11).drop 17).take 25).all id = true := by decide +kernel
private theorem step10 : ((((((((((((checks signed062).drop 22).drop 10).drop 8).drop 25).drop 22).drop 11).drop 12).drop 11).drop 17).drop 25).take 11).all id = true := by decide +kernel
private theorem step11 : (((((((((((((checks signed062).drop 22).drop 10).drop 8).drop 25).drop 22).drop 11).drop 12).drop 11).drop 17).drop 25).drop 11).take 10).all id = true := by decide +kernel
private theorem step12 : ((((((((((((((checks signed062).drop 22).drop 10).drop 8).drop 25).drop 22).drop 11).drop 12).drop 11).drop 17).drop 25).drop 11).drop 10).take 10).all id = true := by decide +kernel
private theorem step13 : (((((((((((((((checks signed062).drop 22).drop 10).drop 8).drop 25).drop 22).drop 11).drop 12).drop 11).drop 17).drop 25).drop 11).drop 10).drop 10).take 10).all id = true := by decide +kernel
private theorem step14 : ((((((((((((((((checks signed062).drop 22).drop 10).drop 8).drop 25).drop 22).drop 11).drop 12).drop 11).drop 17).drop 25).drop 11).drop 10).drop 10).drop 10).take 8).all id = true := by decide +kernel
private theorem step15 : (((((((((((((((((checks signed062).drop 22).drop 10).drop 8).drop 25).drop 22).drop 11).drop 12).drop 11).drop 17).drop 25).drop 11).drop 10).drop 10).drop 10).drop 8).take 9).all id = true := by decide +kernel
private theorem step16 : ((((((((((((((((((checks signed062).drop 22).drop 10).drop 8).drop 25).drop 22).drop 11).drop 12).drop 11).drop 17).drop 25).drop 11).drop 10).drop 10).drop 10).drop 8).drop 9).take 8).all id = true := by decide +kernel
private theorem step17 : (((((((((((((((((((checks signed062).drop 22).drop 10).drop 8).drop 25).drop 22).drop 11).drop 12).drop 11).drop 17).drop 25).drop 11).drop 10).drop 10).drop 10).drop 8).drop 9).drop 8).take 10).all id = true := by decide +kernel
private theorem step18 : ((((((((((((((((((((checks signed062).drop 22).drop 10).drop 8).drop 25).drop 22).drop 11).drop 12).drop 11).drop 17).drop 25).drop 11).drop 10).drop 10).drop 10).drop 8).drop 9).drop 8).drop 10).take 8).all id = true := by decide +kernel
private theorem step19 : (((((((((((((((((((((checks signed062).drop 22).drop 10).drop 8).drop 25).drop 22).drop 11).drop 12).drop 11).drop 17).drop 25).drop 11).drop 10).drop 10).drop 10).drop 8).drop 9).drop 8).drop 10).drop 8).take 10).all id = true := by decide +kernel
private theorem step20 : ((((((((((((((((((((((checks signed062).drop 22).drop 10).drop 8).drop 25).drop 22).drop 11).drop 12).drop 11).drop 17).drop 25).drop 11).drop 10).drop 10).drop 10).drop 8).drop 9).drop 8).drop 10).drop 8).drop 10).take 8).all id = true := by decide +kernel
private theorem step21 : ((((((((((((((((((((((checks signed062).drop 22).drop 10).drop 8).drop 25).drop 22).drop 11).drop 12).drop 11).drop 17).drop 25).drop 11).drop 10).drop 10).drop 10).drop 8).drop 9).drop 8).drop 10).drop 8).drop 10).drop 8).all id = true := by decide +kernel

theorem signed062_ok : verified signed062 = true := by
  rw [verified,Bool.and_eq_true]
  exact ⟨phases, combineChecks 22 step0 (combineChecks 10 step1 (combineChecks 8 step2 (combineChecks 25 step3 (combineChecks 22 step4 (combineChecks 11 step5 (combineChecks 12 step6 (combineChecks 11 step7 (combineChecks 17 step8 (combineChecks 25 step9 (combineChecks 11 step10 (combineChecks 10 step11 (combineChecks 10 step12 (combineChecks 10 step13 (combineChecks 8 step14 (combineChecks 9 step15 (combineChecks 8 step16 (combineChecks 10 step17 (combineChecks 8 step18 (combineChecks 10 step19 (combineChecks 8 step20 (step21)))))))))))))))))))))⟩

end Stage7C.Signed
