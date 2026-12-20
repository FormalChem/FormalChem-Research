import Stage7CClosure.SignedColumns0630
import Stage7CClosure.SignedColumns0631
import Stage7CClosure.SignedColumns0632
import Stage7CClosure.SignedGrid
import Stage7CClosure.RefinedBatch063

namespace Stage7C.Signed
open Dyad
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

def signed063 : RowPlan :=
  (refined063[0]'(by decide +kernel),
   ⟨[signed063Span0, signed063Span1, signed063Span2, signed063Span3, signed063Span4, signed063Span5, signed063Span6, signed063Span7, signed063Span8, signed063Span9, signed063Span10, signed063Span11, signed063Span12, signed063Span13, signed063Span14, signed063Span15, signed063Span16, signed063Span17, signed063Span18, signed063Span19, signed063Span20, signed063Span21, signed063Span22, signed063Span23, signed063Span24, signed063Span25, signed063Span26, signed063Span27, signed063Span28, signed063Span29, signed063Span30], 0x1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001700000000000000000000000000000000001600000000000000000000000000000000001500000000000000000000000000000000001400000000000000000000000000000000001300000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000000001000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000e00000000000000000000000000000000000d00000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000b00000000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000008000000000000000000000000000000000007000000000000000000000000000000000006000000000000000000000000000000000005000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [[(3392, 5575461474066238646902734378610495767290592, [(4, false)])],
    [(4032, 5575481412619318594018823574154507185025317, [(4, false)])],
    [(31552, 5576421153039206316791221008517040357017741, [(4, false)]),
      (32832, 5576443749813626993097959815916747587653263, [(4, false)]),
      (33472, 5576455712816590428186520509844195590897610, [(4, false)]),
      (33792, 5576461029703758378492685931924296272140461, [(4, false)]),
      (33952, 5576463688147546489838996200302008445727429, [(4, false)]),
      (34032, 5576465017369589504810293331975858847361591, [(4, false)]),
      (34112, 5576466346591673513789525225408164445897569, [(1, false), (7, false), (10, false), (14, false), (17, false), (22, false), (25, false), (29, false)])],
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
      (119872, 5577080449527076979813798870906815652523106, [(3, false), (19, false)]),
      (121152, 5577088424894900179491604303934208585704825, [(1, false), (6, false), (8, false), (9, false), (12, false), (13, false), (15, false), (16, false), (20, false), (21, false), (23, false), (24, false), (27, false), (28, false), (30, false)])],
    [(127552, 5577128301734718614410830455318154064469262, [(2, false), (10, false), (14, false), (17, false), (22, false), (25, false), (29, false)]),
      (128832, 5577134947874672150916556656964889294667776, [(0, false), (5, false), (6, false), (8, false), (9, false), (12, false), (13, false), (15, false), (16, false), (20, false), (21, false), (23, false), (24, false), (27, false), (28, false), (30, false)])],
    [(129472, 5577149569382640898225973701438162510380488, [(1, false), (7, false), (10, false), (14, false), (17, false), (22, false), (25, false), (29, false)]),
      (130112, 5577152227838998737603133560641381308150276, [(4, false)]),
      (131392, 5577156215523371843830978897224128610142501, [(4, false)])],
    [(146752, 5577206726187708100855789373133863301442880, [(3, false), (19, false)]),
      (156992, 5577283821411436116643526924557479577649152, [(3, false), (19, false)])],
    [(167232, 5577366233546084292461273356041454184789251, [(3, false), (18, false), (26, false)])],
    [(172352, 5577445987225715519167209218719252407213059, [(3, false), (19, false)]),
      (177472, 5577484534837578599731231896493241629933568, [(3, false), (19, false)])],
    [(197952, 5577606823813585678034334883150117220646912, [(4, false)])],
    [(218432, 5577669297531045443840194525792926580080640, [(4, false)])],
    [(228672, 5577679931353378398746064246431648872462782, [(4, false)])],
    [(238912, 5577683919037157404760220035483308776226816, [(4, false)])],
    [(249152, 5577689235948922986931281623233341318081360, [(4, false)])],
    [(251712, 5577693223632754284318518635922007995646783, [(3, false), (19, false)])],
    [(260672, 5577697211316714700663056952204428791315677, [(3, false), (19, false)]),
      (261952, 5577697211316712513856043317764091182166112, [(3, false), (19, false)]),
      (264512, 5577698540544704353919090911298184105090422, [(2, false), (11, false), (18, false), (26, false)]),
      (267072, 5577699869772696210146182642025067522823853, [(2, false), (11, false), (18, false), (25, false), (29, false)]),
      (268352, 5577699869772695000823630560268319617727293, [(2, false), (11, false), (18, false), (25, false), (29, false)]),
      (269632, 5577701199000690024187338722032896340375171, [(2, false), (11, false), (18, false), (25, false), (29, false)]),
      (270912, 5577701199000689262635173979990412782678474, [(2, true), (11, false), (18, false), (25, false), (29, false)]),
      (272192, 5577701199000688955609978995575066671124730, [(2, true), (11, false), (18, true), (25, false), (29, false)]),
      (273472, 5577702528228684545802055318064459423633764, [(1, false), (7, false), (11, false), (18, true), (25, false), (29, false)]),
      (274752, 5577702528228684351078258736746791895798223, [(1, false), (7, false), (11, false), (18, true), (25, false), (29, false)]),
      (276032, 5577702528228684168106378019272686310987604, [(1, false), (7, false), (11, false), (18, true), (25, false), (29, false)]),
      (277312, 5577703857456679770338969904217184490266305, [(1, false), (7, false), (11, false), (18, true), (25, false), (29, false)]),
      (278592, 5577703857456679589036067877475217070028351, [(1, false), (7, false), (11, false), (17, false), (22, false), (25, false), (29, true)]),
      (279872, 5577705186684675200459893016202238475848782, [(1, false), (7, false), (11, false), (17, false), (22, false), (25, false), (29, true)])]]⟩)

private theorem phases : signed063.2.spans.all Span.check = true :=
  span_cons signed063Span0_ok (span_cons signed063Span1_ok (span_cons signed063Span2_ok (span_cons signed063Span3_ok (span_cons signed063Span4_ok (span_cons signed063Span5_ok (span_cons signed063Span6_ok (span_cons signed063Span7_ok (span_cons signed063Span8_ok (span_cons signed063Span9_ok (span_cons signed063Span10_ok (span_cons signed063Span11_ok (span_cons signed063Span12_ok (span_cons signed063Span13_ok (span_cons signed063Span14_ok (span_cons signed063Span15_ok (span_cons signed063Span16_ok (span_cons signed063Span17_ok (span_cons signed063Span18_ok (span_cons signed063Span19_ok (span_cons signed063Span20_ok (span_cons signed063Span21_ok (span_cons signed063Span22_ok (span_cons signed063Span23_ok (span_cons signed063Span24_ok (span_cons signed063Span25_ok (span_cons signed063Span26_ok (span_cons signed063Span27_ok (span_cons signed063Span28_ok (span_cons signed063Span29_ok (span_cons signed063Span30_ok (rfl)))))))))))))))))))))))))))))))

private theorem step0 : ((checks signed063).take 22).all id = true := by decide +kernel
private theorem step1 : (((checks signed063).drop 22).take 12).all id = true := by decide +kernel
private theorem step2 : ((((checks signed063).drop 22).drop 12).take 22).all id = true := by decide +kernel
private theorem step3 : (((((checks signed063).drop 22).drop 12).drop 22).take 23).all id = true := by decide +kernel
private theorem step4 : ((((((checks signed063).drop 22).drop 12).drop 22).drop 23).take 10).all id = true := by decide +kernel
private theorem step5 : (((((((checks signed063).drop 22).drop 12).drop 22).drop 23).drop 10).take 8).all id = true := by decide +kernel
private theorem step6 : ((((((((checks signed063).drop 22).drop 12).drop 22).drop 23).drop 10).drop 8).take 13).all id = true := by decide +kernel
private theorem step7 : (((((((((checks signed063).drop 22).drop 12).drop 22).drop 23).drop 10).drop 8).drop 13).take 8).all id = true := by decide +kernel
private theorem step8 : ((((((((((checks signed063).drop 22).drop 12).drop 22).drop 23).drop 10).drop 8).drop 13).drop 8).take 11).all id = true := by decide +kernel
private theorem step9 : (((((((((((checks signed063).drop 22).drop 12).drop 22).drop 23).drop 10).drop 8).drop 13).drop 8).drop 11).take 10).all id = true := by decide +kernel
private theorem step10 : ((((((((((((checks signed063).drop 22).drop 12).drop 22).drop 23).drop 10).drop 8).drop 13).drop 8).drop 11).drop 10).take 17).all id = true := by decide +kernel
private theorem step11 : (((((((((((((checks signed063).drop 22).drop 12).drop 22).drop 23).drop 10).drop 8).drop 13).drop 8).drop 11).drop 10).drop 17).take 18).all id = true := by decide +kernel
private theorem step12 : ((((((((((((((checks signed063).drop 22).drop 12).drop 22).drop 23).drop 10).drop 8).drop 13).drop 8).drop 11).drop 10).drop 17).drop 18).take 22).all id = true := by decide +kernel
private theorem step13 : (((((((((((((((checks signed063).drop 22).drop 12).drop 22).drop 23).drop 10).drop 8).drop 13).drop 8).drop 11).drop 10).drop 17).drop 18).drop 22).take 14).all id = true := by decide +kernel
private theorem step14 : ((((((((((((((((checks signed063).drop 22).drop 12).drop 22).drop 23).drop 10).drop 8).drop 13).drop 8).drop 11).drop 10).drop 17).drop 18).drop 22).drop 14).take 10).all id = true := by decide +kernel
private theorem step15 : (((((((((((((((((checks signed063).drop 22).drop 12).drop 22).drop 23).drop 10).drop 8).drop 13).drop 8).drop 11).drop 10).drop 17).drop 18).drop 22).drop 14).drop 10).take 11).all id = true := by decide +kernel
private theorem step16 : ((((((((((((((((((checks signed063).drop 22).drop 12).drop 22).drop 23).drop 10).drop 8).drop 13).drop 8).drop 11).drop 10).drop 17).drop 18).drop 22).drop 14).drop 10).drop 11).take 9).all id = true := by decide +kernel
private theorem step17 : (((((((((((((((((((checks signed063).drop 22).drop 12).drop 22).drop 23).drop 10).drop 8).drop 13).drop 8).drop 11).drop 10).drop 17).drop 18).drop 22).drop 14).drop 10).drop 11).drop 9).take 11).all id = true := by decide +kernel
private theorem step18 : ((((((((((((((((((((checks signed063).drop 22).drop 12).drop 22).drop 23).drop 10).drop 8).drop 13).drop 8).drop 11).drop 10).drop 17).drop 18).drop 22).drop 14).drop 10).drop 11).drop 9).drop 11).take 10).all id = true := by decide +kernel
private theorem step19 : (((((((((((((((((((((checks signed063).drop 22).drop 12).drop 22).drop 23).drop 10).drop 8).drop 13).drop 8).drop 11).drop 10).drop 17).drop 18).drop 22).drop 14).drop 10).drop 11).drop 9).drop 11).drop 10).take 10).all id = true := by decide +kernel
private theorem step20 : ((((((((((((((((((((((checks signed063).drop 22).drop 12).drop 22).drop 23).drop 10).drop 8).drop 13).drop 8).drop 11).drop 10).drop 17).drop 18).drop 22).drop 14).drop 10).drop 11).drop 9).drop 11).drop 10).drop 10).take 10).all id = true := by decide +kernel
private theorem step21 : (((((((((((((((((((((((checks signed063).drop 22).drop 12).drop 22).drop 23).drop 10).drop 8).drop 13).drop 8).drop 11).drop 10).drop 17).drop 18).drop 22).drop 14).drop 10).drop 11).drop 9).drop 11).drop 10).drop 10).drop 10).take 10).all id = true := by decide +kernel
private theorem step22 : (((((((((((((((((((((((checks signed063).drop 22).drop 12).drop 22).drop 23).drop 10).drop 8).drop 13).drop 8).drop 11).drop 10).drop 17).drop 18).drop 22).drop 14).drop 10).drop 11).drop 9).drop 11).drop 10).drop 10).drop 10).drop 10).all id = true := by decide +kernel

theorem signed063_ok : verified signed063 = true := by
  rw [verified,Bool.and_eq_true]
  exact ⟨phases, combineChecks 22 step0 (combineChecks 12 step1 (combineChecks 22 step2 (combineChecks 23 step3 (combineChecks 10 step4 (combineChecks 8 step5 (combineChecks 13 step6 (combineChecks 8 step7 (combineChecks 11 step8 (combineChecks 10 step9 (combineChecks 17 step10 (combineChecks 18 step11 (combineChecks 22 step12 (combineChecks 14 step13 (combineChecks 10 step14 (combineChecks 11 step15 (combineChecks 9 step16 (combineChecks 11 step17 (combineChecks 10 step18 (combineChecks 10 step19 (combineChecks 10 step20 (combineChecks 10 step21 (step22))))))))))))))))))))))⟩

end Stage7C.Signed
