import Stage7CClosure.SignedColumns0560
import Stage7CClosure.SignedColumns0561
import Stage7CClosure.SignedColumns0562
import Stage7CClosure.SignedGrid
import Stage7CClosure.RefinedBatch055

namespace Stage7C.Signed
open Dyad
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

def signed056 : RowPlan :=
  (refined055[1]'(by decide +kernel),
   ⟨[signed056Span0, signed056Span1, signed056Span2, signed056Span3, signed056Span4, signed056Span5, signed056Span6, signed056Span7, signed056Span8, signed056Span9, signed056Span10, signed056Span11, signed056Span12, signed056Span13, signed056Span14, signed056Span15, signed056Span16, signed056Span17, signed056Span18, signed056Span19, signed056Span20, signed056Span21, signed056Span22, signed056Span23, signed056Span24, signed056Span25, signed056Span26, signed056Span27, signed056Span28, signed056Span29, signed056Span30, signed056Span31], 0x1000000000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000d00000000000000000000000000000000000c00000000000000000000000000000000000b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000007000000000000000000000000000000000006000000000000000000000000000000000005000000000000000000000000000000000004000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [[(31552, 5576421153039206316791221008517040357017741, [(3, false), (18, false)]),
      (32832, 5576443749813626993097959815916747587653263, [(3, false), (18, false)]),
      (34112, 5576455712767707234462541994951682203140961, [(1, false), (6, false), (9, false), (13, false), (16, false), (21, false), (24, false), (28, false)])],
    [(75072, 5576660413499404860193157198508802168274364, [(3, false), (18, false)])],
    [(110912, 5576982086658656613432299891634475553989112, [(3, false), (18, false)])],
    [(116032, 5577016646583709885258256851028601595083357, [(3, false), (18, false)])],
    [(121152, 5577059181878992911342400420178882418124153, [(3, false), (18, false)])],
    [(123712, 5577093741806820043181515346110760687239168, [(0, false), (4, false), (5, false), (7, false), (8, false), (11, false), (12, false), (14, false), (15, false), (19, false), (20, false), (22, false), (23, false), (26, false), (27, false), (29, false), (31, false)]),
      (126272, 5577107034086838112146029290943283911559897, [(3, false), (18, false)])],
    [(128832, 5577128301734693226337192137929587892944896, [(3, false), (18, false)])],
    [(131392, 5577149569382640898225973701438162510380488, [(3, false), (18, false)])],
    [(167232, 5577366233546084292461273356041454184789251, [(3, false), (18, false)])],
    [(177472, 5577445987225700837170917686088493499940864, [(3, false), (18, false)])],
    [(238912, 5577683919037157404760220035483308776226816, [(3, false), (18, false)])],
    [(249152, 5577689235948922986931281623233341318081360, [(3, false), (18, false)])],
    [(251712, 5577693223632754284318518635922007995646783, [(3, false), (18, false)])],
    [(256832, 5577694552860731854954662383604904946039760, [(3, false), (18, false)]),
      (259392, 5577695882088721673701278980440270239030348, [(0, false), (4, false), (5, false), (7, false), (8, false), (11, false), (12, false), (14, false), (15, false), (19, false), (20, false), (22, false), (23, false), (26, false), (27, false), (30, false)])],
    [(269632, 5577697211316702669439720010611715499341443, [(3, false), (18, false)]),
      (279872, 5577701199000687845712274304781057634815054, [(3, false), (18, false)])],
    [(305472, 5577711832824651324609282494673083329564004, [(3, false), (18, false)]),
      (310592, 5577714491280642515567130425930060578986523, [(3, false), (18, false)]),
      (320832, 5577715820508637660711310195735606705282834, [(2, false), (10, false), (17, false), (25, false)]),
      (331072, 5577719808192624499177803105425134383182062, [(2, false), (10, false), (17, false), (25, false)]),
      (341312, 5577722466648615646139021260423750581098416, [(2, false), (9, false), (13, false), (17, true), (24, false), (28, false)]),
      (346432, 5577725125104607007833353528361355926938860, [(2, false), (10, false), (17, false), (25, false)]),
      (351552, 5577727783560598369690039802596189296382433, [(2, false), (10, false), (17, false), (25, false)]),
      (356672, 5577729112788593946706217659116604841792676, [(2, false), (10, false), (17, false), (25, false)]),
      (359232, 5577730442016589627685826156061624683326635, [(2, false), (10, false), (17, false), (25, false)]),
      (361792, 5577730442016589523765546539117101958700310, [(2, false), (10, false), (17, false), (25, false)]),
      (364352, 5577731771244585204765600778500342332940181, [(2, false), (10, false), (17, false), (25, false)]),
      (366912, 5577733100472580885777672164127222893053207, [(2, false), (10, false), (17, false), (25, false)]),
      (372032, 5577733100472580677990376777103626731305418, [(1, false), (6, false), (9, false), (13, false), (16, false), (21, false), (24, false), (28, false)]),
      (374592, 5577734429700576359023449356709190679328355, [(1, false), (6, false), (9, false), (13, false), (16, false), (21, false), (24, false), (28, false)]),
      (377152, 5577735758928572040067449578637603974020343, [(1, false), (6, false), (9, false), (13, false), (16, false), (21, false), (24, false), (28, false)]),
      (379712, 5577735758928571936388522249459103155533890, [(1, false), (6, false), (9, false), (13, false), (16, false), (21, false), (24, false), (28, false)]),
      (380992, 5577737088156567669655818339040634554262835, [(1, false), (6, false), (9, false), (13, false), (16, false), (21, false), (24, false), (28, false)]),
      (382272, 5577737088156567618007241524815105672647204, [(1, false), (6, false), (9, false), (13, false), (16, false), (21, false), (24, false), (28, false)])]]⟩)

private theorem phases : signed056.2.spans.all Span.check = true :=
  span_cons signed056Span0_ok (span_cons signed056Span1_ok (span_cons signed056Span2_ok (span_cons signed056Span3_ok (span_cons signed056Span4_ok (span_cons signed056Span5_ok (span_cons signed056Span6_ok (span_cons signed056Span7_ok (span_cons signed056Span8_ok (span_cons signed056Span9_ok (span_cons signed056Span10_ok (span_cons signed056Span11_ok (span_cons signed056Span12_ok (span_cons signed056Span13_ok (span_cons signed056Span14_ok (span_cons signed056Span15_ok (span_cons signed056Span16_ok (span_cons signed056Span17_ok (span_cons signed056Span18_ok (span_cons signed056Span19_ok (span_cons signed056Span20_ok (span_cons signed056Span21_ok (span_cons signed056Span22_ok (span_cons signed056Span23_ok (span_cons signed056Span24_ok (span_cons signed056Span25_ok (span_cons signed056Span26_ok (span_cons signed056Span27_ok (span_cons signed056Span28_ok (span_cons signed056Span29_ok (span_cons signed056Span30_ok (span_cons signed056Span31_ok (rfl))))))))))))))))))))))))))))))))

private theorem step0 : ((checks signed056).take 13).all id = true := by decide +kernel
private theorem step1 : (((checks signed056).drop 13).take 14).all id = true := by decide +kernel
private theorem step2 : ((((checks signed056).drop 13).drop 14).take 17).all id = true := by decide +kernel
private theorem step3 : (((((checks signed056).drop 13).drop 14).drop 17).take 8).all id = true := by decide +kernel
private theorem step4 : ((((((checks signed056).drop 13).drop 14).drop 17).drop 8).take 13).all id = true := by decide +kernel
private theorem step5 : (((((((checks signed056).drop 13).drop 14).drop 17).drop 8).drop 13).take 19).all id = true := by decide +kernel
private theorem step6 : ((((((((checks signed056).drop 13).drop 14).drop 17).drop 8).drop 13).drop 19).take 17).all id = true := by decide +kernel
private theorem step7 : (((((((((checks signed056).drop 13).drop 14).drop 17).drop 8).drop 13).drop 19).drop 17).take 10).all id = true := by decide +kernel
private theorem step8 : ((((((((((checks signed056).drop 13).drop 14).drop 17).drop 8).drop 13).drop 19).drop 17).drop 10).take 8).all id = true := by decide +kernel
private theorem step9 : (((((((((((checks signed056).drop 13).drop 14).drop 17).drop 8).drop 13).drop 19).drop 17).drop 10).drop 8).take 17).all id = true := by decide +kernel
private theorem step10 : ((((((((((((checks signed056).drop 13).drop 14).drop 17).drop 8).drop 13).drop 19).drop 17).drop 10).drop 8).drop 17).take 12).all id = true := by decide +kernel
private theorem step11 : (((((((((((((checks signed056).drop 13).drop 14).drop 17).drop 8).drop 13).drop 19).drop 17).drop 10).drop 8).drop 17).drop 12).take 11).all id = true := by decide +kernel
private theorem step12 : ((((((((((((((checks signed056).drop 13).drop 14).drop 17).drop 8).drop 13).drop 19).drop 17).drop 10).drop 8).drop 17).drop 12).drop 11).take 10).all id = true := by decide +kernel
private theorem step13 : (((((((((((((((checks signed056).drop 13).drop 14).drop 17).drop 8).drop 13).drop 19).drop 17).drop 10).drop 8).drop 17).drop 12).drop 11).drop 10).take 12).all id = true := by decide +kernel
private theorem step14 : ((((((((((((((((checks signed056).drop 13).drop 14).drop 17).drop 8).drop 13).drop 19).drop 17).drop 10).drop 8).drop 17).drop 12).drop 11).drop 10).drop 12).take 12).all id = true := by decide +kernel
private theorem step15 : (((((((((((((((((checks signed056).drop 13).drop 14).drop 17).drop 8).drop 13).drop 19).drop 17).drop 10).drop 8).drop 17).drop 12).drop 11).drop 10).drop 12).drop 12).take 12).all id = true := by decide +kernel
private theorem step16 : ((((((((((((((((((checks signed056).drop 13).drop 14).drop 17).drop 8).drop 13).drop 19).drop 17).drop 10).drop 8).drop 17).drop 12).drop 11).drop 10).drop 12).drop 12).drop 12).take 10).all id = true := by decide +kernel
private theorem step17 : (((((((((((((((((((checks signed056).drop 13).drop 14).drop 17).drop 8).drop 13).drop 19).drop 17).drop 10).drop 8).drop 17).drop 12).drop 11).drop 10).drop 12).drop 12).drop 12).drop 10).take 10).all id = true := by decide +kernel
private theorem step18 : ((((((((((((((((((((checks signed056).drop 13).drop 14).drop 17).drop 8).drop 13).drop 19).drop 17).drop 10).drop 8).drop 17).drop 12).drop 11).drop 10).drop 12).drop 12).drop 12).drop 10).drop 10).take 10).all id = true := by decide +kernel
private theorem step19 : (((((((((((((((((((((checks signed056).drop 13).drop 14).drop 17).drop 8).drop 13).drop 19).drop 17).drop 10).drop 8).drop 17).drop 12).drop 11).drop 10).drop 12).drop 12).drop 12).drop 10).drop 10).drop 10).take 10).all id = true := by decide +kernel
private theorem step20 : ((((((((((((((((((((((checks signed056).drop 13).drop 14).drop 17).drop 8).drop 13).drop 19).drop 17).drop 10).drop 8).drop 17).drop 12).drop 11).drop 10).drop 12).drop 12).drop 12).drop 10).drop 10).drop 10).drop 10).take 10).all id = true := by decide +kernel
private theorem step21 : ((((((((((((((((((((((checks signed056).drop 13).drop 14).drop 17).drop 8).drop 13).drop 19).drop 17).drop 10).drop 8).drop 17).drop 12).drop 11).drop 10).drop 12).drop 12).drop 12).drop 10).drop 10).drop 10).drop 10).drop 10).all id = true := by decide +kernel

theorem signed056_ok : verified signed056 = true := by
  rw [verified,Bool.and_eq_true]
  exact ⟨phases, combineChecks 13 step0 (combineChecks 14 step1 (combineChecks 17 step2 (combineChecks 8 step3 (combineChecks 13 step4 (combineChecks 19 step5 (combineChecks 17 step6 (combineChecks 10 step7 (combineChecks 8 step8 (combineChecks 17 step9 (combineChecks 12 step10 (combineChecks 11 step11 (combineChecks 10 step12 (combineChecks 12 step13 (combineChecks 12 step14 (combineChecks 12 step15 (combineChecks 10 step16 (combineChecks 10 step17 (combineChecks 10 step18 (combineChecks 10 step19 (combineChecks 10 step20 (step21)))))))))))))))))))))⟩

end Stage7C.Signed
