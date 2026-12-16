import Stage7CClosure.SignedColumns0380
import Stage7CClosure.SignedColumns0381
import Stage7CClosure.SignedGrid
import Stage7CClosure.RefinedBatch038

namespace Stage7C.Signed
open Dyad
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

def signed038 : RowPlan :=
  (refined038[0]'(by decide +kernel),
   ⟨[signed038Span0, signed038Span1, signed038Span2, signed038Span3, signed038Span4, signed038Span5, signed038Span6, signed038Span7, signed038Span8, signed038Span9, signed038Span10, signed038Span11, signed038Span12, signed038Span13, signed038Span14, signed038Span15, signed038Span16, signed038Span17, signed038Span18, signed038Span19, signed038Span20, signed038Span21, signed038Span22, signed038Span23], 0xb00000000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000006000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [[(552, 5575353782451413619016609890270578088476070, [(2, false), (12, false)])],
    [(300352, 5577705186684672835903355031096400800187770, [(2, false), (12, false)])],
    [(392512, 5577737088156567222576926330987832488569029, [(2, false), (12, false)])],
    [(402752, 5577739746612558752075988704204272928030720, [(2, false), (12, false)])],
    [(464192, 5577747721980533453284275382934801019734194, [(2, false), (12, false)])],
    [(474432, 5577757026576503947491518203720694989471809, [(1, false), (5, false), (11, false), (19, false)]),
      (484672, 5577759685032495517158524452845382358465041, [(1, false), (5, false), (11, false), (18, false), (22, false)]),
      (505152, 5577762343488487086777328015828696284970922, [(0, false), (3, false), (4, false), (7, false), (10, false), (15, false), (18, false), (22, false)]),
      (525632, 5577766331172474441368814381808029043102045, [(0, false), (3, false), (4, false), (7, false), (10, false), (15, false), (18, false), (22, false)]),
      (546112, 5577770318856461796097733677071288791728128, [(0, false), (3, false), (4, false), (7, false), (10, false), (15, false), (18, false), (22, false)])],
    [(587072, 5577774306540449152427670179194851309544415, [(1, false), (5, false), (11, false), (19, false)]),
      (607552, 5577782281908423860999975671997916409715341, [(1, false), (5, false), (10, false), (15, false), (18, false), (22, false)]),
      (628032, 5577784940364415430545784193791665678052478, [(0, false), (3, false), (4, false), (7, false), (10, false), (15, false), (18, false), (22, false)]),
      (648512, 5577788928048402785247587536492440700115415, [(0, false), (3, false), (4, false), (7, false), (10, false), (15, false), (18, false), (22, false)]),
      (668992, 5577791586504394355031182167309022415044345, [(0, false), (3, false), (4, false), (7, false), (10, false), (15, false), (18, false), (21, false), (23, false)]),
      (689472, 5577795574188381709700589325115663277135285, [(0, false), (3, false), (4, false), (7, false), (10, false), (14, false), (16, false), (17, false), (20, false), (21, false), (23, false)]),
      (709952, 5577798232644373279466578496472503391974030, [(0, false), (3, false), (4, false), (6, false), (8, false), (9, false), (13, false), (14, false), (16, false), (17, false), (20, false), (21, false), (23, false)])],
    [(1611072, 5577828804888276199480184986353490179653632, [(2, false), (11, false), (19, false)])],
    [(2225472, 5577830134116271984392368541345808549675008, [(1, false), (4, false), (7, false), (10, false), (15, false), (18, false), (21, false), (23, false)]),
      (2266432, 5577830134116271984392122584758159088986794, [(1, false), (5, false), (10, false), (15, false), (18, false), (22, false)]),
      (2348352, 5577830134116271984391630671582860167610368, [(1, false), (5, false), (10, false), (15, false), (18, false), (22, false)]),
      (2389312, 5577830134116271984391384714995210706922154, [(2, false), (12, false)]),
      (2430272, 5577830134116271984391138758407561246233941, [(2, false), (12, false)]),
      (2512192, 5577830134116271984390646845232262324857514, [(2, false), (12, false)]),
      (2676032, 5577830134116271984389663018881664482104661, [(2, false), (12, false)]),
      (2839872, 5577830134116271984388679192531066639351808, [(2, false), (12, false)])],
    [(3659072, 5577831463344267769302715492381288212463616, [(0, true), (3, true), (5, true), (12, false)]),
      (3822912, 5577831463344267769302715492381288212463616, [(2, true), (12, false)]),
      (4150592, 5577831463344267769302715492381288212463616, [(2, true), (12, false)])],
    [(4478272, 5577831463344267769302715492381288212463616, [(0, true), (3, true), (5, true), (12, false)]),
      (4805952, 5577831463344267769302715492381288212463616, [(2, true), (12, false)])]]⟩)

private theorem phases : signed038.2.spans.all Span.check = true :=
  span_cons signed038Span0_ok (span_cons signed038Span1_ok (span_cons signed038Span2_ok (span_cons signed038Span3_ok (span_cons signed038Span4_ok (span_cons signed038Span5_ok (span_cons signed038Span6_ok (span_cons signed038Span7_ok (span_cons signed038Span8_ok (span_cons signed038Span9_ok (span_cons signed038Span10_ok (span_cons signed038Span11_ok (span_cons signed038Span12_ok (span_cons signed038Span13_ok (span_cons signed038Span14_ok (span_cons signed038Span15_ok (span_cons signed038Span16_ok (span_cons signed038Span17_ok (span_cons signed038Span18_ok (span_cons signed038Span19_ok (span_cons signed038Span20_ok (span_cons signed038Span21_ok (span_cons signed038Span22_ok (span_cons signed038Span23_ok (rfl))))))))))))))))))))))))

private theorem step0 : ((checks signed038).take 17).all id = true := by decide +kernel
private theorem step1 : (((checks signed038).drop 17).take 16).all id = true := by decide +kernel
private theorem step2 : ((((checks signed038).drop 17).drop 16).take 10).all id = true := by decide +kernel
private theorem step3 : (((((checks signed038).drop 17).drop 16).drop 10).take 10).all id = true := by decide +kernel
private theorem step4 : ((((((checks signed038).drop 17).drop 16).drop 10).drop 10).take 10).all id = true := by decide +kernel
private theorem step5 : (((((((checks signed038).drop 17).drop 16).drop 10).drop 10).drop 10).take 11).all id = true := by decide +kernel
private theorem step6 : ((((((((checks signed038).drop 17).drop 16).drop 10).drop 10).drop 10).drop 11).take 12).all id = true := by decide +kernel
private theorem step7 : (((((((((checks signed038).drop 17).drop 16).drop 10).drop 10).drop 10).drop 11).drop 12).take 10).all id = true := by decide +kernel
private theorem step8 : ((((((((((checks signed038).drop 17).drop 16).drop 10).drop 10).drop 10).drop 11).drop 12).drop 10).take 10).all id = true := by decide +kernel
private theorem step9 : (((((((((((checks signed038).drop 17).drop 16).drop 10).drop 10).drop 10).drop 11).drop 12).drop 10).drop 10).take 10).all id = true := by decide +kernel
private theorem step10 : ((((((((((((checks signed038).drop 17).drop 16).drop 10).drop 10).drop 10).drop 11).drop 12).drop 10).drop 10).drop 10).take 8).all id = true := by decide +kernel
private theorem step11 : (((((((((((((checks signed038).drop 17).drop 16).drop 10).drop 10).drop 10).drop 11).drop 12).drop 10).drop 10).drop 10).drop 8).take 10).all id = true := by decide +kernel
private theorem step12 : ((((((((((((((checks signed038).drop 17).drop 16).drop 10).drop 10).drop 10).drop 11).drop 12).drop 10).drop 10).drop 10).drop 8).drop 10).take 11).all id = true := by decide +kernel
private theorem step13 : (((((((((((((((checks signed038).drop 17).drop 16).drop 10).drop 10).drop 10).drop 11).drop 12).drop 10).drop 10).drop 10).drop 8).drop 10).drop 11).take 11).all id = true := by decide +kernel
private theorem step14 : ((((((((((((((((checks signed038).drop 17).drop 16).drop 10).drop 10).drop 10).drop 11).drop 12).drop 10).drop 10).drop 10).drop 8).drop 10).drop 11).drop 11).take 10).all id = true := by decide +kernel
private theorem step15 : (((((((((((((((((checks signed038).drop 17).drop 16).drop 10).drop 10).drop 10).drop 11).drop 12).drop 10).drop 10).drop 10).drop 8).drop 10).drop 11).drop 11).drop 10).take 12).all id = true := by decide +kernel
private theorem step16 : ((((((((((((((((((checks signed038).drop 17).drop 16).drop 10).drop 10).drop 10).drop 11).drop 12).drop 10).drop 10).drop 10).drop 8).drop 10).drop 11).drop 11).drop 10).drop 12).take 15).all id = true := by decide +kernel
private theorem step17 : (((((((((((((((((((checks signed038).drop 17).drop 16).drop 10).drop 10).drop 10).drop 11).drop 12).drop 10).drop 10).drop 10).drop 8).drop 10).drop 11).drop 11).drop 10).drop 12).drop 15).take 11).all id = true := by decide +kernel
private theorem step18 : ((((((((((((((((((((checks signed038).drop 17).drop 16).drop 10).drop 10).drop 10).drop 11).drop 12).drop 10).drop 10).drop 10).drop 8).drop 10).drop 11).drop 11).drop 10).drop 12).drop 15).drop 11).take 11).all id = true := by decide +kernel
private theorem step19 : ((((((((((((((((((((checks signed038).drop 17).drop 16).drop 10).drop 10).drop 10).drop 11).drop 12).drop 10).drop 10).drop 10).drop 8).drop 10).drop 11).drop 11).drop 10).drop 12).drop 15).drop 11).drop 11).all id = true := by decide +kernel

theorem signed038_ok : verified signed038 = true := by
  rw [verified,Bool.and_eq_true]
  exact ⟨phases, combineChecks 17 step0 (combineChecks 16 step1 (combineChecks 10 step2 (combineChecks 10 step3 (combineChecks 10 step4 (combineChecks 11 step5 (combineChecks 12 step6 (combineChecks 10 step7 (combineChecks 10 step8 (combineChecks 10 step9 (combineChecks 8 step10 (combineChecks 10 step11 (combineChecks 11 step12 (combineChecks 11 step13 (combineChecks 10 step14 (combineChecks 12 step15 (combineChecks 15 step16 (combineChecks 11 step17 (combineChecks 11 step18 (step19)))))))))))))))))))⟩

end Stage7C.Signed
