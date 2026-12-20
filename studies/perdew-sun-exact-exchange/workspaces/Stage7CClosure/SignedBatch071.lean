import Stage7CClosure.SignedColumns0710
import Stage7CClosure.SignedColumns0711
import Stage7CClosure.SignedColumns0712
import Stage7CClosure.SignedGrid
import Stage7CClosure.RefinedBatch070

namespace Stage7C.Signed
open Dyad
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

def signed071 : RowPlan :=
  (refined070[1]'(by decide +kernel),
   ⟨[signed071Span0, signed071Span1, signed071Span2, signed071Span3, signed071Span4, signed071Span5, signed071Span6, signed071Span7, signed071Span8, signed071Span9, signed071Span10, signed071Span11, signed071Span12, signed071Span13, signed071Span14, signed071Span15, signed071Span16, signed071Span17, signed071Span18, signed071Span19, signed071Span20, signed071Span21, signed071Span22, signed071Span23, signed071Span24, signed071Span25, signed071Span26, signed071Span27, signed071Span28, signed071Span29, signed071Span30, signed071Span31, signed071Span32, signed071Span33, signed071Span34, signed071Span35], 0x1700000000000000000000000000000000001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001500000000000000000000000000000000001400000000000000000000000000000000001300000000000000000000000000000000001200000000000000000000000000000000001100000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000f00000000000000000000000000000000000e00000000000000000000000000000000000d00000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000b00000000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000008000000000000000000000000000000000007000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000004000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [[(492, 5575349794902917938001225016669839051076380, [(3, false), (18, false)])],
    [(497, 5575352453223623824076424405749081363985798, [(3, false), (18, false)])],
    [(592, 5575359099363317282901690074327230470684672, [(3, false), (18, false)])],
    [(672, 5575360428937666144766449024714188272617953, [(3, false), (18, false)])],
    [(832, 5575367078952516983241518191563851160657558, [(3, false), (18, false)])],
    [(2112, 5575426914642731210195841862367413812528488, [(3, false), (18, false)])],
    [(2752, 5575438876939194440217749457869353397518336, [(3, false), (18, false)])],
    [(3392, 5575461474066238646902734378610495767290592, [(3, false), (18, false)])],
    [(4032, 5575481412619318594018823574154507185025317, [(3, false), (18, false)])],
    [(7232, 5575597044380231694083084393615757099574864, [(3, false), (18, false)])],
    [(8512, 5575668820024529194605648203934131864151223, [(3, false), (18, false)])],
    [(13632, 5575878833879159660578846372231144560828678, [(3, false), (18, false)])],
    [(16192, 5576019728937384521999460575997164047436057, [(3, false), (18, false)])],
    [(17472, 5576159297338788970027886802007332616354739, [(3, false), (18, false)]),
      (18112, 5576228416990626471781687362469242713927929, [(3, false), (18, false)]),
      (18752, 5576265635178533955638766087659312053876752, [(3, false), (18, false)])],
    [(21312, 5576286902123514708370129939496636066530788, [(3, false), (18, false)]),
      (23872, 5576350704636680761101842158399877640055561, [(3, false), (18, false)])],
    [(26432, 5576374630439471056839427497259165847477486, [(3, false), (18, false)]),
      (27712, 5576397227204988516878931537702146699871830, [(3, false), (18, false)]),
      (28992, 5576409190167690929663820187363824740979269, [(3, false), (18, false)])],
    [(36672, 5576466346420694951833257389717826333955688, [(3, false), (18, false)]),
      (37952, 5576490272463817836751338302501155053414545, [(3, false), (18, false)]),
      (39232, 5576502235462168864536718123085863470732090, [(3, false), (18, false)])],
    [(40512, 5576512869246688643575175934689857249090407, [(3, false), (18, false)]),
      (41152, 5576524832283842156073605238211893742553207, [(3, false), (18, false)]),
      (41792, 5576530149181087367517754436917615441146526, [(1, false), (6, false), (9, false), (13, false), (16, false), (21, false), (24, false), (31, false)])],
    [(42432, 5576536795307086472349500247575892807151490, [(3, false), (18, false)]),
      (43072, 5576542112209554453206520271589816537752613, [(3, false), (18, true)]),
      (44352, 5576547429109833437047226409445292694906039, [(1, false), (6, false), (9, false), (13, false), (16, false), (21, false), (24, false), (31, false)])],
    [(45632, 5576559392156866697086604993363009347329625, [(0, false), (4, false), (5, false), (7, false), (8, false), (11, false), (12, false), (14, false), (15, false), (19, false), (20, false), (22, false), (23, false), (27, false), (30, false), (34, false)]),
      (46912, 5576571355208380785367271021198801427759104, [(0, false), (4, false), (5, false), (7, false), (8, false), (11, false), (12, false), (14, false), (15, false), (19, false), (20, false), (22, false), (23, false), (27, true), (29, false), (32, false), (33, false), (35, false)]),
      (49472, 5576578001352315529248111769777373782200625, [(1, false), (6, false), (9, false), (13, false), (16, false), (21, false), (24, false), (31, false)]),
      (52032, 5576589964424424932436781960569241675958182, [(3, false), (18, false)]),
      (54592, 5576600598248814030476844203577116578729061, [(3, false), (18, false)])],
    [(57152, 5576612561296781361207299875874985486733312, [(1, false), (6, false), (9, false), (13, false), (16, false), (21, false), (24, false), (31, false)]),
      (59712, 5576624524348568870265487145533344252428288, [(1, false), (6, false), (9, false), (13, false), (16, false), (21, false), (24, false), (31, false)]),
      (62272, 5576636487400272096250975969451416070651904, [(1, false), (6, false), (9, false), (13, false), (16, false), (21, false), (24, false), (31, false)]),
      (64832, 5576647121222356536110643235312380752098727, [(1, false), (6, false), (8, false), (11, false), (12, false), (14, false), (15, false), (19, false), (20, false), (22, false), (23, false), (27, false), (30, false), (34, false)])],
    [(188352, 5577606823813612724280514692725195033016581, [(2, true), (9, true), (13, true), (16, true), (20, true), (22, true), (23, true), (27, true), (29, true), (32, true), (33, true), (35, true)]),
      (188672, 5577609482269577247866080690764237781336064, [(2, true), (9, true), (13, true), (15, true), (19, true), (20, true), (22, true), (23, true), (26, true), (28, true), (29, true), (32, true), (33, true), (35, true)]),
      (188992, 5577612140725578894602589037215832675190713, [(2, true), (9, true), (13, true), (16, true), (20, true), (22, true), (23, true), (27, true), (29, true), (32, true), (33, true), (35, true)]),
      (190272, 5577613469953842740703198547061086457782185, [(2, false), (10, true), (16, false), (21, true), (24, true), (30, true), (34, true)]),
      (192832, 5577626762235289706218718035270488509832582, [(3, false), (18, false)]),
      (197952, 5577644042201705107562868908331274260585929, [(3, false), (18, false)])],
    [(203072, 5577669297534677078319596267829456163316974, [(3, false), (18, false)]),
      (208192, 5577671955987443356360338714170577447611218, [(3, true), (17, false), (25, true)]),
      (210752, 5577674614443028583503686141021167701458944, [(2, false), (10, false), (17, true), (24, true), (31, true)]),
      (213312, 5577675943671504933494212688971895156044972, [(3, false), (17, false), (25, false)]),
      (218432, 5577677272900766946088350933518995595771050, [(3, false), (18, false)])]]⟩)

private theorem phases : signed071.2.spans.all Span.check = true :=
  span_cons signed071Span0_ok (span_cons signed071Span1_ok (span_cons signed071Span2_ok (span_cons signed071Span3_ok (span_cons signed071Span4_ok (span_cons signed071Span5_ok (span_cons signed071Span6_ok (span_cons signed071Span7_ok (span_cons signed071Span8_ok (span_cons signed071Span9_ok (span_cons signed071Span10_ok (span_cons signed071Span11_ok (span_cons signed071Span12_ok (span_cons signed071Span13_ok (span_cons signed071Span14_ok (span_cons signed071Span15_ok (span_cons signed071Span16_ok (span_cons signed071Span17_ok (span_cons signed071Span18_ok (span_cons signed071Span19_ok (span_cons signed071Span20_ok (span_cons signed071Span21_ok (span_cons signed071Span22_ok (span_cons signed071Span23_ok (span_cons signed071Span24_ok (span_cons signed071Span25_ok (span_cons signed071Span26_ok (span_cons signed071Span27_ok (span_cons signed071Span28_ok (span_cons signed071Span29_ok (span_cons signed071Span30_ok (span_cons signed071Span31_ok (span_cons signed071Span32_ok (span_cons signed071Span33_ok (span_cons signed071Span34_ok (span_cons signed071Span35_ok (rfl))))))))))))))))))))))))))))))))))))

private theorem step0 : ((checks signed071).take 17).all id = true := by decide +kernel
private theorem step1 : (((checks signed071).drop 17).take 19).all id = true := by decide +kernel
private theorem step2 : ((((checks signed071).drop 17).drop 19).take 17).all id = true := by decide +kernel
private theorem step3 : (((((checks signed071).drop 17).drop 19).drop 17).take 18).all id = true := by decide +kernel
private theorem step4 : ((((((checks signed071).drop 17).drop 19).drop 17).drop 18).take 17).all id = true := by decide +kernel
private theorem step5 : (((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).take 15).all id = true := by decide +kernel
private theorem step6 : ((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).take 16).all id = true := by decide +kernel
private theorem step7 : (((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).take 10).all id = true := by decide +kernel
private theorem step8 : ((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).take 14).all id = true := by decide +kernel
private theorem step9 : (((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).drop 14).take 11).all id = true := by decide +kernel
private theorem step10 : ((((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).drop 14).drop 11).take 8).all id = true := by decide +kernel
private theorem step11 : (((((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).drop 14).drop 11).drop 8).take 10).all id = true := by decide +kernel
private theorem step12 : ((((((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).drop 14).drop 11).drop 8).drop 10).take 8).all id = true := by decide +kernel
private theorem step13 : (((((((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).drop 14).drop 11).drop 8).drop 10).drop 8).take 8).all id = true := by decide +kernel
private theorem step14 : ((((((((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).drop 14).drop 11).drop 8).drop 10).drop 8).drop 8).take 10).all id = true := by decide +kernel
private theorem step15 : (((((((((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).drop 14).drop 11).drop 8).drop 10).drop 8).drop 8).drop 10).take 15).all id = true := by decide +kernel
private theorem step16 : ((((((((((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).drop 14).drop 11).drop 8).drop 10).drop 8).drop 8).drop 10).drop 15).take 10).all id = true := by decide +kernel
private theorem step17 : (((((((((((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).drop 14).drop 11).drop 8).drop 10).drop 8).drop 8).drop 10).drop 15).drop 10).take 10).all id = true := by decide +kernel
private theorem step18 : ((((((((((((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).drop 14).drop 11).drop 8).drop 10).drop 8).drop 8).drop 10).drop 15).drop 10).drop 10).take 10).all id = true := by decide +kernel
private theorem step19 : (((((((((((((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).drop 14).drop 11).drop 8).drop 10).drop 8).drop 8).drop 10).drop 15).drop 10).drop 10).drop 10).take 8).all id = true := by decide +kernel
private theorem step20 : ((((((((((((((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).drop 14).drop 11).drop 8).drop 10).drop 8).drop 8).drop 10).drop 15).drop 10).drop 10).drop 10).drop 8).take 9).all id = true := by decide +kernel
private theorem step21 : (((((((((((((((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).drop 14).drop 11).drop 8).drop 10).drop 8).drop 8).drop 10).drop 15).drop 10).drop 10).drop 10).drop 8).drop 9).take 6).all id = true := by decide +kernel
private theorem step22 : ((((((((((((((((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).drop 14).drop 11).drop 8).drop 10).drop 8).drop 8).drop 10).drop 15).drop 10).drop 10).drop 10).drop 8).drop 9).drop 6).take 8).all id = true := by decide +kernel
private theorem step23 : (((((((((((((((((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).drop 14).drop 11).drop 8).drop 10).drop 8).drop 8).drop 10).drop 15).drop 10).drop 10).drop 10).drop 8).drop 9).drop 6).drop 8).take 6).all id = true := by decide +kernel
private theorem step24 : ((((((((((((((((((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).drop 14).drop 11).drop 8).drop 10).drop 8).drop 8).drop 10).drop 15).drop 10).drop 10).drop 10).drop 8).drop 9).drop 6).drop 8).drop 6).take 8).all id = true := by decide +kernel
private theorem step25 : (((((((((((((((((((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).drop 14).drop 11).drop 8).drop 10).drop 8).drop 8).drop 10).drop 15).drop 10).drop 10).drop 10).drop 8).drop 9).drop 6).drop 8).drop 6).drop 8).take 6).all id = true := by decide +kernel
private theorem step26 : ((((((((((((((((((((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).drop 14).drop 11).drop 8).drop 10).drop 8).drop 8).drop 10).drop 15).drop 10).drop 10).drop 10).drop 8).drop 9).drop 6).drop 8).drop 6).drop 8).drop 6).take 8).all id = true := by decide +kernel
private theorem step27 : (((((((((((((((((((((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).drop 14).drop 11).drop 8).drop 10).drop 8).drop 8).drop 10).drop 15).drop 10).drop 10).drop 10).drop 8).drop 9).drop 6).drop 8).drop 6).drop 8).drop 6).drop 8).take 8).all id = true := by decide +kernel
private theorem step28 : ((((((((((((((((((((((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).drop 14).drop 11).drop 8).drop 10).drop 8).drop 8).drop 10).drop 15).drop 10).drop 10).drop 10).drop 8).drop 9).drop 6).drop 8).drop 6).drop 8).drop 6).drop 8).drop 8).take 14).all id = true := by decide +kernel
private theorem step29 : (((((((((((((((((((((((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).drop 14).drop 11).drop 8).drop 10).drop 8).drop 8).drop 10).drop 15).drop 10).drop 10).drop 10).drop 8).drop 9).drop 6).drop 8).drop 6).drop 8).drop 6).drop 8).drop 8).drop 14).take 8).all id = true := by decide +kernel
private theorem step30 : (((((((((((((((((((((((((((((((checks signed071).drop 17).drop 19).drop 17).drop 18).drop 17).drop 15).drop 16).drop 10).drop 14).drop 11).drop 8).drop 10).drop 8).drop 8).drop 10).drop 15).drop 10).drop 10).drop 10).drop 8).drop 9).drop 6).drop 8).drop 6).drop 8).drop 6).drop 8).drop 8).drop 14).drop 8).all id = true := by decide +kernel

theorem signed071_ok : verified signed071 = true := by
  rw [verified,Bool.and_eq_true]
  exact ⟨phases, combineChecks 17 step0 (combineChecks 19 step1 (combineChecks 17 step2 (combineChecks 18 step3 (combineChecks 17 step4 (combineChecks 15 step5 (combineChecks 16 step6 (combineChecks 10 step7 (combineChecks 14 step8 (combineChecks 11 step9 (combineChecks 8 step10 (combineChecks 10 step11 (combineChecks 8 step12 (combineChecks 8 step13 (combineChecks 10 step14 (combineChecks 15 step15 (combineChecks 10 step16 (combineChecks 10 step17 (combineChecks 10 step18 (combineChecks 8 step19 (combineChecks 9 step20 (combineChecks 6 step21 (combineChecks 8 step22 (combineChecks 6 step23 (combineChecks 8 step24 (combineChecks 6 step25 (combineChecks 8 step26 (combineChecks 8 step27 (combineChecks 14 step28 (combineChecks 8 step29 (step30))))))))))))))))))))))))))))))⟩

end Stage7C.Signed
