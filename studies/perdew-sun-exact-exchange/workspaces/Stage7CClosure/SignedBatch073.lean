import Stage7CClosure.SignedColumns0730
import Stage7CClosure.SignedColumns0731
import Stage7CClosure.SignedColumns0732
import Stage7CClosure.SignedGrid
import Stage7CClosure.RefinedBatch070

namespace Stage7C.Signed
open Dyad
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

def signed073 : RowPlan :=
  (refined070[3]'(by decide +kernel),
   ⟨[signed073Span0, signed073Span1, signed073Span2, signed073Span3, signed073Span4, signed073Span5, signed073Span6, signed073Span7, signed073Span8, signed073Span9, signed073Span10, signed073Span11, signed073Span12, signed073Span13, signed073Span14, signed073Span15, signed073Span16, signed073Span17, signed073Span18, signed073Span19, signed073Span20, signed073Span21, signed073Span22, signed073Span23, signed073Span24, signed073Span25, signed073Span26], 0x1400000000000000000000000000000000001300000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000000001000000000000000000000000000000000000f00000000000000000000000000000000000e00000000000000000000000000000000000d00000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000009000000000000000000000000000000000008000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000005000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000002000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [[(472, 5575345808262952661409184010652448634326794, [(3, false)])],
    [(492, 5575349794902917938001225016669839051076380, [(3, false)])],
    [(497, 5575352453223623824076424405749081363985798, [(3, false)])],
    [(592, 5575359099363317282901690074327230470684672, [(2, false), (15, false)])],
    [(672, 5575360428937666144766449024714188272617953, [(3, false)])],
    [(832, 5575367078952516983241518191563851160657558, [(3, false)])],
    [(2112, 5575426914642731210195841862367413812528488, [(3, false)])],
    [(2752, 5575438876939194440217749457869353397518336, [(3, false)])],
    [(3392, 5575461474066238646902734378610495767290592, [(3, false)])],
    [(4032, 5575481412619318594018823574154507185025317, [(2, false), (15, false)])],
    [(7232, 5575597044380231694083084393615757099574864, [(3, false)])],
    [(8512, 5575668820024529194605648203934131864151223, [(3, false)])],
    [(13632, 5575878833879159660578846372231144560828678, [(2, false), (15, false)])],
    [(16192, 5576019728937384521999460575997164047436057, [(2, false), (15, false)])],
    [(18752, 5576159296938871162368933783094489626310672, [(1, false), (7, false), (14, false), (22, false)])],
    [(21312, 5576286902123514708370129939496636066530788, [(3, false)]),
      (23872, 5576350704636680761101842158399877640055561, [(2, false), (15, false)])],
    [(26432, 5576374630439471056839427497259165847477486, [(3, false)]),
      (27712, 5576397227204988516878931537702146699871830, [(3, false)]),
      (28352, 5576409190209850125759965291293553440614297, [(2, false), (15, false)]),
      (28992, 5576414507079674069327311802592065862357573, [(2, false), (15, false)])],
    [(36672, 5576466346420694951833257389717826333955688, [(3, false)]),
      (37952, 5576490272463817836751338302501155053414545, [(3, false)]),
      (38592, 5576502235486989848379453153565825120556420, [(2, false), (15, false)]),
      (38912, 5576507552385665539691991500844520728554683, [(2, false), (15, false)]),
      (39232, 5576510210830143574031955545928225152799546, [(2, false), (15, false)])],
    [(39872, 5576512869265057495123652104670840362756430, [(2, false), (15, false)]),
      (40512, 5576519515386667568154540453725158650813287, [(2, false), (15, false)]),
      (41152, 5576524832283842156073605238211893742553207, [(1, false), (7, false), (14, false), (22, false)]),
      (41472, 5576530149188429944513867780028264044174051, [(1, false), (7, false), (14, false), (21, false), (25, false)]),
      (41792, 5576534136865074722265373148338796282180254, [(0, false), (4, false), (5, false), (8, false), (9, false), (11, false), (12, false), (16, false), (17, false), (19, false), (20, false), (23, false), (24, false), (26, false)])],
    [(43072, 5576536795297571313543028656361575416374309, [(1, false), (7, false), (14, false), (21, false), (25, false)]),
      (43712, 5576547429114588906807771581365788151457784, [(1, false), (7, true), (13, false), (18, false), (21, false), (25, false)]),
      (44032, 5576554075251910370332696540533610225864536, [(1, true), (6, false), (10, false), (13, false), (18, false), (21, false), (25, false)]),
      (44192, 5576556733706843269333868790825401084121093, [(0, false), (4, false), (6, false), (10, false), (13, false), (18, false), (21, false), (25, false)]),
      (44352, 5576558062933799716374209639901774937662647, [(0, false), (4, false), (6, false), (10, false), (13, false), (18, false), (21, false), (25, true)])]]⟩)

private theorem phases : signed073.2.spans.all Span.check = true :=
  span_cons signed073Span0_ok (span_cons signed073Span1_ok (span_cons signed073Span2_ok (span_cons signed073Span3_ok (span_cons signed073Span4_ok (span_cons signed073Span5_ok (span_cons signed073Span6_ok (span_cons signed073Span7_ok (span_cons signed073Span8_ok (span_cons signed073Span9_ok (span_cons signed073Span10_ok (span_cons signed073Span11_ok (span_cons signed073Span12_ok (span_cons signed073Span13_ok (span_cons signed073Span14_ok (span_cons signed073Span15_ok (span_cons signed073Span16_ok (span_cons signed073Span17_ok (span_cons signed073Span18_ok (span_cons signed073Span19_ok (span_cons signed073Span20_ok (span_cons signed073Span21_ok (span_cons signed073Span22_ok (span_cons signed073Span23_ok (span_cons signed073Span24_ok (span_cons signed073Span25_ok (span_cons signed073Span26_ok (rfl)))))))))))))))))))))))))))

private theorem step0 : ((checks signed073).take 23).all id = true := by decide +kernel
private theorem step1 : (((checks signed073).drop 23).take 25).all id = true := by decide +kernel
private theorem step2 : ((((checks signed073).drop 23).drop 25).take 17).all id = true := by decide +kernel
private theorem step3 : (((((checks signed073).drop 23).drop 25).drop 17).take 19).all id = true := by decide +kernel
private theorem step4 : ((((((checks signed073).drop 23).drop 25).drop 17).drop 19).take 18).all id = true := by decide +kernel
private theorem step5 : (((((((checks signed073).drop 23).drop 25).drop 17).drop 19).drop 18).take 16).all id = true := by decide +kernel
private theorem step6 : ((((((((checks signed073).drop 23).drop 25).drop 17).drop 19).drop 18).drop 16).take 10).all id = true := by decide +kernel
private theorem step7 : (((((((((checks signed073).drop 23).drop 25).drop 17).drop 19).drop 18).drop 16).drop 10).take 10).all id = true := by decide +kernel
private theorem step8 : ((((((((((checks signed073).drop 23).drop 25).drop 17).drop 19).drop 18).drop 16).drop 10).drop 10).take 11).all id = true := by decide +kernel
private theorem step9 : (((((((((((checks signed073).drop 23).drop 25).drop 17).drop 19).drop 18).drop 16).drop 10).drop 10).drop 11).take 10).all id = true := by decide +kernel
private theorem step10 : ((((((((((((checks signed073).drop 23).drop 25).drop 17).drop 19).drop 18).drop 16).drop 10).drop 10).drop 11).drop 10).take 10).all id = true := by decide +kernel
private theorem step11 : (((((((((((((checks signed073).drop 23).drop 25).drop 17).drop 19).drop 18).drop 16).drop 10).drop 10).drop 11).drop 10).drop 10).take 10).all id = true := by decide +kernel
private theorem step12 : ((((((((((((((checks signed073).drop 23).drop 25).drop 17).drop 19).drop 18).drop 16).drop 10).drop 10).drop 11).drop 10).drop 10).drop 10).take 10).all id = true := by decide +kernel
private theorem step13 : ((((((((((((((checks signed073).drop 23).drop 25).drop 17).drop 19).drop 18).drop 16).drop 10).drop 10).drop 11).drop 10).drop 10).drop 10).drop 10).all id = true := by decide +kernel

theorem signed073_ok : verified signed073 = true := by
  rw [verified,Bool.and_eq_true]
  exact ⟨phases, combineChecks 23 step0 (combineChecks 25 step1 (combineChecks 17 step2 (combineChecks 19 step3 (combineChecks 18 step4 (combineChecks 16 step5 (combineChecks 10 step6 (combineChecks 10 step7 (combineChecks 11 step8 (combineChecks 10 step9 (combineChecks 10 step10 (combineChecks 10 step11 (combineChecks 10 step12 (step13)))))))))))))⟩

end Stage7C.Signed
