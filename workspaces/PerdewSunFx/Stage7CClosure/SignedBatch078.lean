import Stage7CClosure.SignedColumns0780
import Stage7CClosure.SignedColumns0781
import Stage7CClosure.SignedGrid
import Stage7CClosure.RefinedBatch076

namespace Stage7C.Signed
open Dyad
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

def signed078 : RowPlan :=
  (refined076[2]'(by decide +kernel),
   ⟨[signed078Span0, signed078Span1, signed078Span2, signed078Span3, signed078Span4, signed078Span5, signed078Span6, signed078Span7, signed078Span8, signed078Span9, signed078Span10, signed078Span11, signed078Span12, signed078Span13, signed078Span14, signed078Span15, signed078Span16, signed078Span17, signed078Span18, signed078Span19], 0x1300000000000000000000000000000000001200000000000000000000000000000000001100000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d00000000000000000000000000000000000c00000000000000000000000000000000000b00000000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000008000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000005000000000000000000000000000000000004000000000000000000000000000000000003000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, [[(80, 5575186581755038289701816860736312345630233, [(2, false), (9, false)])],
    [(352, 5575325889610047563724372594445069096787924, [(2, false), (9, false)])],
    [(432, 5575336507333719715298959311340219459610631, [(2, false), (9, false)])],
    [(472, 5575345808262952661409184010652448634326794, [(2, false), (9, false)])],
    [(492, 5575349794902917938001225016669839051076380, [(2, false), (9, false)])],
    [(502, 5575352453223604721359629511085566302481167, [(2, false), (9, false)])],
    [(592, 5575359099363317282901690074327230470684672, [(1, false), (5, false), (8, false), (15, false)])],
    [(672, 5575360428937666144766449024714188272617953, [(2, false), (9, false)])],
    [(832, 5575367078952516983241518191563851160657558, [(2, false), (9, false)])],
    [(2112, 5575426914642731210195841862367413812528488, [(2, false), (9, false)])],
    [(2752, 5575438876939194440217749457869353397518336, [(2, false), (9, false)])],
    [(3072, 5575461474066238646902734378610495767290592, [(2, false), (9, false)]),
      (3392, 5575472107945874313589586228359921299095552, [(2, false), (9, false)])],
    [(3552, 5575481412619318594018823574154507185025317, [(1, false), (5, false), (8, false), (14, false), (18, false)]),
      (3712, 5575488058809138736328439007968403959800165, [(2, false), (9, false)]),
      (4032, 5575492046540243944626787713483366144507789, [(2, false), (9, false)])],
    [(7232, 5575597044380231694083084393615757099574864, [(2, false), (9, false)])],
    [(8512, 5575668820024529194605648203934131864151223, [(2, false), (9, false)])],
    [(12352, 5575878834562912973916572034402516264334988, [(2, false), (9, false)]),
      (12992, 5575947954241235430236453488903831135453420, [(2, false), (9, false)]),
      (13632, 5575987830574814023680424484410087549083910, [(1, false), (5, false), (8, false), (15, false)])],
    [(14912, 5576019730313614707512435632563612341545776, [(2, false), (9, false)]),
      (16192, 5576088848793165337624851573964298625354009, [(1, false), (5, false), (8, false), (15, false)])],
    [(17472, 5576159297338788970027886802007332616354739, [(2, false), (9, false)]),
      (17792, 5576228417092218858611755717182215677629855, [(2, false), (9, false)]),
      (18112, 5576252343094550600267399630996327760130297, [(2, false), (9, false)]),
      (18432, 5576265635276357702741743863254839101482338, [(1, false), (5, false), (8, false), (15, false)]),
      (18752, 5576276269002500234965749318115794296633360, [(0, false), (3, false), (4, false), (6, false), (7, true), (10, false), (12, false), (13, false), (16, false), (17, false), (19, false)])],
    [(20032, 5576286902415337962458584828020519163849199, [(2, false), (9, false)]),
      (21312, 5576322791279400901098698342287263635834340, [(2, false), (9, false)]),
      (21952, 5576350704923297498846241706125866520423317, [(2, false), (9, false)]),
      (22592, 5576357350939391520818524786807630503714216, [(2, false), (9, false)]),
      (23232, 5576362667776666430617552684266028301756033, [(2, false), (8, false), (15, false)]),
      (23872, 5576367984600625965008189907891661284535049, [(1, false), (5, false), (7, false), (11, false), (14, false), (18, false)])]]⟩)

private theorem phases : signed078.2.spans.all Span.check = true :=
  span_cons signed078Span0_ok (span_cons signed078Span1_ok (span_cons signed078Span2_ok (span_cons signed078Span3_ok (span_cons signed078Span4_ok (span_cons signed078Span5_ok (span_cons signed078Span6_ok (span_cons signed078Span7_ok (span_cons signed078Span8_ok (span_cons signed078Span9_ok (span_cons signed078Span10_ok (span_cons signed078Span11_ok (span_cons signed078Span12_ok (span_cons signed078Span13_ok (span_cons signed078Span14_ok (span_cons signed078Span15_ok (span_cons signed078Span16_ok (span_cons signed078Span17_ok (span_cons signed078Span18_ok (span_cons signed078Span19_ok (rfl))))))))))))))))))))

private theorem step0 : ((checks signed078).take 17).all id = true := by decide +kernel
private theorem step1 : (((checks signed078).drop 17).take 17).all id = true := by decide +kernel
private theorem step2 : ((((checks signed078).drop 17).drop 17).take 19).all id = true := by decide +kernel
private theorem step3 : (((((checks signed078).drop 17).drop 17).drop 19).take 16).all id = true := by decide +kernel
private theorem step4 : ((((((checks signed078).drop 17).drop 17).drop 19).drop 16).take 15).all id = true := by decide +kernel
private theorem step5 : (((((((checks signed078).drop 17).drop 17).drop 19).drop 16).drop 15).take 17).all id = true := by decide +kernel
private theorem step6 : ((((((((checks signed078).drop 17).drop 17).drop 19).drop 16).drop 15).drop 17).take 13).all id = true := by decide +kernel
private theorem step7 : (((((((((checks signed078).drop 17).drop 17).drop 19).drop 16).drop 15).drop 17).drop 13).take 15).all id = true := by decide +kernel
private theorem step8 : ((((((((((checks signed078).drop 17).drop 17).drop 19).drop 16).drop 15).drop 17).drop 13).drop 15).take 12).all id = true := by decide +kernel
private theorem step9 : (((((((((((checks signed078).drop 17).drop 17).drop 19).drop 16).drop 15).drop 17).drop 13).drop 15).drop 12).take 11).all id = true := by decide +kernel
private theorem step10 : ((((((((((((checks signed078).drop 17).drop 17).drop 19).drop 16).drop 15).drop 17).drop 13).drop 15).drop 12).drop 11).take 15).all id = true := by decide +kernel
private theorem step11 : (((((((((((((checks signed078).drop 17).drop 17).drop 19).drop 16).drop 15).drop 17).drop 13).drop 15).drop 12).drop 11).drop 15).take 10).all id = true := by decide +kernel
private theorem step12 : (((((((((((((checks signed078).drop 17).drop 17).drop 19).drop 16).drop 15).drop 17).drop 13).drop 15).drop 12).drop 11).drop 15).drop 10).all id = true := by decide +kernel

theorem signed078_ok : verified signed078 = true := by
  rw [verified,Bool.and_eq_true]
  exact ⟨phases, combineChecks 17 step0 (combineChecks 17 step1 (combineChecks 19 step2 (combineChecks 16 step3 (combineChecks 15 step4 (combineChecks 17 step5 (combineChecks 13 step6 (combineChecks 15 step7 (combineChecks 12 step8 (combineChecks 11 step9 (combineChecks 15 step10 (combineChecks 10 step11 (step12))))))))))))⟩

end Stage7C.Signed
