import Stage7CClosure.SignedColumns0790
import Stage7CClosure.SignedColumns0791
import Stage7CClosure.SignedColumns0792
import Stage7CClosure.SignedGrid
import Stage7CClosure.RefinedBatch076

namespace Stage7C.Signed
open Dyad
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

def signed079 : RowPlan :=
  (refined076[3]'(by decide +kernel),
   ⟨[signed079Span0, signed079Span1, signed079Span2, signed079Span3, signed079Span4, signed079Span5, signed079Span6, signed079Span7, signed079Span8, signed079Span9, signed079Span10, signed079Span11, signed079Span12, signed079Span13, signed079Span14, signed079Span15, signed079Span16, signed079Span17, signed079Span18, signed079Span19, signed079Span20, signed079Span21, signed079Span22, signed079Span23, signed079Span24, signed079Span25], 0x1100000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d00000000000000000000000000000000000c00000000000000000000000000000000000b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000009000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000006000000000000000000000000000000000005000000000000000000000000000000000004000000000000000000000000000000000003000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, [[(80, 5575186581755038289701816860736312345630233, [(2, false), (10, false)])],
    [(272, 5575313960569682713054598524408149922027245, [(2, false), (10, false)])],
    [(352, 5575325889610047563724372594445069096787924, [(2, false), (10, false)])],
    [(432, 5575336507333719715298959311340219459610631, [(2, false), (10, false)])],
    [(472, 5575345808262952661409184010652448634326794, [(2, false), (10, false)])],
    [(492, 5575349794902917938001225016669839051076380, [(1, false), (5, false), (9, false), (17, false)])],
    [(502, 5575352453223604721359629511085566302481167, [(1, false), (5, false), (9, false), (17, false)])],
    [(592, 5575359099363317282901690074327230470684672, [(0, false), (3, false), (4, false), (6, false), (8, false), (12, false), (14, false), (15, false), (18, false), (20, false), (24, false)])],
    [(672, 5575360428937666144766449024714188272617953, [(2, false), (10, false)])],
    [(832, 5575367078952516983241518191563851160657558, [(1, false), (5, false), (9, false), (16, false), (21, false)])],
    [(2112, 5575426914642731210195841862367413812528488, [(2, false), (10, false)])],
    [(2752, 5575438876939194440217749457869353397518336, [(2, false), (10, false)])],
    [(2832, 5575461474066238646902734378610495767290592, [(0, false), (3, false), (4, false), (6, false), (7, false), (11, false), (12, false), (14, false), (15, false), (18, false), (19, false), (22, false), (23, false), (25, false)]),
      (2912, 5575464132567019172465377935496303323392228, [(1, false), (5, false), (9, false), (16, false), (21, false)]),
      (3072, 5575468120272263216464954971542576177377734, [(2, false), (9, false), (17, false)]),
      (3392, 5575472107945874313589586228359921299095552, [(1, false), (5, false), (9, false), (16, false), (21, false)])],
    [(6592, 5575597047992219309215578988609946101057104, [(2, false), (10, false)]),
      (7232, 5575630275080126316979906988792264108189264, [(2, false), (9, false), (16, false), (21, false)])],
    [(8512, 5575668820024529194605648203934131864151223, [(2, false), (10, false)])],
    [(11712, 5575878834711951005948887279827472120312114, [(2, false), (10, false)]),
      (12352, 5575912065262807596813394629579023272949388, [(2, false), (10, false)]),
      (12992, 5575947954241235430236453488903831135453420, [(2, false), (10, true)]),
      (13312, 5575987830876715261737401693895940318368342, [(2, false), (9, false), (17, false)]),
      (13472, 5576003781473680313873248193683686575725271, [(2, false), (9, false), (16, false), (21, false)]),
      (13552, 5576011756762961179865203301225522866304781, [(1, false), (5, false), (9, true), (16, false), (21, true)]),
      (13592, 5576015744405431690823705975889933262591566, [(1, false), (5, false), (8, false), (13, false), (16, true), (20, false), (24, false)]),
      (13632, 5576017073590721291829628368165413716664582, [(1, false), (5, true), (8, false), (12, false), (14, false), (15, false), (18, true), (19, false), (22, false), (23, false), (25, true)])],
    [(14912, 5576019730313614707512435632563612341545776, [(2, false), (10, false)]),
      (15552, 5576088849348278700839977785370019900242921, [(2, false), (10, false)]),
      (15872, 5576127396647316381810111585381191696196455, [(2, false), (9, false), (17, false)]),
      (16192, 5576143347140992519175640630053770119481625, [(1, false), (5, false), (8, false), (13, false), (15, false), (18, false), (20, false), (23, false), (25, false)])]]⟩)

private theorem phases : signed079.2.spans.all Span.check = true :=
  span_cons signed079Span0_ok (span_cons signed079Span1_ok (span_cons signed079Span2_ok (span_cons signed079Span3_ok (span_cons signed079Span4_ok (span_cons signed079Span5_ok (span_cons signed079Span6_ok (span_cons signed079Span7_ok (span_cons signed079Span8_ok (span_cons signed079Span9_ok (span_cons signed079Span10_ok (span_cons signed079Span11_ok (span_cons signed079Span12_ok (span_cons signed079Span13_ok (span_cons signed079Span14_ok (span_cons signed079Span15_ok (span_cons signed079Span16_ok (span_cons signed079Span17_ok (span_cons signed079Span18_ok (span_cons signed079Span19_ok (span_cons signed079Span20_ok (span_cons signed079Span21_ok (span_cons signed079Span22_ok (span_cons signed079Span23_ok (span_cons signed079Span24_ok (span_cons signed079Span25_ok (rfl))))))))))))))))))))))))))

private theorem step0 : ((checks signed079).take 17).all id = true := by decide +kernel
private theorem step1 : (((checks signed079).drop 17).take 17).all id = true := by decide +kernel
private theorem step2 : ((((checks signed079).drop 17).drop 17).take 11).all id = true := by decide +kernel
private theorem step3 : (((((checks signed079).drop 17).drop 17).drop 11).take 11).all id = true := by decide +kernel
private theorem step4 : ((((((checks signed079).drop 17).drop 17).drop 11).drop 11).take 17).all id = true := by decide +kernel
private theorem step5 : (((((((checks signed079).drop 17).drop 17).drop 11).drop 11).drop 17).take 11).all id = true := by decide +kernel
private theorem step6 : ((((((((checks signed079).drop 17).drop 17).drop 11).drop 11).drop 17).drop 11).take 10).all id = true := by decide +kernel
private theorem step7 : (((((((((checks signed079).drop 17).drop 17).drop 11).drop 11).drop 17).drop 11).drop 10).take 12).all id = true := by decide +kernel
private theorem step8 : ((((((((((checks signed079).drop 17).drop 17).drop 11).drop 11).drop 17).drop 11).drop 10).drop 12).take 13).all id = true := by decide +kernel
private theorem step9 : (((((((((((checks signed079).drop 17).drop 17).drop 11).drop 11).drop 17).drop 11).drop 10).drop 12).drop 13).take 16).all id = true := by decide +kernel
private theorem step10 : ((((((((((((checks signed079).drop 17).drop 17).drop 11).drop 11).drop 17).drop 11).drop 10).drop 12).drop 13).drop 16).take 13).all id = true := by decide +kernel
private theorem step11 : (((((((((((((checks signed079).drop 17).drop 17).drop 11).drop 11).drop 17).drop 11).drop 10).drop 12).drop 13).drop 16).drop 13).take 9).all id = true := by decide +kernel
private theorem step12 : ((((((((((((((checks signed079).drop 17).drop 17).drop 11).drop 11).drop 17).drop 11).drop 10).drop 12).drop 13).drop 16).drop 13).drop 9).take 11).all id = true := by decide +kernel
private theorem step13 : (((((((((((((((checks signed079).drop 17).drop 17).drop 11).drop 11).drop 17).drop 11).drop 10).drop 12).drop 13).drop 16).drop 13).drop 9).drop 11).take 7).all id = true := by decide +kernel
private theorem step14 : ((((((((((((((((checks signed079).drop 17).drop 17).drop 11).drop 11).drop 17).drop 11).drop 10).drop 12).drop 13).drop 16).drop 13).drop 9).drop 11).drop 7).take 12).all id = true := by decide +kernel
private theorem step15 : (((((((((((((((((checks signed079).drop 17).drop 17).drop 11).drop 11).drop 17).drop 11).drop 10).drop 12).drop 13).drop 16).drop 13).drop 9).drop 11).drop 7).drop 12).take 12).all id = true := by decide +kernel
private theorem step16 : (((((((((((((((((checks signed079).drop 17).drop 17).drop 11).drop 11).drop 17).drop 11).drop 10).drop 12).drop 13).drop 16).drop 13).drop 9).drop 11).drop 7).drop 12).drop 12).all id = true := by decide +kernel

theorem signed079_ok : verified signed079 = true := by
  rw [verified,Bool.and_eq_true]
  exact ⟨phases, combineChecks 17 step0 (combineChecks 17 step1 (combineChecks 11 step2 (combineChecks 11 step3 (combineChecks 17 step4 (combineChecks 11 step5 (combineChecks 10 step6 (combineChecks 12 step7 (combineChecks 13 step8 (combineChecks 16 step9 (combineChecks 13 step10 (combineChecks 9 step11 (combineChecks 11 step12 (combineChecks 7 step13 (combineChecks 12 step14 (combineChecks 12 step15 (step16))))))))))))))))⟩

end Stage7C.Signed
