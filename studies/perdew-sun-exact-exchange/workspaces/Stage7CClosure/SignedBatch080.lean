import Stage7CClosure.SignedColumns0800
import Stage7CClosure.SignedColumns0801
import Stage7CClosure.SignedGrid
import Stage7CClosure.RefinedBatch080

namespace Stage7C.Signed
open Dyad
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

def signed080 : RowPlan :=
  (refined080[0]'(by decide +kernel),
   ⟨[signed080Span0, signed080Span1, signed080Span2, signed080Span3, signed080Span4, signed080Span5, signed080Span6, signed080Span7, signed080Span8, signed080Span9, signed080Span10, signed080Span11, signed080Span12, signed080Span13, signed080Span14, signed080Span15, signed080Span16, signed080Span17, signed080Span18], 0xe00000000000000000000000000000000000d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000007000000000000000000000000000000000006000000000000000000000000000000000005000000000000000000000000000000000004000000000000000000000000000000000003000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000001, [[(80, 5575186581755038289701816860736312345630233, [(3, false)])],
    [(208, 5575298056790067155496554567109598794568260, [(3, false)])],
    [(272, 5575313960569682713054598524408149922027245, [(3, false)])],
    [(352, 5575325889610047563724372594445069096787924, [(3, false)])],
    [(432, 5575336507333719715298959311340219459610631, [(3, false)])],
    [(472, 5575345808262952661409184010652448634326794, [(2, false), (10, false)])],
    [(492, 5575349794902917938001225016669839051076380, [(0, false), (4, false), (5, false), (7, false), (8, false), (11, false), (13, false), (17, false)])],
    [(502, 5575352453223604721359629511085566302481167, [(1, false), (5, false), (7, false), (8, false), (11, false), (13, false), (17, false)])],
    [(672, 5575360428937666144766449024714188272617953, [(2, false), (9, false), (14, false)])],
    [(832, 5575367078952516983241518191563851160657558, [(0, false), (4, false), (5, false), (7, false), (8, false), (11, false), (13, false), (17, false)])],
    [(2112, 5575426914642731210195841862367413812528488, [(1, false), (6, false), (9, false), (13, false), (17, false)])],
    [(2432, 5575438876988979198005600049167063680051650, [(2, false), (9, false), (14, false)]),
      (2752, 5575452169219152289376478495939956200964096, [(1, false), (6, false), (9, false), (14, false)])],
    [(6592, 5575597047992219309215578988609946101057104, [(3, false)]),
      (6912, 5575630276732674863508314045303062052754392, [(3, false)]),
      (7072, 5575644897366387958583517284815776840549978, [(2, false), (10, false)]),
      (7152, 5575658189244506321382724155862632074403762, [(2, false), (10, false)]),
      (7232, 5575664835008016724792602487775831397148240, [(1, true), (5, false), (7, false), (8, false), (11, false), (12, false), (15, false), (16, false), (18, false)])],
    [(7872, 5575668820659216745637531816676834113634824, [(2, false), (10, false)]),
      (8512, 5575699392268432247670724991496518312076471, [(1, false), (6, false), (9, false), (14, false)])]]⟩)

private theorem phases : signed080.2.spans.all Span.check = true :=
  span_cons signed080Span0_ok (span_cons signed080Span1_ok (span_cons signed080Span2_ok (span_cons signed080Span3_ok (span_cons signed080Span4_ok (span_cons signed080Span5_ok (span_cons signed080Span6_ok (span_cons signed080Span7_ok (span_cons signed080Span8_ok (span_cons signed080Span9_ok (span_cons signed080Span10_ok (span_cons signed080Span11_ok (span_cons signed080Span12_ok (span_cons signed080Span13_ok (span_cons signed080Span14_ok (span_cons signed080Span15_ok (span_cons signed080Span16_ok (span_cons signed080Span17_ok (span_cons signed080Span18_ok (rfl)))))))))))))))))))

private theorem step0 : ((checks signed080).take 23).all id = true := by decide +kernel
private theorem step1 : (((checks signed080).drop 23).take 11).all id = true := by decide +kernel
private theorem step2 : ((((checks signed080).drop 23).drop 11).take 14).all id = true := by decide +kernel
private theorem step3 : (((((checks signed080).drop 23).drop 11).drop 14).take 11).all id = true := by decide +kernel
private theorem step4 : ((((((checks signed080).drop 23).drop 11).drop 14).drop 11).take 14).all id = true := by decide +kernel
private theorem step5 : (((((((checks signed080).drop 23).drop 11).drop 14).drop 11).drop 14).take 15).all id = true := by decide +kernel
private theorem step6 : ((((((((checks signed080).drop 23).drop 11).drop 14).drop 11).drop 14).drop 15).take 13).all id = true := by decide +kernel
private theorem step7 : (((((((((checks signed080).drop 23).drop 11).drop 14).drop 11).drop 14).drop 15).drop 13).take 11).all id = true := by decide +kernel
private theorem step8 : (((((((((checks signed080).drop 23).drop 11).drop 14).drop 11).drop 14).drop 15).drop 13).drop 11).all id = true := by decide +kernel

theorem signed080_ok : verified signed080 = true := by
  rw [verified,Bool.and_eq_true]
  exact ⟨phases, combineChecks 23 step0 (combineChecks 11 step1 (combineChecks 14 step2 (combineChecks 11 step3 (combineChecks 14 step4 (combineChecks 15 step5 (combineChecks 13 step6 (combineChecks 11 step7 (step8))))))))⟩

end Stage7C.Signed
