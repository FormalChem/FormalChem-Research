import Stage7CClosure.SignedColumns0810
import Stage7CClosure.SignedColumns0811
import Stage7CClosure.SignedColumns0812
import Stage7CClosure.SignedGrid
import Stage7CClosure.RefinedBatch080

namespace Stage7C.Signed
open Dyad
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

def signed081 : RowPlan :=
  (refined080[1]'(by decide +kernel),
   ⟨[signed081Span0, signed081Span1, signed081Span2, signed081Span3, signed081Span4, signed081Span5, signed081Span6, signed081Span7, signed081Span8, signed081Span9, signed081Span10, signed081Span11, signed081Span12, signed081Span13, signed081Span14, signed081Span15, signed081Span16, signed081Span17, signed081Span18, signed081Span19, signed081Span20, signed081Span21, signed081Span22, signed081Span23, signed081Span24, signed081Span25, signed081Span26, signed081Span27, signed081Span28, signed081Span29], 0xb00000000000000000000000000000000000a000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000007000000000000000000000000000000000006000000000000000000000000000000000005000000000000000000000000000000000004000000000000000000000000000000000003000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000001, [[(64, 5575186615664767720709669187811104520562826, [(5, false)])],
    [(192, 5575292755246279749735093449553385686172963, [(5, false)])],
    [(256, 5575309982701170426798768330438869009910067, [(5, false)])],
    [(320, 5575321912880508927073890939641230688073959, [(5, false)])],
    [(384, 5575332527660644779214422227989067775562718, [(5, false)])],
    [(448, 5575340493261173038862285457967165398509976, [(5, false)])],
    [(480, 5575347136992542534602307451462870599069243, [(3, false), (15, false), (22, false)])],
    [(488, 5575351124312503513611716005484546778103772, [(4, false), (22, false)]),
      (496, 5575352453223627644619783384681784376286724, [(0, false), (6, false), (7, false), (9, false), (10, false), (12, false), (13, false), (16, false), (17, false), (19, false), (20, false), (23, false), (25, false), (27, false), (29, false)])],
    [(596, 5575359099363317282901690074327230470684672, [(2, false), (11, false), (14, false), (18, false), (21, false), (25, false), (28, false)])],
    [(603, 5575361758300682424894957916049814841093920, [(1, false), (8, false), (10, false), (12, false), (13, false), (16, false), (17, false), (19, false), (20, false), (23, false), (24, false), (26, false), (27, false), (29, false)]),
      (610, 5575361758573818828742362248644467752215796, [(4, false), (22, false)]),
      (624, 5575361758846955232589766581239120663337673, [(5, false)])],
    [(736, 5575364417926169391187935426100973083612295, [(4, false), (22, false)])]]⟩)

private theorem phases : signed081.2.spans.all Span.check = true :=
  span_cons signed081Span0_ok (span_cons signed081Span1_ok (span_cons signed081Span2_ok (span_cons signed081Span3_ok (span_cons signed081Span4_ok (span_cons signed081Span5_ok (span_cons signed081Span6_ok (span_cons signed081Span7_ok (span_cons signed081Span8_ok (span_cons signed081Span9_ok (span_cons signed081Span10_ok (span_cons signed081Span11_ok (span_cons signed081Span12_ok (span_cons signed081Span13_ok (span_cons signed081Span14_ok (span_cons signed081Span15_ok (span_cons signed081Span16_ok (span_cons signed081Span17_ok (span_cons signed081Span18_ok (span_cons signed081Span19_ok (span_cons signed081Span20_ok (span_cons signed081Span21_ok (span_cons signed081Span22_ok (span_cons signed081Span23_ok (span_cons signed081Span24_ok (span_cons signed081Span25_ok (span_cons signed081Span26_ok (span_cons signed081Span27_ok (span_cons signed081Span28_ok (span_cons signed081Span29_ok (rfl))))))))))))))))))))))))))))))

private theorem step0 : ((checks signed081).take 26).all id = true := by decide +kernel
private theorem step1 : (((checks signed081).drop 26).take 13).all id = true := by decide +kernel
private theorem step2 : ((((checks signed081).drop 26).drop 13).take 8).all id = true := by decide +kernel
private theorem step3 : (((((checks signed081).drop 26).drop 13).drop 8).take 11).all id = true := by decide +kernel
private theorem step4 : ((((((checks signed081).drop 26).drop 13).drop 8).drop 11).take 11).all id = true := by decide +kernel
private theorem step5 : (((((((checks signed081).drop 26).drop 13).drop 8).drop 11).drop 11).take 8).all id = true := by decide +kernel
private theorem step6 : (((((((checks signed081).drop 26).drop 13).drop 8).drop 11).drop 11).drop 8).all id = true := by decide +kernel

theorem signed081_ok : verified signed081 = true := by
  rw [verified,Bool.and_eq_true]
  exact ⟨phases, combineChecks 26 step0 (combineChecks 13 step1 (combineChecks 8 step2 (combineChecks 11 step3 (combineChecks 11 step4 (combineChecks 8 step5 (step6))))))⟩

end Stage7C.Signed
