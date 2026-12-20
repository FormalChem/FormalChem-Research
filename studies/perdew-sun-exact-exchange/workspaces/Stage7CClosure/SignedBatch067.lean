import Stage7CClosure.SignedColumns0670
import Stage7CClosure.SignedColumns0671
import Stage7CClosure.SignedColumns0672
import Stage7CClosure.SignedGrid
import Stage7CClosure.RefinedBatch066

namespace Stage7C.Signed
open Dyad
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

def signed067 : RowPlan :=
  (refined066[1]'(by decide +kernel),
   ⟨[signed067Span0, signed067Span1, signed067Span2, signed067Span3, signed067Span4, signed067Span5, signed067Span6, signed067Span7, signed067Span8, signed067Span9, signed067Span10, signed067Span11, signed067Span12, signed067Span13, signed067Span14, signed067Span15, signed067Span16, signed067Span17, signed067Span18, signed067Span19, signed067Span20, signed067Span21, signed067Span22, signed067Span23, signed067Span24, signed067Span25, signed067Span26, signed067Span27, signed067Span28, signed067Span29], 0x1c00000000000000000000000000000000001b00000000000000000000000000000000001a00000000000000000000000000000000001900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000001700000000000000000000000000000000001600000000000000000000000000000000001500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000001300000000000000000000000000000000000000000000000000000000000000000000001200000000000000000000000000000000001100000000000000000000000000000000001000000000000000000000000000000000000f00000000000000000000000000000000000e00000000000000000000000000000000000d00000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000b00000000000000000000000000000000000a000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000005000000000000000000000000000000000004000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [[(497, 5575352453223623824076424405749081363985798, [(3, false), (18, false)])],
    [(592, 5575359099363317282901690074327230470684672, [(3, false), (18, false)])],
    [(2112, 5575426914642731210195841862367413812528488, [(3, false), (18, false)])],
    [(2752, 5575438876939194440217749457869353397518336, [(3, false), (18, false)])],
    [(3392, 5575461474066238646902734378610495767290592, [(3, false), (18, false)])],
    [(4032, 5575481412619318594018823574154507185025317, [(3, false), (18, false)])],
    [(7232, 5575597044380231694083084393615757099574864, [(3, false), (18, false)])],
    [(13632, 5575878833879159660578846372231144560828678, [(3, false), (18, false)])],
    [(18752, 5576159296938871162368933783094489626310672, [(3, false), (18, false)])],
    [(23872, 5576286901692883085139942775660984183515913, [(3, false), (18, false)])],
    [(28992, 5576374630239800521851124688380257452020293, [(3, false), (18, false)])],
    [(39232, 5576466346306282671808149720295235901428538, [(3, false), (18, false)])],
    [(41792, 5576512869217142163611406687425831796667038, [(3, false), (18, false)])],
    [(44352, 5576536795285867157720243178988810452149431, [(3, false), (18, false)])],
    [(49472, 5576559392156418721124414886935258904657920, [(3, false), (18, false)]),
      (54592, 5576589964424424932436781960569241675958182, [(3, false), (18, false)])],
    [(59712, 5576612561296606806022631011269801729327104, [(3, false), (18, false)]),
      (64832, 5576636487398390256783660004855898509342119, [(3, false), (18, false)])],
    [(75072, 5576660413499404860193157198508802168274364, [(1, false), (6, false), (9, false), (13, false), (16, false), (21, false), (24, false), (28, false)])],
    [(80192, 5576741496398804674911692469046328957077139, [(3, false), (18, false)]),
      (85312, 5576781373233470263759201017970151473020928, [(2, false), (10, false), (17, false), (25, false)]),
      (90432, 5576819920845388520772166284668533106679706, [(2, false), (10, false), (17, false), (25, false)]),
      (95552, 5576859797691232714236450956753074201740453, [(3, false), (18, false)])],
    [(108352, 5576982086661731028879862387263015066579517, [(3, false), (18, false)]),
      (110912, 5577000695850597602254520544933319478813176, [(1, false), (6, false), (9, false), (13, false), (16, false), (21, false), (24, false), (28, false)])],
    [(113472, 5577016646584773686937861557725601883808887, [(3, false), (18, false)]),
      (116032, 5577037914231642443912223311941566080596573, [(2, false), (10, false), (17, false), (25, true)])],
    [(146752, 5577206726187708100855789373133863301442880, [(2, false), (10, false), (17, false), (24, false), (28, false)]),
      (156992, 5577283821411436116643526924557479577649152, [(2, false), (10, false), (17, true), (24, false), (28, false)])],
    [(162112, 5577366233547164560744538627775187549463433, [(3, false), (18, false)]),
      (164672, 5577406110386433147191070100730596904392154, [(3, false), (18, false)]),
      (167232, 5577428707261886183507299834973287360984323, [(1, false), (6, false), (9, false), (13, false), (16, false), (21, false), (24, false), (28, false)])],
    [(172352, 5577445987225715519167209218719252407213059, [(1, false), (6, false), (9, false), (13, false), (16, false), (21, false), (24, false), (28, true)]),
      (174912, 5577484534837578599731231896493241629933568, [(1, false), (6, false), (9, false), (13, false), (16, false), (21, false), (24, false), (28, false)]),
      (177472, 5577505802485523265087823577480904871580666, [(1, false), (6, false), (9, false), (13, false), (16, false), (21, false), (24, false), (28, false)])],
    [(188992, 5577606823813585678034334883150117220646912, [(1, false), (6, false), (9, false), (13, false), (16, false), (21, false), (24, false), (28, false)])],
    [(218432, 5577669297531045443840194525792926580080640, [(3, false), (18, false)])],
    [(228672, 5577679931353378398746064246431648872462782, [(2, false), (10, false), (17, false), (25, false)])],
    [(238912, 5577683919037157404760220035483308776226816, [(1, false), (6, false), (9, false), (13, false), (16, false), (21, true), (24, true), (28, true)])],
    [(249152, 5577689235948922986931281623233341318081360, [(0, false), (4, false), (5, false), (7, false), (8, false), (11, false), (12, false), (14, false), (15, false), (19, false), (20, false), (22, false), (23, true), (26, true), (27, true), (29, true)])]]⟩)

private theorem phases : signed067.2.spans.all Span.check = true :=
  span_cons signed067Span0_ok (span_cons signed067Span1_ok (span_cons signed067Span2_ok (span_cons signed067Span3_ok (span_cons signed067Span4_ok (span_cons signed067Span5_ok (span_cons signed067Span6_ok (span_cons signed067Span7_ok (span_cons signed067Span8_ok (span_cons signed067Span9_ok (span_cons signed067Span10_ok (span_cons signed067Span11_ok (span_cons signed067Span12_ok (span_cons signed067Span13_ok (span_cons signed067Span14_ok (span_cons signed067Span15_ok (span_cons signed067Span16_ok (span_cons signed067Span17_ok (span_cons signed067Span18_ok (span_cons signed067Span19_ok (span_cons signed067Span20_ok (span_cons signed067Span21_ok (span_cons signed067Span22_ok (span_cons signed067Span23_ok (span_cons signed067Span24_ok (span_cons signed067Span25_ok (span_cons signed067Span26_ok (span_cons signed067Span27_ok (span_cons signed067Span28_ok (span_cons signed067Span29_ok (rfl))))))))))))))))))))))))))))))

private theorem step0 : ((checks signed067).take 17).all id = true := by decide +kernel
private theorem step1 : (((checks signed067).drop 17).take 19).all id = true := by decide +kernel
private theorem step2 : ((((checks signed067).drop 17).drop 19).take 17).all id = true := by decide +kernel
private theorem step3 : (((((checks signed067).drop 17).drop 19).drop 17).take 19).all id = true := by decide +kernel
private theorem step4 : ((((((checks signed067).drop 17).drop 19).drop 17).drop 19).take 17).all id = true := by decide +kernel
private theorem step5 : (((((((checks signed067).drop 17).drop 19).drop 17).drop 19).drop 17).take 8).all id = true := by decide +kernel
private theorem step6 : ((((((((checks signed067).drop 17).drop 19).drop 17).drop 19).drop 17).drop 8).take 15).all id = true := by decide +kernel
private theorem step7 : (((((((((checks signed067).drop 17).drop 19).drop 17).drop 19).drop 17).drop 8).drop 15).take 15).all id = true := by decide +kernel
private theorem step8 : ((((((((((checks signed067).drop 17).drop 19).drop 17).drop 19).drop 17).drop 8).drop 15).drop 15).take 11).all id = true := by decide +kernel
private theorem step9 : (((((((((((checks signed067).drop 17).drop 19).drop 17).drop 19).drop 17).drop 8).drop 15).drop 15).drop 11).take 12).all id = true := by decide +kernel
private theorem step10 : ((((((((((((checks signed067).drop 17).drop 19).drop 17).drop 19).drop 17).drop 8).drop 15).drop 15).drop 11).drop 12).take 12).all id = true := by decide +kernel
private theorem step11 : (((((((((((((checks signed067).drop 17).drop 19).drop 17).drop 19).drop 17).drop 8).drop 15).drop 15).drop 11).drop 12).drop 12).take 12).all id = true := by decide +kernel
private theorem step12 : ((((((((((((((checks signed067).drop 17).drop 19).drop 17).drop 19).drop 17).drop 8).drop 15).drop 15).drop 11).drop 12).drop 12).drop 12).take 11).all id = true := by decide +kernel
private theorem step13 : (((((((((((((((checks signed067).drop 17).drop 19).drop 17).drop 19).drop 17).drop 8).drop 15).drop 15).drop 11).drop 12).drop 12).drop 12).drop 11).take 10).all id = true := by decide +kernel
private theorem step14 : ((((((((((((((((checks signed067).drop 17).drop 19).drop 17).drop 19).drop 17).drop 8).drop 15).drop 15).drop 11).drop 12).drop 12).drop 12).drop 11).drop 10).take 10).all id = true := by decide +kernel
private theorem step15 : (((((((((((((((((checks signed067).drop 17).drop 19).drop 17).drop 19).drop 17).drop 8).drop 15).drop 15).drop 11).drop 12).drop 12).drop 12).drop 11).drop 10).drop 10).take 11).all id = true := by decide +kernel
private theorem step16 : ((((((((((((((((((checks signed067).drop 17).drop 19).drop 17).drop 19).drop 17).drop 8).drop 15).drop 15).drop 11).drop 12).drop 12).drop 12).drop 11).drop 10).drop 10).drop 11).take 14).all id = true := by decide +kernel
private theorem step17 : (((((((((((((((((((checks signed067).drop 17).drop 19).drop 17).drop 19).drop 17).drop 8).drop 15).drop 15).drop 11).drop 12).drop 12).drop 12).drop 11).drop 10).drop 10).drop 11).drop 14).take 11).all id = true := by decide +kernel
private theorem step18 : ((((((((((((((((((((checks signed067).drop 17).drop 19).drop 17).drop 19).drop 17).drop 8).drop 15).drop 15).drop 11).drop 12).drop 12).drop 12).drop 11).drop 10).drop 10).drop 11).drop 14).drop 11).take 10).all id = true := by decide +kernel
private theorem step19 : (((((((((((((((((((((checks signed067).drop 17).drop 19).drop 17).drop 19).drop 17).drop 8).drop 15).drop 15).drop 11).drop 12).drop 12).drop 12).drop 11).drop 10).drop 10).drop 11).drop 14).drop 11).drop 10).take 8).all id = true := by decide +kernel
private theorem step20 : (((((((((((((((((((((checks signed067).drop 17).drop 19).drop 17).drop 19).drop 17).drop 8).drop 15).drop 15).drop 11).drop 12).drop 12).drop 12).drop 11).drop 10).drop 10).drop 11).drop 14).drop 11).drop 10).drop 8).all id = true := by decide +kernel

theorem signed067_ok : verified signed067 = true := by
  rw [verified,Bool.and_eq_true]
  exact ⟨phases, combineChecks 17 step0 (combineChecks 19 step1 (combineChecks 17 step2 (combineChecks 19 step3 (combineChecks 17 step4 (combineChecks 8 step5 (combineChecks 15 step6 (combineChecks 15 step7 (combineChecks 11 step8 (combineChecks 12 step9 (combineChecks 12 step10 (combineChecks 12 step11 (combineChecks 11 step12 (combineChecks 10 step13 (combineChecks 10 step14 (combineChecks 11 step15 (combineChecks 14 step16 (combineChecks 11 step17 (combineChecks 10 step18 (combineChecks 8 step19 (step20))))))))))))))))))))⟩

end Stage7C.Signed
