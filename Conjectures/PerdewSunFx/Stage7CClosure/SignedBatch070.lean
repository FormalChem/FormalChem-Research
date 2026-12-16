import Stage7CClosure.SignedColumns0700
import Stage7CClosure.SignedColumns0701
import Stage7CClosure.SignedGrid
import Stage7CClosure.RefinedBatch070

namespace Stage7C.Signed
open Dyad
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

def signed070 : RowPlan :=
  (refined070[0]'(by decide +kernel),
   ⟨[signed070Span0, signed070Span1, signed070Span2, signed070Span3, signed070Span4, signed070Span5, signed070Span6, signed070Span7, signed070Span8, signed070Span9, signed070Span10, signed070Span11, signed070Span12, signed070Span13, signed070Span14, signed070Span15, signed070Span16, signed070Span17, signed070Span18, signed070Span19, signed070Span20, signed070Span21, signed070Span22], 0x1c00000000000000000000000000000000001b00000000000000000000000000000000001a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000001700000000000000000000000000000000000000000000000000000000000000000000001600000000000000000000000000000000001500000000000000000000000000000000001400000000000000000000000000000000001300000000000000000000000000000000001200000000000000000000000000000000001100000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000e00000000000000000000000000000000000d00000000000000000000000000000000000c00000000000000000000000000000000000b00000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000007000000000000000000000000000000000006000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [[(492, 5575349794902917938001225016669839051076380, [(3, false)])],
    [(497, 5575352453223623824076424405749081363985798, [(3, false)])],
    [(592, 5575359099363317282901690074327230470684672, [(3, false)])],
    [(832, 5575367078952516983241518191563851160657558, [(3, false)])],
    [(2112, 5575426914642731210195841862367413812528488, [(3, false)])],
    [(2752, 5575438876939194440217749457869353397518336, [(3, false)])],
    [(3392, 5575461474066238646902734378610495767290592, [(3, false)])],
    [(4032, 5575481412619318594018823574154507185025317, [(3, false)])],
    [(7232, 5575597044380231694083084393615757099574864, [(3, false)])],
    [(8512, 5575668820024529194605648203934131864151223, [(3, false)])],
    [(13632, 5575878833879159660578846372231144560828678, [(3, false)])],
    [(16192, 5576019728937384521999460575997164047436057, [(3, false)])],
    [(18752, 5576159296938871162368933783094489626310672, [(2, false), (11, false)])],
    [(21312, 5576286902123514708370129939496636066530788, [(3, false)]),
      (23872, 5576350704636680761101842158399877640055561, [(3, false)])],
    [(26432, 5576374630439471056839427497259165847477486, [(3, false)]),
      (28992, 5576397227115728865420964053100282217878085, [(3, false)])],
    [(39232, 5576466346306282671808149720295235901428538, [(2, false), (11, false)])],
    [(40512, 5576512869246688643575175934689857249090407, [(3, false)]),
      (41792, 5576524832269104227854262821689374319768222, [(1, false), (6, false), (10, false), (17, false), (21, false)])],
    [(44352, 5576536795285867157720243178988810452149431, [(1, false), (6, false), (9, false), (14, false), (17, false), (21, false)])],
    [(45632, 5576559392156866697086604993363009347329625, [(1, false), (6, false), (9, false), (14, false), (17, false), (21, false)]),
      (46912, 5576571355208380785367271021198801427759104, [(1, false), (5, false), (7, false), (9, false), (14, false), (17, false), (21, false)]),
      (47552, 5576578001352315529248111769777373782200625, [(2, false), (11, false)]),
      (48192, 5576580659813214004056961195101505804538199, [(2, false), (11, false)]),
      (49472, 5576583318274895811099875202619581516349343, [(3, false)]),
      (54592, 5576589964424424932436781960569241675958182, [(3, false)])],
    [(55872, 5576612561298057662622400891175252706889669, [(2, false), (11, false)]),
      (57152, 5576617878208764500870791491103226608111616, [(2, false), (11, false)]),
      (58432, 5576624524348568870265487145533344252428288, [(2, false), (11, false)]),
      (59712, 5576629841260552268709939655535273439133696, [(2, false), (11, false)]),
      (60992, 5576636487400272096250975969451416070651904, [(2, false), (11, false)]),
      (62272, 5576641804312463358115542279591071994226300, [(2, false), (11, false)]),
      (64832, 5576647121222356536110643235312380752098727, [(1, false), (6, false), (10, false), (18, false)])],
    [(69952, 5576660413500881752659656825141405862068224, [(1, false), (6, false), (9, false), (14, false), (17, false), (21, false)]),
      (72512, 5576702948797573580637834492978097773616063, [(2, false), (10, false), (18, false)]),
      (73792, 5576724216444521092528330806165215616434176, [(2, false), (10, false), (18, false)]),
      (75072, 5576730862583181460734421100282997026536892, [(0, false), (4, false), (5, false), (7, false), (9, true), (13, false), (15, false), (16, false), (19, false), (20, false), (22, false)])],
    [(80192, 5576741496398804674911692469046328957077139, [(2, false), (11, false)]),
      (82752, 5576781373234603190258810824190360894242602, [(2, false), (10, false), (18, false)]),
      (85312, 5576802640881402822413167478883115958534144, [(1, false), (5, false), (7, false), (9, false), (14, false), (17, false), (21, true)]),
      (87872, 5576819920845388520772166284668533106679706, [(1, false), (5, false), (7, false), (9, false), (14, false), (17, false), (21, false)]),
      (90432, 5576837200811600428049748516911694343334362, [(2, false), (11, false)]),
      (95552, 5576859797691232714236450956753074201740453, [(3, false)])],
    [(108352, 5576982086661731028879862387263015066579517, [(3, false)]),
      (109632, 5577000695852145172017142471420342245963197, [(2, false), (11, false)]),
      (110272, 5577010000447549733385193822660651650543625, [(2, false), (11, false)]),
      (110592, 5577013988131099007274543499224007732196793, [(2, false), (10, false), (18, false)]),
      (110912, 5577015317358551236329122486810982562603512, [(0, false), (4, false), (5, false), (7, true), (8, false), (12, false), (13, true), (15, true), (16, true), (19, true), (20, true), (22, true)])],
    [(113472, 5577016646584773686937861557725601883808887, [(2, false), (11, false)]),
      (114752, 5577037914232093219039587337639961977974828, [(2, false), (10, false), (18, false)]),
      (115392, 5577052535739789410409746827878821134749556, [(2, true), (10, false), (18, true)]),
      (116032, 5577056523423583432734443965240410005420637, [(1, false), (6, true), (9, false), (14, false), (17, true), (21, true)])],
    [(141632, 5577206726188472584290328122953460325810176, [(2, false), (11, false)]),
      (144192, 5577247932256149085963371976138772523632479, [(2, false), (11, false)]),
      (146752, 5577265212219522637154197140644515636604224, [(1, false), (6, true), (9, false), (14, true), (17, true), (21, true)]),
      (148032, 5577283821411436116643526924557479577649152, [(1, false), (6, true), (10, true), (17, true), (21, true)]),
      (149312, 5577299772147473435619759522595391752110080, [(1, false), (6, false), (10, false), (18, true)]),
      (151872, 5577306418287567891925861726891851546361856, [(2, true), (10, false), (18, true)]),
      (154432, 5577329015163688934161533538394804447356574, [(2, false), (11, true)]),
      (156992, 5577350282811733268775000670774601724116758, [(2, false), (11, false)])],
    [(188992, 5577606823813585678034334883150117220646912, [(2, false), (11, true)]),
      (190272, 5577613469953842740703198547061086457782185, [(2, false), (11, false)]),
      (192832, 5577626762235289706218718035270488509832582, [(3, false)]),
      (197952, 5577644042201705107562868908331274260585929, [(3, false)])],
    [(208192, 5577669297531451786528592906556456886922066, [(2, false), (11, false)]),
      (218432, 5577674614443028583503686141021167701458944, [(2, false), (11, false)])],
    [(223552, 5577679931355707980096155239472111744295156, [(3, false)]),
      (226112, 5577681260582158232954544507698434215655213, [(3, true)]),
      (228672, 5577682589809369968577810054045769433151934, [(1, true), (6, true), (9, true), (14, true), (17, true), (21, true)])]]⟩)

private theorem phases : signed070.2.spans.all Span.check = true :=
  span_cons signed070Span0_ok (span_cons signed070Span1_ok (span_cons signed070Span2_ok (span_cons signed070Span3_ok (span_cons signed070Span4_ok (span_cons signed070Span5_ok (span_cons signed070Span6_ok (span_cons signed070Span7_ok (span_cons signed070Span8_ok (span_cons signed070Span9_ok (span_cons signed070Span10_ok (span_cons signed070Span11_ok (span_cons signed070Span12_ok (span_cons signed070Span13_ok (span_cons signed070Span14_ok (span_cons signed070Span15_ok (span_cons signed070Span16_ok (span_cons signed070Span17_ok (span_cons signed070Span18_ok (span_cons signed070Span19_ok (span_cons signed070Span20_ok (span_cons signed070Span21_ok (span_cons signed070Span22_ok (rfl)))))))))))))))))))))))

private theorem step0 : ((checks signed070).take 26).all id = true := by decide +kernel
private theorem step1 : (((checks signed070).drop 26).take 25).all id = true := by decide +kernel
private theorem step2 : ((((checks signed070).drop 26).drop 25).take 23).all id = true := by decide +kernel
private theorem step3 : (((((checks signed070).drop 26).drop 25).drop 23).take 13).all id = true := by decide +kernel
private theorem step4 : ((((((checks signed070).drop 26).drop 25).drop 23).drop 13).take 11).all id = true := by decide +kernel
private theorem step5 : (((((((checks signed070).drop 26).drop 25).drop 23).drop 13).drop 11).take 10).all id = true := by decide +kernel
private theorem step6 : ((((((((checks signed070).drop 26).drop 25).drop 23).drop 13).drop 11).drop 10).take 18).all id = true := by decide +kernel
private theorem step7 : (((((((((checks signed070).drop 26).drop 25).drop 23).drop 13).drop 11).drop 10).drop 18).take 15).all id = true := by decide +kernel
private theorem step8 : ((((((((((checks signed070).drop 26).drop 25).drop 23).drop 13).drop 11).drop 10).drop 18).drop 15).take 12).all id = true := by decide +kernel
private theorem step9 : (((((((((((checks signed070).drop 26).drop 25).drop 23).drop 13).drop 11).drop 10).drop 18).drop 15).drop 12).take 13).all id = true := by decide +kernel
private theorem step10 : ((((((((((((checks signed070).drop 26).drop 25).drop 23).drop 13).drop 11).drop 10).drop 18).drop 15).drop 12).drop 13).take 12).all id = true := by decide +kernel
private theorem step11 : (((((((((((((checks signed070).drop 26).drop 25).drop 23).drop 13).drop 11).drop 10).drop 18).drop 15).drop 12).drop 13).drop 12).take 11).all id = true := by decide +kernel
private theorem step12 : ((((((((((((((checks signed070).drop 26).drop 25).drop 23).drop 13).drop 11).drop 10).drop 18).drop 15).drop 12).drop 13).drop 12).drop 11).take 12).all id = true := by decide +kernel
private theorem step13 : (((((((((((((((checks signed070).drop 26).drop 25).drop 23).drop 13).drop 11).drop 10).drop 18).drop 15).drop 12).drop 13).drop 12).drop 11).drop 12).take 10).all id = true := by decide +kernel
private theorem step14 : ((((((((((((((((checks signed070).drop 26).drop 25).drop 23).drop 13).drop 11).drop 10).drop 18).drop 15).drop 12).drop 13).drop 12).drop 11).drop 12).drop 10).take 16).all id = true := by decide +kernel
private theorem step15 : (((((((((((((((((checks signed070).drop 26).drop 25).drop 23).drop 13).drop 11).drop 10).drop 18).drop 15).drop 12).drop 13).drop 12).drop 11).drop 12).drop 10).drop 16).take 14).all id = true := by decide +kernel
private theorem step16 : ((((((((((((((((((checks signed070).drop 26).drop 25).drop 23).drop 13).drop 11).drop 10).drop 18).drop 15).drop 12).drop 13).drop 12).drop 11).drop 12).drop 10).drop 16).drop 14).take 7).all id = true := by decide +kernel
private theorem step17 : (((((((((((((((((((checks signed070).drop 26).drop 25).drop 23).drop 13).drop 11).drop 10).drop 18).drop 15).drop 12).drop 13).drop 12).drop 11).drop 12).drop 10).drop 16).drop 14).drop 7).take 11).all id = true := by decide +kernel
private theorem step18 : ((((((((((((((((((((checks signed070).drop 26).drop 25).drop 23).drop 13).drop 11).drop 10).drop 18).drop 15).drop 12).drop 13).drop 12).drop 11).drop 12).drop 10).drop 16).drop 14).drop 7).drop 11).take 11).all id = true := by decide +kernel
private theorem step19 : (((((((((((((((((((((checks signed070).drop 26).drop 25).drop 23).drop 13).drop 11).drop 10).drop 18).drop 15).drop 12).drop 13).drop 12).drop 11).drop 12).drop 10).drop 16).drop 14).drop 7).drop 11).drop 11).take 12).all id = true := by decide +kernel
private theorem step20 : ((((((((((((((((((((((checks signed070).drop 26).drop 25).drop 23).drop 13).drop 11).drop 10).drop 18).drop 15).drop 12).drop 13).drop 12).drop 11).drop 12).drop 10).drop 16).drop 14).drop 7).drop 11).drop 11).drop 12).take 9).all id = true := by decide +kernel
private theorem step21 : (((((((((((((((((((((((checks signed070).drop 26).drop 25).drop 23).drop 13).drop 11).drop 10).drop 18).drop 15).drop 12).drop 13).drop 12).drop 11).drop 12).drop 10).drop 16).drop 14).drop 7).drop 11).drop 11).drop 12).drop 9).take 10).all id = true := by decide +kernel
private theorem step22 : ((((((((((((((((((((((((checks signed070).drop 26).drop 25).drop 23).drop 13).drop 11).drop 10).drop 18).drop 15).drop 12).drop 13).drop 12).drop 11).drop 12).drop 10).drop 16).drop 14).drop 7).drop 11).drop 11).drop 12).drop 9).drop 10).take 10).all id = true := by decide +kernel
private theorem step23 : (((((((((((((((((((((((((checks signed070).drop 26).drop 25).drop 23).drop 13).drop 11).drop 10).drop 18).drop 15).drop 12).drop 13).drop 12).drop 11).drop 12).drop 10).drop 16).drop 14).drop 7).drop 11).drop 11).drop 12).drop 9).drop 10).drop 10).take 14).all id = true := by decide +kernel
private theorem step24 : ((((((((((((((((((((((((((checks signed070).drop 26).drop 25).drop 23).drop 13).drop 11).drop 10).drop 18).drop 15).drop 12).drop 13).drop 12).drop 11).drop 12).drop 10).drop 16).drop 14).drop 7).drop 11).drop 11).drop 12).drop 9).drop 10).drop 10).drop 14).take 16).all id = true := by decide +kernel
private theorem step25 : (((((((((((((((((((((((((((checks signed070).drop 26).drop 25).drop 23).drop 13).drop 11).drop 10).drop 18).drop 15).drop 12).drop 13).drop 12).drop 11).drop 12).drop 10).drop 16).drop 14).drop 7).drop 11).drop 11).drop 12).drop 9).drop 10).drop 10).drop 14).drop 16).take 13).all id = true := by decide +kernel
private theorem step26 : (((((((((((((((((((((((((((checks signed070).drop 26).drop 25).drop 23).drop 13).drop 11).drop 10).drop 18).drop 15).drop 12).drop 13).drop 12).drop 11).drop 12).drop 10).drop 16).drop 14).drop 7).drop 11).drop 11).drop 12).drop 9).drop 10).drop 10).drop 14).drop 16).drop 13).all id = true := by decide +kernel

theorem signed070_ok : verified signed070 = true := by
  rw [verified,Bool.and_eq_true]
  exact ⟨phases, combineChecks 26 step0 (combineChecks 25 step1 (combineChecks 23 step2 (combineChecks 13 step3 (combineChecks 11 step4 (combineChecks 10 step5 (combineChecks 18 step6 (combineChecks 15 step7 (combineChecks 12 step8 (combineChecks 13 step9 (combineChecks 12 step10 (combineChecks 11 step11 (combineChecks 12 step12 (combineChecks 10 step13 (combineChecks 16 step14 (combineChecks 14 step15 (combineChecks 7 step16 (combineChecks 11 step17 (combineChecks 11 step18 (combineChecks 12 step19 (combineChecks 9 step20 (combineChecks 10 step21 (combineChecks 10 step22 (combineChecks 14 step23 (combineChecks 16 step24 (combineChecks 13 step25 (step26))))))))))))))))))))))))))⟩

end Stage7C.Signed
