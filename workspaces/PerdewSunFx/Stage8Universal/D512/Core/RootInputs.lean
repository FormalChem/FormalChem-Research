import Stage8Universal.D512.Core.AxesD512_0
import Stage8Universal.D512.Core.AxesD512_1
import Stage8Universal.D512.Core.AxesD512_2
import Stage8Universal.D512.Core.AxesD512_3
import Stage8Universal.D512.Core.AxesD512_4
import Stage8Universal.D512.Core.AxesD512_5
import Stage8Universal.D512.Core.AxesD512_6
import Stage8Universal.D512.Core.AxesD512_7
import Stage8Universal.D512.Core.AxesD512_8
import Stage8Universal.D512.Core.AxesD512_9
import Stage8Universal.D512.Core.AxesD512_10
import Stage8Universal.D512.Core.AxesD512_11
import Stage8Universal.D512.Core.AxesD512_12
import Stage8Universal.D512.Core.AxesD512_13
import Stage8Universal.D512.Core.AxesD512_14
import Stage8Universal.D512.Core.AxesD512_15
import Stage8Universal.D512.Core.AxesD512_16
import Stage8Universal.D512.Core.AxesD512_17
import Stage8Universal.D512.Core.AxesD512_18
import Stage8Universal.D512.Core.AxesD512_19
import Stage8Universal.D512.Core.AxesD512_20
import Stage8Universal.D512.Core.AxesD512_21
import Stage8Universal.D512.Core.AxesD512_22
import Stage8Universal.D512.Core.AxesD512_23
import Stage8Universal.D512.Core.AxesD512_24
import Stage8Universal.D512.Core.AxesD512_25
import Stage8Universal.D512.Core.AxesD512_26
import Stage8Universal.D512.Core.AxesD512_27
import Stage8Universal.D512.Core.AxesD512_28
import Stage8Universal.D512.Core.AxesD512_29
import Stage8Universal.D512.Core.AxesD512_30
import Stage8Universal.D512.Core.AxesD512_31
import Stage8Universal.D512.Core.AxesD512_32

namespace Stage8Universal.D512.Basis
open Core Core.Contraction Lean
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000

private theorem extend {n : Nat} (h : every agrees n = true) (u : agrees n = true) :
    every agrees (n+1) = true := Bool.and_eq_true_iff.mpr ⟨h,u⟩

theorem all_rows : every agrees 514 = true := by
  refine extend ?_ row513_ok
  refine extend ?_ row512_ok
  refine extend ?_ row511_ok
  refine extend ?_ row510_ok
  refine extend ?_ row509_ok
  refine extend ?_ row508_ok
  refine extend ?_ row507_ok
  refine extend ?_ row506_ok
  refine extend ?_ row505_ok
  refine extend ?_ row504_ok
  refine extend ?_ row503_ok
  refine extend ?_ row502_ok
  refine extend ?_ row501_ok
  refine extend ?_ row500_ok
  refine extend ?_ row499_ok
  refine extend ?_ row498_ok
  refine extend ?_ row497_ok
  refine extend ?_ row496_ok
  refine extend ?_ row495_ok
  refine extend ?_ row494_ok
  refine extend ?_ row493_ok
  refine extend ?_ row492_ok
  refine extend ?_ row491_ok
  refine extend ?_ row490_ok
  refine extend ?_ row489_ok
  refine extend ?_ row488_ok
  refine extend ?_ row487_ok
  refine extend ?_ row486_ok
  refine extend ?_ row485_ok
  refine extend ?_ row484_ok
  refine extend ?_ row483_ok
  refine extend ?_ row482_ok
  refine extend ?_ row481_ok
  refine extend ?_ row480_ok
  refine extend ?_ row479_ok
  refine extend ?_ row478_ok
  refine extend ?_ row477_ok
  refine extend ?_ row476_ok
  refine extend ?_ row475_ok
  refine extend ?_ row474_ok
  refine extend ?_ row473_ok
  refine extend ?_ row472_ok
  refine extend ?_ row471_ok
  refine extend ?_ row470_ok
  refine extend ?_ row469_ok
  refine extend ?_ row468_ok
  refine extend ?_ row467_ok
  refine extend ?_ row466_ok
  refine extend ?_ row465_ok
  refine extend ?_ row464_ok
  refine extend ?_ row463_ok
  refine extend ?_ row462_ok
  refine extend ?_ row461_ok
  refine extend ?_ row460_ok
  refine extend ?_ row459_ok
  refine extend ?_ row458_ok
  refine extend ?_ row457_ok
  refine extend ?_ row456_ok
  refine extend ?_ row455_ok
  refine extend ?_ row454_ok
  refine extend ?_ row453_ok
  refine extend ?_ row452_ok
  refine extend ?_ row451_ok
  refine extend ?_ row450_ok
  refine extend ?_ row449_ok
  refine extend ?_ row448_ok
  refine extend ?_ row447_ok
  refine extend ?_ row446_ok
  refine extend ?_ row445_ok
  refine extend ?_ row444_ok
  refine extend ?_ row443_ok
  refine extend ?_ row442_ok
  refine extend ?_ row441_ok
  refine extend ?_ row440_ok
  refine extend ?_ row439_ok
  refine extend ?_ row438_ok
  refine extend ?_ row437_ok
  refine extend ?_ row436_ok
  refine extend ?_ row435_ok
  refine extend ?_ row434_ok
  refine extend ?_ row433_ok
  refine extend ?_ row432_ok
  refine extend ?_ row431_ok
  refine extend ?_ row430_ok
  refine extend ?_ row429_ok
  refine extend ?_ row428_ok
  refine extend ?_ row427_ok
  refine extend ?_ row426_ok
  refine extend ?_ row425_ok
  refine extend ?_ row424_ok
  refine extend ?_ row423_ok
  refine extend ?_ row422_ok
  refine extend ?_ row421_ok
  refine extend ?_ row420_ok
  refine extend ?_ row419_ok
  refine extend ?_ row418_ok
  refine extend ?_ row417_ok
  refine extend ?_ row416_ok
  refine extend ?_ row415_ok
  refine extend ?_ row414_ok
  refine extend ?_ row413_ok
  refine extend ?_ row412_ok
  refine extend ?_ row411_ok
  refine extend ?_ row410_ok
  refine extend ?_ row409_ok
  refine extend ?_ row408_ok
  refine extend ?_ row407_ok
  refine extend ?_ row406_ok
  refine extend ?_ row405_ok
  refine extend ?_ row404_ok
  refine extend ?_ row403_ok
  refine extend ?_ row402_ok
  refine extend ?_ row401_ok
  refine extend ?_ row400_ok
  refine extend ?_ row399_ok
  refine extend ?_ row398_ok
  refine extend ?_ row397_ok
  refine extend ?_ row396_ok
  refine extend ?_ row395_ok
  refine extend ?_ row394_ok
  refine extend ?_ row393_ok
  refine extend ?_ row392_ok
  refine extend ?_ row391_ok
  refine extend ?_ row390_ok
  refine extend ?_ row389_ok
  refine extend ?_ row388_ok
  refine extend ?_ row387_ok
  refine extend ?_ row386_ok
  refine extend ?_ row385_ok
  refine extend ?_ row384_ok
  refine extend ?_ row383_ok
  refine extend ?_ row382_ok
  refine extend ?_ row381_ok
  refine extend ?_ row380_ok
  refine extend ?_ row379_ok
  refine extend ?_ row378_ok
  refine extend ?_ row377_ok
  refine extend ?_ row376_ok
  refine extend ?_ row375_ok
  refine extend ?_ row374_ok
  refine extend ?_ row373_ok
  refine extend ?_ row372_ok
  refine extend ?_ row371_ok
  refine extend ?_ row370_ok
  refine extend ?_ row369_ok
  refine extend ?_ row368_ok
  refine extend ?_ row367_ok
  refine extend ?_ row366_ok
  refine extend ?_ row365_ok
  refine extend ?_ row364_ok
  refine extend ?_ row363_ok
  refine extend ?_ row362_ok
  refine extend ?_ row361_ok
  refine extend ?_ row360_ok
  refine extend ?_ row359_ok
  refine extend ?_ row358_ok
  refine extend ?_ row357_ok
  refine extend ?_ row356_ok
  refine extend ?_ row355_ok
  refine extend ?_ row354_ok
  refine extend ?_ row353_ok
  refine extend ?_ row352_ok
  refine extend ?_ row351_ok
  refine extend ?_ row350_ok
  refine extend ?_ row349_ok
  refine extend ?_ row348_ok
  refine extend ?_ row347_ok
  refine extend ?_ row346_ok
  refine extend ?_ row345_ok
  refine extend ?_ row344_ok
  refine extend ?_ row343_ok
  refine extend ?_ row342_ok
  refine extend ?_ row341_ok
  refine extend ?_ row340_ok
  refine extend ?_ row339_ok
  refine extend ?_ row338_ok
  refine extend ?_ row337_ok
  refine extend ?_ row336_ok
  refine extend ?_ row335_ok
  refine extend ?_ row334_ok
  refine extend ?_ row333_ok
  refine extend ?_ row332_ok
  refine extend ?_ row331_ok
  refine extend ?_ row330_ok
  refine extend ?_ row329_ok
  refine extend ?_ row328_ok
  refine extend ?_ row327_ok
  refine extend ?_ row326_ok
  refine extend ?_ row325_ok
  refine extend ?_ row324_ok
  refine extend ?_ row323_ok
  refine extend ?_ row322_ok
  refine extend ?_ row321_ok
  refine extend ?_ row320_ok
  refine extend ?_ row319_ok
  refine extend ?_ row318_ok
  refine extend ?_ row317_ok
  refine extend ?_ row316_ok
  refine extend ?_ row315_ok
  refine extend ?_ row314_ok
  refine extend ?_ row313_ok
  refine extend ?_ row312_ok
  refine extend ?_ row311_ok
  refine extend ?_ row310_ok
  refine extend ?_ row309_ok
  refine extend ?_ row308_ok
  refine extend ?_ row307_ok
  refine extend ?_ row306_ok
  refine extend ?_ row305_ok
  refine extend ?_ row304_ok
  refine extend ?_ row303_ok
  refine extend ?_ row302_ok
  refine extend ?_ row301_ok
  refine extend ?_ row300_ok
  refine extend ?_ row299_ok
  refine extend ?_ row298_ok
  refine extend ?_ row297_ok
  refine extend ?_ row296_ok
  refine extend ?_ row295_ok
  refine extend ?_ row294_ok
  refine extend ?_ row293_ok
  refine extend ?_ row292_ok
  refine extend ?_ row291_ok
  refine extend ?_ row290_ok
  refine extend ?_ row289_ok
  refine extend ?_ row288_ok
  refine extend ?_ row287_ok
  refine extend ?_ row286_ok
  refine extend ?_ row285_ok
  refine extend ?_ row284_ok
  refine extend ?_ row283_ok
  refine extend ?_ row282_ok
  refine extend ?_ row281_ok
  refine extend ?_ row280_ok
  refine extend ?_ row279_ok
  refine extend ?_ row278_ok
  refine extend ?_ row277_ok
  refine extend ?_ row276_ok
  refine extend ?_ row275_ok
  refine extend ?_ row274_ok
  refine extend ?_ row273_ok
  refine extend ?_ row272_ok
  refine extend ?_ row271_ok
  refine extend ?_ row270_ok
  refine extend ?_ row269_ok
  refine extend ?_ row268_ok
  refine extend ?_ row267_ok
  refine extend ?_ row266_ok
  refine extend ?_ row265_ok
  refine extend ?_ row264_ok
  refine extend ?_ row263_ok
  refine extend ?_ row262_ok
  refine extend ?_ row261_ok
  refine extend ?_ row260_ok
  refine extend ?_ row259_ok
  refine extend ?_ row258_ok
  refine extend ?_ row257_ok
  refine extend ?_ row256_ok
  refine extend ?_ row255_ok
  refine extend ?_ row254_ok
  refine extend ?_ row253_ok
  refine extend ?_ row252_ok
  refine extend ?_ row251_ok
  refine extend ?_ row250_ok
  refine extend ?_ row249_ok
  refine extend ?_ row248_ok
  refine extend ?_ row247_ok
  refine extend ?_ row246_ok
  refine extend ?_ row245_ok
  refine extend ?_ row244_ok
  refine extend ?_ row243_ok
  refine extend ?_ row242_ok
  refine extend ?_ row241_ok
  refine extend ?_ row240_ok
  refine extend ?_ row239_ok
  refine extend ?_ row238_ok
  refine extend ?_ row237_ok
  refine extend ?_ row236_ok
  refine extend ?_ row235_ok
  refine extend ?_ row234_ok
  refine extend ?_ row233_ok
  refine extend ?_ row232_ok
  refine extend ?_ row231_ok
  refine extend ?_ row230_ok
  refine extend ?_ row229_ok
  refine extend ?_ row228_ok
  refine extend ?_ row227_ok
  refine extend ?_ row226_ok
  refine extend ?_ row225_ok
  refine extend ?_ row224_ok
  refine extend ?_ row223_ok
  refine extend ?_ row222_ok
  refine extend ?_ row221_ok
  refine extend ?_ row220_ok
  refine extend ?_ row219_ok
  refine extend ?_ row218_ok
  refine extend ?_ row217_ok
  refine extend ?_ row216_ok
  refine extend ?_ row215_ok
  refine extend ?_ row214_ok
  refine extend ?_ row213_ok
  refine extend ?_ row212_ok
  refine extend ?_ row211_ok
  refine extend ?_ row210_ok
  refine extend ?_ row209_ok
  refine extend ?_ row208_ok
  refine extend ?_ row207_ok
  refine extend ?_ row206_ok
  refine extend ?_ row205_ok
  refine extend ?_ row204_ok
  refine extend ?_ row203_ok
  refine extend ?_ row202_ok
  refine extend ?_ row201_ok
  refine extend ?_ row200_ok
  refine extend ?_ row199_ok
  refine extend ?_ row198_ok
  refine extend ?_ row197_ok
  refine extend ?_ row196_ok
  refine extend ?_ row195_ok
  refine extend ?_ row194_ok
  refine extend ?_ row193_ok
  refine extend ?_ row192_ok
  refine extend ?_ row191_ok
  refine extend ?_ row190_ok
  refine extend ?_ row189_ok
  refine extend ?_ row188_ok
  refine extend ?_ row187_ok
  refine extend ?_ row186_ok
  refine extend ?_ row185_ok
  refine extend ?_ row184_ok
  refine extend ?_ row183_ok
  refine extend ?_ row182_ok
  refine extend ?_ row181_ok
  refine extend ?_ row180_ok
  refine extend ?_ row179_ok
  refine extend ?_ row178_ok
  refine extend ?_ row177_ok
  refine extend ?_ row176_ok
  refine extend ?_ row175_ok
  refine extend ?_ row174_ok
  refine extend ?_ row173_ok
  refine extend ?_ row172_ok
  refine extend ?_ row171_ok
  refine extend ?_ row170_ok
  refine extend ?_ row169_ok
  refine extend ?_ row168_ok
  refine extend ?_ row167_ok
  refine extend ?_ row166_ok
  refine extend ?_ row165_ok
  refine extend ?_ row164_ok
  refine extend ?_ row163_ok
  refine extend ?_ row162_ok
  refine extend ?_ row161_ok
  refine extend ?_ row160_ok
  refine extend ?_ row159_ok
  refine extend ?_ row158_ok
  refine extend ?_ row157_ok
  refine extend ?_ row156_ok
  refine extend ?_ row155_ok
  refine extend ?_ row154_ok
  refine extend ?_ row153_ok
  refine extend ?_ row152_ok
  refine extend ?_ row151_ok
  refine extend ?_ row150_ok
  refine extend ?_ row149_ok
  refine extend ?_ row148_ok
  refine extend ?_ row147_ok
  refine extend ?_ row146_ok
  refine extend ?_ row145_ok
  refine extend ?_ row144_ok
  refine extend ?_ row143_ok
  refine extend ?_ row142_ok
  refine extend ?_ row141_ok
  refine extend ?_ row140_ok
  refine extend ?_ row139_ok
  refine extend ?_ row138_ok
  refine extend ?_ row137_ok
  refine extend ?_ row136_ok
  refine extend ?_ row135_ok
  refine extend ?_ row134_ok
  refine extend ?_ row133_ok
  refine extend ?_ row132_ok
  refine extend ?_ row131_ok
  refine extend ?_ row130_ok
  refine extend ?_ row129_ok
  refine extend ?_ row128_ok
  refine extend ?_ row127_ok
  refine extend ?_ row126_ok
  refine extend ?_ row125_ok
  refine extend ?_ row124_ok
  refine extend ?_ row123_ok
  refine extend ?_ row122_ok
  refine extend ?_ row121_ok
  refine extend ?_ row120_ok
  refine extend ?_ row119_ok
  refine extend ?_ row118_ok
  refine extend ?_ row117_ok
  refine extend ?_ row116_ok
  refine extend ?_ row115_ok
  refine extend ?_ row114_ok
  refine extend ?_ row113_ok
  refine extend ?_ row112_ok
  refine extend ?_ row111_ok
  refine extend ?_ row110_ok
  refine extend ?_ row109_ok
  refine extend ?_ row108_ok
  refine extend ?_ row107_ok
  refine extend ?_ row106_ok
  refine extend ?_ row105_ok
  refine extend ?_ row104_ok
  refine extend ?_ row103_ok
  refine extend ?_ row102_ok
  refine extend ?_ row101_ok
  refine extend ?_ row100_ok
  refine extend ?_ row99_ok
  refine extend ?_ row98_ok
  refine extend ?_ row97_ok
  refine extend ?_ row96_ok
  refine extend ?_ row95_ok
  refine extend ?_ row94_ok
  refine extend ?_ row93_ok
  refine extend ?_ row92_ok
  refine extend ?_ row91_ok
  refine extend ?_ row90_ok
  refine extend ?_ row89_ok
  refine extend ?_ row88_ok
  refine extend ?_ row87_ok
  refine extend ?_ row86_ok
  refine extend ?_ row85_ok
  refine extend ?_ row84_ok
  refine extend ?_ row83_ok
  refine extend ?_ row82_ok
  refine extend ?_ row81_ok
  refine extend ?_ row80_ok
  refine extend ?_ row79_ok
  refine extend ?_ row78_ok
  refine extend ?_ row77_ok
  refine extend ?_ row76_ok
  refine extend ?_ row75_ok
  refine extend ?_ row74_ok
  refine extend ?_ row73_ok
  refine extend ?_ row72_ok
  refine extend ?_ row71_ok
  refine extend ?_ row70_ok
  refine extend ?_ row69_ok
  refine extend ?_ row68_ok
  refine extend ?_ row67_ok
  refine extend ?_ row66_ok
  refine extend ?_ row65_ok
  refine extend ?_ row64_ok
  refine extend ?_ row63_ok
  refine extend ?_ row62_ok
  refine extend ?_ row61_ok
  refine extend ?_ row60_ok
  refine extend ?_ row59_ok
  refine extend ?_ row58_ok
  refine extend ?_ row57_ok
  refine extend ?_ row56_ok
  refine extend ?_ row55_ok
  refine extend ?_ row54_ok
  refine extend ?_ row53_ok
  refine extend ?_ row52_ok
  refine extend ?_ row51_ok
  refine extend ?_ row50_ok
  refine extend ?_ row49_ok
  refine extend ?_ row48_ok
  refine extend ?_ row47_ok
  refine extend ?_ row46_ok
  refine extend ?_ row45_ok
  refine extend ?_ row44_ok
  refine extend ?_ row43_ok
  refine extend ?_ row42_ok
  refine extend ?_ row41_ok
  refine extend ?_ row40_ok
  refine extend ?_ row39_ok
  refine extend ?_ row38_ok
  refine extend ?_ row37_ok
  refine extend ?_ row36_ok
  refine extend ?_ row35_ok
  refine extend ?_ row34_ok
  refine extend ?_ row33_ok
  refine extend ?_ row32_ok
  refine extend ?_ row31_ok
  refine extend ?_ row30_ok
  refine extend ?_ row29_ok
  refine extend ?_ row28_ok
  refine extend ?_ row27_ok
  refine extend ?_ row26_ok
  refine extend ?_ row25_ok
  refine extend ?_ row24_ok
  refine extend ?_ row23_ok
  refine extend ?_ row22_ok
  refine extend ?_ row21_ok
  refine extend ?_ row20_ok
  refine extend ?_ row19_ok
  refine extend ?_ row18_ok
  refine extend ?_ row17_ok
  refine extend ?_ row16_ok
  refine extend ?_ row15_ok
  refine extend ?_ row14_ok
  refine extend ?_ row13_ok
  refine extend ?_ row12_ok
  refine extend ?_ row11_ok
  refine extend ?_ row10_ok
  refine extend ?_ row9_ok
  refine extend ?_ row8_ok
  refine extend ?_ row7_ok
  refine extend ?_ row6_ok
  refine extend ?_ row5_ok
  refine extend ?_ row4_ok
  refine extend ?_ row3_ok
  refine extend ?_ row2_ok
  refine extend ?_ row1_ok
  refine extend ?_ row0_ok
  rfl

theorem packedC_eq : packedC = matrixRows := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 514
  · rw [matrixRows,List.getElem?_map,List.getElem?_range hi]
    have hv := every_of_lt all_rows hi
    unfold agrees at hv
    exact beq_iff_eq.mp hv
  · rw [List.getElem?_eq_none (by rw [row_count]; omega),
        List.getElem?_eq_none (by simp [matrixRows];omega)]
def xs := [
  radial0, radial1, radial2, radial3, radial4, radial5,
  radial6, radial7, radial8, radial9, radial10, radial11,
  radial12, radial13, radial14, radial15, radial16, radial17,
  radial18, radial19, radial20, radial21, radial22, radial23,
  radial24, radial25, radial26, radial27, radial28, radial29,
  radial30, radial31, radial32, radial33, radial34, radial35,
  radial36, radial37, radial38, radial39, radial40, radial41,
  radial42, radial43, radial44, radial45, radial46, radial47,
  radial48, radial49, radial50, radial51, radial52, radial53,
  radial54, radial55, radial56, radial57, radial58, radial59,
  radial60, radial61, radial62, radial63, radial64, radial65,
  radial66, radial67, radial68, radial69, radial70, radial71,
  radial72, radial73, radial74, radial75, radial76, radial77,
  radial78, radial79, radial80, radial81, radial82, radial83,
  radial84, radial85, radial86, radial87, radial88, radial89,
  radial90, radial91, radial92, radial93, radial94, radial95
]
def ys := [
  angular0, angular1, angular2, angular3, angular4, angular5,
  angular6, angular7, angular8, angular9, angular10, angular11,
  angular12, angular13, angular14, angular15, angular16, angular17,
  angular18, angular19, angular20, angular21, angular22, angular23,
  angular24, angular25, angular26, angular27, angular28, angular29,
  angular30, angular31, angular32, angular33, angular34, angular35,
  angular36, angular37, angular38, angular39, angular40, angular41,
  angular42, angular43, angular44, angular45, angular46, angular47,
  angular48, angular49, angular50, angular51, angular52, angular53,
  angular54, angular55, angular56, angular57, angular58, angular59,
  angular60, angular61, angular62, angular63, angular64, angular65,
  angular66, angular67, angular68, angular69, angular70, angular71,
  angular72, angular73, angular74, angular75, angular76, angular77,
  angular78, angular79, angular80, angular81, angular82, angular83,
  angular84, angular85, angular86, angular87, angular88, angular89,
  angular90, angular91, angular92, angular93, angular94, angular95,
  angular96, angular97, angular98, angular99, angular100, angular101,
  angular102, angular103, angular104, angular105, angular106, angular107,
  angular108, angular109, angular110, angular111, angular112, angular113,
  angular114, angular115, angular116, angular117, angular118, angular119,
  angular120, angular121, angular122, angular123, angular124, angular125,
  angular126, angular127, angular128, angular129, angular130, angular131,
  angular132, angular133, angular134, angular135, angular136, angular137,
  angular138, angular139, angular140, angular141, angular142, angular143,
  angular144, angular145, angular146, angular147, angular148, angular149,
  angular150, angular151, angular152, angular153, angular154, angular155,
  angular156, angular157, angular158, angular159, angular160, angular161,
  angular162, angular163, angular164, angular165, angular166, angular167,
  angular168, angular169, angular170, angular171, angular172, angular173,
  angular174, angular175, angular176, angular177, angular178, angular179,
  angular180, angular181, angular182, angular183, angular184, angular185,
  angular186, angular187, angular188, angular189, angular190, angular191,
  angular192, angular193
]
def ms := [
  pre0, pre1, pre2, pre3, pre4, pre5,
  pre6, pre7, pre8, pre9, pre10, pre11,
  pre12, pre13, pre14, pre15, pre16, pre17,
  pre18, pre19, pre20, pre21, pre22, pre23,
  pre24, pre25, pre26, pre27, pre28, pre29,
  pre30, pre31, pre32, pre33, pre34, pre35,
  pre36, pre37, pre38, pre39, pre40, pre41,
  pre42, pre43, pre44, pre45, pre46, pre47,
  pre48, pre49, pre50, pre51, pre52, pre53,
  pre54, pre55, pre56, pre57, pre58, pre59,
  pre60, pre61, pre62, pre63, pre64, pre65,
  pre66, pre67, pre68, pre69, pre70, pre71,
  pre72, pre73, pre74, pre75, pre76, pre77,
  pre78, pre79, pre80, pre81, pre82, pre83,
  pre84, pre85, pre86, pre87, pre88, pre89,
  pre90, pre91, pre92, pre93, pre94, pre95,
  pre96, pre97, pre98, pre99, pre100, pre101,
  pre102, pre103, pre104, pre105, pre106, pre107,
  pre108, pre109, pre110, pre111, pre112, pre113,
  pre114, pre115, pre116, pre117, pre118, pre119,
  pre120, pre121, pre122, pre123, pre124, pre125,
  pre126, pre127, pre128, pre129, pre130, pre131,
  pre132, pre133, pre134, pre135, pre136, pre137,
  pre138, pre139, pre140, pre141, pre142, pre143,
  pre144, pre145, pre146, pre147, pre148, pre149,
  pre150, pre151, pre152, pre153, pre154, pre155,
  pre156, pre157, pre158, pre159, pre160, pre161,
  pre162, pre163, pre164, pre165, pre166, pre167,
  pre168, pre169, pre170, pre171, pre172, pre173,
  pre174, pre175, pre176, pre177, pre178, pre179,
  pre180, pre181, pre182, pre183, pre184, pre185,
  pre186, pre187, pre188, pre189, pre190, pre191,
  pre192, pre193
]

theorem precomputed : ys.map precontract = ms := by
  simp only [ys, ms, List.map_cons, List.map_nil,
    pre0_eq, pre1_eq, pre2_eq, pre3_eq, pre4_eq, pre5_eq,
    pre6_eq, pre7_eq, pre8_eq, pre9_eq, pre10_eq, pre11_eq,
    pre12_eq, pre13_eq, pre14_eq, pre15_eq, pre16_eq, pre17_eq,
    pre18_eq, pre19_eq, pre20_eq, pre21_eq, pre22_eq, pre23_eq,
    pre24_eq, pre25_eq, pre26_eq, pre27_eq, pre28_eq, pre29_eq,
    pre30_eq, pre31_eq, pre32_eq, pre33_eq, pre34_eq, pre35_eq,
    pre36_eq, pre37_eq, pre38_eq, pre39_eq, pre40_eq, pre41_eq,
    pre42_eq, pre43_eq, pre44_eq, pre45_eq, pre46_eq, pre47_eq,
    pre48_eq, pre49_eq, pre50_eq, pre51_eq, pre52_eq, pre53_eq,
    pre54_eq, pre55_eq, pre56_eq, pre57_eq, pre58_eq, pre59_eq,
    pre60_eq, pre61_eq, pre62_eq, pre63_eq, pre64_eq, pre65_eq,
    pre66_eq, pre67_eq, pre68_eq, pre69_eq, pre70_eq, pre71_eq,
    pre72_eq, pre73_eq, pre74_eq, pre75_eq, pre76_eq, pre77_eq,
    pre78_eq, pre79_eq, pre80_eq, pre81_eq, pre82_eq, pre83_eq,
    pre84_eq, pre85_eq, pre86_eq, pre87_eq, pre88_eq, pre89_eq,
    pre90_eq, pre91_eq, pre92_eq, pre93_eq, pre94_eq, pre95_eq,
    pre96_eq, pre97_eq, pre98_eq, pre99_eq, pre100_eq, pre101_eq,
    pre102_eq, pre103_eq, pre104_eq, pre105_eq, pre106_eq, pre107_eq,
    pre108_eq, pre109_eq, pre110_eq, pre111_eq, pre112_eq, pre113_eq,
    pre114_eq, pre115_eq, pre116_eq, pre117_eq, pre118_eq, pre119_eq,
    pre120_eq, pre121_eq, pre122_eq, pre123_eq, pre124_eq, pre125_eq,
    pre126_eq, pre127_eq, pre128_eq, pre129_eq, pre130_eq, pre131_eq,
    pre132_eq, pre133_eq, pre134_eq, pre135_eq, pre136_eq, pre137_eq,
    pre138_eq, pre139_eq, pre140_eq, pre141_eq, pre142_eq, pre143_eq,
    pre144_eq, pre145_eq, pre146_eq, pre147_eq, pre148_eq, pre149_eq,
    pre150_eq, pre151_eq, pre152_eq, pre153_eq, pre154_eq, pre155_eq,
    pre156_eq, pre157_eq, pre158_eq, pre159_eq, pre160_eq, pre161_eq,
    pre162_eq, pre163_eq, pre164_eq, pre165_eq, pre166_eq, pre167_eq,
    pre168_eq, pre169_eq, pre170_eq, pre171_eq, pre172_eq, pre173_eq,
    pre174_eq, pre175_eq, pre176_eq, pre177_eq, pre178_eq, pre179_eq,
    pre180_eq, pre181_eq, pre182_eq, pre183_eq, pre184_eq, pre185_eq,
    pre186_eq, pre187_eq, pre188_eq, pre189_eq, pre190_eq, pre191_eq,
    pre192_eq, pre193_eq]

def xrow (i : Nat) := xs[i]?.getD []
def mrow (j : Nat) := ms[j]?.getD []

def gridTable (i j : Nat) :=
  (xrow i).map fun x => product 144 516 62 x.1 x.2 (mrow j)

def checkGrid (i j : Nat) (g : List Nat) := check 144 516 62 (mrow j) (xrow i) g

theorem grid_checked (i j : Nat) (g : List Nat) (h : checkGrid i j g = true) :
    gridTable i j = g := (check_iff _ _ _ _ _ _).mp h

macro "givenRoot " i:num j:num : term => do
  let rows := gridTable i.getNat j.getNat
  let data ← rows.toArray.mapM fun n => `($(quote n))
  `([$data,*])

def positive (rs : List Row) := rs.all fun r => decide (0 < r.2)
theorem offsets_ok : positive packedC = true ∧ xs.all positive = true ∧
    ys.all positive = true ∧ ms.all positive = true := by decide +kernel
end Stage8Universal.D512.Basis
