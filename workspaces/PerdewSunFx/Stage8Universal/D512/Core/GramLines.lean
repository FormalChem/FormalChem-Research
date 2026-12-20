import Stage8Universal.D512.Core.Lines0
import Stage8Universal.D512.Core.Lines1
import Stage8Universal.D512.Core.Lines2
import Stage8Universal.D512.Core.Lines3
import Stage8Universal.D512.Core.Lines4
import Stage8Universal.D512.Core.Lines5
import Stage8Universal.D512.Core.Lines6
import Stage8Universal.D512.Core.Lines7
import Stage8Universal.D512.Core.Lines8
import Stage8Universal.D512.Core.Lines9
import Stage8Universal.D512.Core.Lines10
import Stage8Universal.D512.Core.Lines11
import Stage8Universal.D512.Core.Lines12
import Stage8Universal.D512.Core.Lines13
import Stage8Universal.D512.Core.Lines14
import Stage8Universal.D512.Core.Lines15
import Stage8Universal.D512.Core.Lines16
import Stage8Universal.D512.Core.Lines17
import Stage8Universal.D512.Core.Lines18
import Stage8Universal.D512.Core.Lines19
import Stage8Universal.D512.Core.Lines20
import Stage8Universal.D512.Core.Lines21
import Stage8Universal.D512.Core.Lines22
import Stage8Universal.D512.Core.Lines23
import Stage8Universal.D512.Core.Lines24
import Stage8Universal.D512.Core.Lines25
import Stage8Universal.D512.Core.Lines26
import Stage8Universal.D512.Core.Lines27
import Stage8Universal.D512.Core.Lines28
import Stage8Universal.D512.Core.Lines29
import Stage8Universal.D512.Core.Lines30
import Stage8Universal.D512.Core.Lines31
import Stage8Universal.D512.Core.Lines32
import Stage8Universal.D512.Core.Lines33
import Stage8Universal.D512.Core.Lines34
import Stage8Universal.D512.Core.Lines35
import Stage8Universal.D512.Core.Lines36
import Stage8Universal.D512.Core.Lines37
import Stage8Universal.D512.Core.Lines38
import Stage8Universal.D512.Core.Lines39
import Stage8Universal.D512.Core.Lines40
import Stage8Universal.D512.Core.Lines41
import Stage8Universal.D512.Core.Lines42
import Stage8Universal.D512.Core.Lines43
import Stage8Universal.D512.Core.Lines44
import Stage8Universal.D512.Core.Lines45
import Stage8Universal.D512.Core.Lines46
import Stage8Universal.D512.Core.Lines47
import Stage8Universal.D512.Core.Lines48
import Stage8Universal.D512.Core.Lines49
import Stage8Universal.D512.Core.Lines50
import Stage8Universal.D512.Core.Lines51
import Stage8Universal.D512.Core.Lines52
import Stage8Universal.D512.Core.Lines53
import Stage8Universal.D512.Core.Lines54
import Stage8Universal.D512.Core.Lines55
import Stage8Universal.D512.Core.Lines56
import Stage8Universal.D512.Core.Lines57
import Stage8Universal.D512.Core.Lines58
import Stage8Universal.D512.Core.Lines59
import Stage8Universal.D512.Core.Lines60
import Stage8Universal.D512.Core.Lines61
import Stage8Universal.D512.Core.Lines62
import Stage8Universal.D512.Core.Lines63
import Stage8Universal.D512.Core.Lines64
import Stage8Universal.D512.Core.Lines65
import Stage8Universal.D512.Core.Lines66
import Stage8Universal.D512.Core.Lines67
import Stage8Universal.D512.Core.Lines68
import Stage8Universal.D512.Core.Lines69
import Stage8Universal.D512.Core.Lines70
import Stage8Universal.D512.Core.Lines71
import Stage8Universal.D512.Core.Lines72
import Stage8Universal.D512.Core.Lines73
import Stage8Universal.D512.Core.Lines74
import Stage8Universal.D512.Core.Lines75
import Stage8Universal.D512.Core.Lines76
import Stage8Universal.D512.Core.Lines77
import Stage8Universal.D512.Core.Lines78
import Stage8Universal.D512.Core.Lines79
import Stage8Universal.D512.Core.Lines80
import Stage8Universal.D512.Core.Lines81
import Stage8Universal.D512.Core.Lines82
import Stage8Universal.D512.Core.Lines83
import Stage8Universal.D512.Core.Lines84
import Stage8Universal.D512.Core.Lines85
import Stage8Universal.D512.Core.Lines86
import Stage8Universal.D512.Core.Lines87
import Stage8Universal.D512.Core.Lines88
import Stage8Universal.D512.Core.Lines89
import Stage8Universal.D512.Core.Lines90
import Stage8Universal.D512.Core.Lines91
import Stage8Universal.D512.Core.Lines92
import Stage8Universal.D512.Core.Lines93
import Stage8Universal.D512.Core.Lines94
import Stage8Universal.D512.Core.Lines95
import Stage8Universal.D512.Core.Lines96
import Stage8Universal.D512.Core.Lines97
import Stage8Universal.D512.Core.Lines98
import Stage8Universal.D512.Core.Lines99
import Stage8Universal.D512.Core.Lines100
import Stage8Universal.D512.Core.Lines101
import Stage8Universal.D512.Core.Lines102
namespace Stage8Universal.D512
open Core
set_option maxRecDepth 16384
set_option maxHeartbeats 0
def gramLines : List Int := linesBlock0 ++ linesBlock1 ++ linesBlock2 ++ linesBlock3 ++ linesBlock4 ++ linesBlock5 ++ linesBlock6 ++ linesBlock7 ++ linesBlock8 ++ linesBlock9 ++ linesBlock10 ++ linesBlock11 ++ linesBlock12 ++ linesBlock13 ++ linesBlock14 ++ linesBlock15 ++ linesBlock16 ++ linesBlock17 ++ linesBlock18 ++ linesBlock19 ++ linesBlock20 ++ linesBlock21 ++ linesBlock22 ++ linesBlock23 ++ linesBlock24 ++ linesBlock25 ++ linesBlock26 ++ linesBlock27 ++ linesBlock28 ++ linesBlock29 ++ linesBlock30 ++ linesBlock31 ++ linesBlock32 ++ linesBlock33 ++ linesBlock34 ++ linesBlock35 ++ linesBlock36 ++ linesBlock37 ++ linesBlock38 ++ linesBlock39 ++ linesBlock40 ++ linesBlock41 ++ linesBlock42 ++ linesBlock43 ++ linesBlock44 ++ linesBlock45 ++ linesBlock46 ++ linesBlock47 ++ linesBlock48 ++ linesBlock49 ++ linesBlock50 ++ linesBlock51 ++ linesBlock52 ++ linesBlock53 ++ linesBlock54 ++ linesBlock55 ++ linesBlock56 ++ linesBlock57 ++ linesBlock58 ++ linesBlock59 ++ linesBlock60 ++ linesBlock61 ++ linesBlock62 ++ linesBlock63 ++ linesBlock64 ++ linesBlock65 ++ linesBlock66 ++ linesBlock67 ++ linesBlock68 ++ linesBlock69 ++ linesBlock70 ++ linesBlock71 ++ linesBlock72 ++ linesBlock73 ++ linesBlock74 ++ linesBlock75 ++ linesBlock76 ++ linesBlock77 ++ linesBlock78 ++ linesBlock79 ++ linesBlock80 ++ linesBlock81 ++ linesBlock82 ++ linesBlock83 ++ linesBlock84 ++ linesBlock85 ++ linesBlock86 ++ linesBlock87 ++ linesBlock88 ++ linesBlock89 ++ linesBlock90 ++ linesBlock91 ++ linesBlock92 ++ linesBlock93 ++ linesBlock94 ++ linesBlock95 ++ linesBlock96 ++ linesBlock97 ++ linesBlock98 ++ linesBlock99 ++ linesBlock100 ++ linesBlock101 ++ linesBlock102

theorem gramLines_map : (List.range 512).map (fun i => gramLine 1344 i packedB) = gramLines := by
  have h0 := linesBlock0_eq
  simp only [Nat.zero_add] at h0
  rw [show 512 = 510+2 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 510 = 505+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 505 = 500+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 500 = 495+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 495 = 490+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 490 = 485+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 485 = 480+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 480 = 475+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 475 = 470+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 470 = 465+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 465 = 460+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 460 = 455+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 455 = 450+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 450 = 445+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 445 = 440+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 440 = 435+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 435 = 430+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 430 = 425+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 425 = 420+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 420 = 415+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 415 = 410+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 410 = 405+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 405 = 400+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 400 = 395+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 395 = 390+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 390 = 385+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 385 = 380+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 380 = 375+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 375 = 370+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 370 = 365+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 365 = 360+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 360 = 355+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 355 = 350+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 350 = 345+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 345 = 340+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 340 = 335+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 335 = 330+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 330 = 325+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 325 = 320+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 320 = 315+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 315 = 310+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 310 = 305+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 305 = 300+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 300 = 295+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 295 = 290+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 290 = 285+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 285 = 280+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 280 = 275+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 275 = 270+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 270 = 265+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 265 = 260+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 260 = 255+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 255 = 250+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 250 = 245+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 245 = 240+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 240 = 235+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 235 = 230+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 230 = 225+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 225 = 220+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 220 = 215+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 215 = 210+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 210 = 205+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 205 = 200+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 200 = 195+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 195 = 190+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 190 = 185+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 185 = 180+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 180 = 175+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 175 = 170+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 170 = 165+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 165 = 160+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 160 = 155+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 155 = 150+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 150 = 145+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 145 = 140+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 140 = 135+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 135 = 130+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 130 = 125+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 125 = 120+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 120 = 115+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 115 = 110+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 110 = 105+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 105 = 100+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 100 = 95+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 95 = 90+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 90 = 85+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 85 = 80+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 80 = 75+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 75 = 70+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 70 = 65+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 65 = 60+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 60 = 55+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 55 = 50+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 50 = 45+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 45 = 40+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 40 = 35+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 35 = 30+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 30 = 25+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 25 = 20+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 20 = 15+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 15 = 10+5 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 10 = 5+5 by rfl, List.range_add, List.map_append, List.map_map]
  simp only [Function.comp_def, gramLines, h0, linesBlock1_eq, linesBlock2_eq, linesBlock3_eq, linesBlock4_eq, linesBlock5_eq, linesBlock6_eq, linesBlock7_eq, linesBlock8_eq, linesBlock9_eq, linesBlock10_eq, linesBlock11_eq, linesBlock12_eq, linesBlock13_eq, linesBlock14_eq, linesBlock15_eq, linesBlock16_eq, linesBlock17_eq, linesBlock18_eq, linesBlock19_eq, linesBlock20_eq, linesBlock21_eq, linesBlock22_eq, linesBlock23_eq, linesBlock24_eq, linesBlock25_eq, linesBlock26_eq, linesBlock27_eq, linesBlock28_eq, linesBlock29_eq, linesBlock30_eq, linesBlock31_eq, linesBlock32_eq, linesBlock33_eq, linesBlock34_eq, linesBlock35_eq, linesBlock36_eq, linesBlock37_eq, linesBlock38_eq, linesBlock39_eq, linesBlock40_eq, linesBlock41_eq, linesBlock42_eq, linesBlock43_eq, linesBlock44_eq, linesBlock45_eq, linesBlock46_eq, linesBlock47_eq, linesBlock48_eq, linesBlock49_eq, linesBlock50_eq, linesBlock51_eq, linesBlock52_eq, linesBlock53_eq, linesBlock54_eq, linesBlock55_eq, linesBlock56_eq, linesBlock57_eq, linesBlock58_eq, linesBlock59_eq, linesBlock60_eq, linesBlock61_eq, linesBlock62_eq, linesBlock63_eq, linesBlock64_eq, linesBlock65_eq, linesBlock66_eq, linesBlock67_eq, linesBlock68_eq, linesBlock69_eq, linesBlock70_eq, linesBlock71_eq, linesBlock72_eq, linesBlock73_eq, linesBlock74_eq, linesBlock75_eq, linesBlock76_eq, linesBlock77_eq, linesBlock78_eq, linesBlock79_eq, linesBlock80_eq, linesBlock81_eq, linesBlock82_eq, linesBlock83_eq, linesBlock84_eq, linesBlock85_eq, linesBlock86_eq, linesBlock87_eq, linesBlock88_eq, linesBlock89_eq, linesBlock90_eq, linesBlock91_eq, linesBlock92_eq, linesBlock93_eq, linesBlock94_eq, linesBlock95_eq, linesBlock96_eq, linesBlock97_eq, linesBlock98_eq, linesBlock99_eq, linesBlock100_eq, linesBlock101_eq, linesBlock102_eq, List.append_assoc]
end Stage8Universal.D512
