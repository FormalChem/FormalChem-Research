import Stage7CClosure.Sign80Band071
import Stage7CClosure.Sign80Band072
import Stage7CClosure.Sign80Band073
import Stage7CClosure.Sign80Band074
import Stage7CClosure.Sign80Band075
import Stage7CClosure.Sign80Band076
import Stage7CClosure.Sign80Band077
import Stage7CClosure.Sign80Band078
import Stage7CClosure.Sign80Band079
import Stage7CClosure.Sign80Band080
import Stage7CClosure.Sign80Band081
import Stage7CClosure.Sign80Band082
import Stage7CClosure.Sign80Band083
import Stage7CClosure.Sign80Band084
import Stage7CClosure.Sign80Band085
import Stage7CClosure.Sign80Band086
import Stage7CClosure.Sign80Band087
import Stage7CClosure.Sign80Band088
import Stage7CClosure.Sign80Band089
import Stage7CClosure.Sign80Band090
import Stage7CClosure.Sign80Band091
import Stage7CClosure.Sign80Band092
import Stage7CClosure.Sign80Band093
import Stage7CClosure.Sign80Band094
import Stage7CClosure.Sign80Band095
import Stage7CClosure.Sign80Band096
import Stage7CClosure.Sign80Band097
import Stage7CClosure.Sign80Band098
import Stage7CClosure.Sign80Band099
import Stage7CClosure.Sign80Band100
import Stage7CClosure.Sign80Band101
import Stage7CClosure.Sign80Band102
import Stage7CClosure.Sign80Band103
import Stage7CClosure.Sign80Band104
import Stage7CClosure.Sign80Band105
import Stage7CClosure.Sign80Band106
import Stage7CClosure.Sign80Band107
import Stage7CClosure.Sign80Band108
import Stage7CClosure.Sign80Band109
import Stage7CClosure.Sign80Band110
import Stage7CClosure.Sign80Band111
import Stage7CClosure.Sign80Band112
import Stage7CClosure.Sign80Band113
import Stage7CClosure.Sign80Band114
import Stage7CClosure.Sign80Band115
import Stage7CClosure.Sign80Band116
import Stage7CClosure.Sign80Band117
import Stage7CClosure.Sign80Band118
import Stage7CClosure.Sign80Band119
import Stage7CClosure.Sign80Band120
import Stage7CClosure.Sign80Band121
import Stage7CClosure.Sign80Band122
import Stage7CClosure.Sign80Band123
import Stage7CClosure.Sign80Band124
import Stage7CClosure.Sign80Band125
import Stage7CClosure.Sign80Band126
import Stage7CClosure.Sign80Band127
import Stage7CClosure.Sign80Band128
import Stage7CClosure.Sign80Band129
import Stage7CClosure.Sign80Band130
import Stage7CClosure.Sign80Band131
import Stage7CClosure.Sign80Band132

noncomputable section
namespace Stage7C.Sign80
open Sign PerdewSunSchurPSD6
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

private theorem cons {r : Region} {rs : List Region} (h : Complete r.plan)
    (hs : ∀ s ∈ rs, Complete s.plan) : ∀ s ∈ r::rs, Complete s.plan := by
  intro s he
  rcases List.mem_cons.mp he with rfl|he
  · exact h
  · exact hs s he

theorem certified : ∀ r ∈ regions, Complete r.plan :=
  cons (r := region071) Lobatto.Band071.solved (
  cons (r := region072) Lobatto.Band072.solved (
  cons (r := region073) Lobatto.Band073.solved (
  cons (r := region074) Lobatto.Band074.solved (
  cons (r := region075) Packed.Band075.certified (
  cons (r := region076) Lobatto.Band076.solved (
  cons (r := region077) Lobatto.Band077.solved (
  cons (r := region078) Lobatto.Band078.solved (
  cons (r := region079) Lobatto.Band079.solved (
  cons (r := region080) Lobatto.Band080.solved (
  cons (r := region081) Lobatto.Band081.solved (
  cons (r := region082) Lobatto.Band082.solved (
  cons (r := region083) Lobatto.Band083.solved (
  cons (r := region084) Lobatto.Band084.solved (
  cons (r := region085) Lobatto.Band085.solved (
  cons (r := region086) Lobatto.Band086.solved (
  cons (r := region087) Lobatto.Band087.solved (
  cons (r := region088) Lobatto.Band088.solved (
  cons (r := region089) Lobatto.Band089.solved (
  cons (r := region090) Lobatto.Band090.solved (
  cons (r := region091) Lobatto.Band091.solved (
  cons (r := region092) Lobatto.Band092.solved (
  cons (r := region093) Lobatto.Band093.solved (
  cons (r := region094) Lobatto.Band094.solved (
  cons (r := region095) Lobatto.Band095.solved (
  cons (r := region096) Lobatto.Band096.solved (
  cons (r := region097) Lobatto.Band097.solved (
  cons (r := region098) Lobatto.Band098.solved (
  cons (r := region099) Lobatto.Band099.solved (
  cons (r := region100) Lobatto.Band100.solved (
  cons (r := region101) Lobatto.Band101.solved (
  cons (r := region102) Lobatto.Band102.solved (
  cons (r := region103) Lobatto.Band103.solved (
  cons (r := region104) Lobatto.Band104.solved (
  cons (r := region105) Lobatto.Band105.solved (
  cons (r := region106) Lobatto.Band106.solved (
  cons (r := region107) Lobatto.Band107.solved (
  cons (r := region108) Lobatto.Band108.solved (
  cons (r := region109) Lobatto.Band109.solved (
  cons (r := region110) Lobatto.Band110.solved (
  cons (r := region111) Lobatto.Band111.solved (
  cons (r := region112) Lobatto.Band112.solved (
  cons (r := region113) Lobatto.Band113.solved (
  cons (r := region114) Lobatto.Band114.solved (
  cons (r := region115) Lobatto.Band115.solved (
  cons (r := region116) Lobatto.Band116.solved (
  cons (r := region117) Lobatto.Band117.solved (
  cons (r := region118) Lobatto.Band118.solved (
  cons (r := region119) Lobatto.Band119.solved (
  cons (r := region120) Lobatto.Band120.solved (
  cons (r := region121) Lobatto.Band121.solved (
  cons (r := region122) Lobatto.Band122.solved (
  cons (r := region123) Lobatto.Band123.solved (
  cons (r := region124) Lobatto.Band124.solved (
  cons (r := region125) Packed.Band125.certified (
  cons (r := region126) Lobatto.Band126.solved (
  cons (r := region127) Lobatto.Band127.solved (
  cons (r := region128) Lobatto.Band128.solved (
  cons (r := region129) Lobatto.Band129.solved (
  cons (r := region130) Lobatto.Band130.solved (
  cons (r := region131) Lobatto.Band131.solved (
  cons (r := region132) Lobatto.Band132.solved (
  by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Stage7C.Sign80
