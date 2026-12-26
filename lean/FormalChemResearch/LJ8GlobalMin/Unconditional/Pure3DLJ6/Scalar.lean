module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ6.Octahedron

@[expose] public section
set_option warningAsError false

open Pure3DSubclusters
namespace Pure3DLJ6
noncomputable section

/- For a bounded interval, substitute x = (l+h*t)/(1+t).
The nonnegative coefficients below certify the cleared polynomial. -/
theorem interval_cert {x l h a b c d : ℝ} (hl : 0 < l)
    (hx : l ≤ x) (hu : x ≤ h) (he : b*(h-1)+c+d*(h-1)^2 ≤ a*loss h)
    (hc : ∀ t : ℝ, 0 ≤ t →
      0 ≤ a*((l+h*t)^3 - (1+t)^3)^2*(1+t)^2 -
        (l+h*t)^6 * (b*((l+h*t)-(1+t))*(1+t) + c*(1+t)^2 +
          d*((l+h*t)-(1+t))^2)) :
    b*(x-1)+c+d*(x-1)^2 ≤ a*loss x := by
  rcases hu.eq_or_lt with rfl|hu
  · exact he
  let t := (x-l)/(h-x)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hu.le)
  have hh : 0 < h := (hl.trans_le hx).trans hu
  have hi : x = (l+h*t)/(1+t) := by
    apply (eq_div_iff (by positivity)).mpr
    linarith only [div_mul_cancel₀ (x-l) (sub_ne_zero.mpr hu.ne')]
  rw [hi,loss]
  have h1 : 0 < 1 + t := by positivity
  have h2 : 0 < l + h*t := by positivity
  field_simp
  linarith only [hc t ht]

set_option maxHeartbeats 1500000

theorem trace_large {x : ℝ} (hl : 109/100 ≤ x) (hh : x ≤ 19/10) :
    1/3*(x-1) + (-1/90) ≤ 2/5*loss x := by
  · have H : 1/3*(x-1) + (-1/90) + 0*(x-1)^2 ≤ 2/5*loss x := by
      apply interval_cert (l := 109/100) (h := 19/10) (by norm_num) (by linarith) (by linarith) (by norm_num [loss])
      intro t ht
      have hp : (0:ℝ) ≤ (2824458018463 +
            101215937552543*t +
            2032604362374580*t^2 +
            11191116210450500*t^3 +
            28097905231060000*t^4 +
            36666128506250000*t^5 +
            24422247245800000*t^6 +
            6723228743000000*t^7 +
            126108100000000*t^8) / 900000000000000 := by positivity
      convert hp using 1
      ring
    simpa using H

theorem trace_middle {x : ℝ} (hl : 109/100 ≤ x) (hh : x ≤ 44/25) :
    1/3*(x-1) + (-11/900) ≤ 363/1000*loss x := by
  · have H : 1/3*(x-1) + (-11/900) + 0*(x-1)^2 ≤ 363/1000*loss x := by
      apply interval_cert (l := 109/100) (h := 44/25) (by norm_num) (by linarith) (by linarith) (by norm_num [loss])
      intro t ht
      have hp : (0:ℝ) ≤ (16030558382987 +
            371180594328172*t +
            9657418026485633*t^2 +
            54180754710761888*t^3 +
            133411871138846080*t^4 +
            168419736581790848*t^5 +
            107586457204041728*t^6 +
            27950082781806592*t^7 +
            249977740931072*t^8) / 9000000000000000 := by positivity
      convert hp using 1
      ring
    simpa using H

theorem trace_small {x : ℝ} (hl : 109/100 ≤ x) (hh : x ≤ 33/20) :
    1/3*(x-1) + (-1/75) ≤ 17/50*loss x := by
  · have H : 1/3*(x-1) + (-1/75) + 0*(x-1)^2 ≤ 17/50*loss x := by
      apply interval_cert (l := 109/100) (h := 33/20) (by norm_num) (by linarith) (by linarith) (by norm_num [loss])
      intro t ht
      have hp : (0:ℝ) ≤ (492794751577 +
            4307439186528*t +
            161737799571236*t^2 +
            941106899522160*t^3 +
            2311020598902750*t^4 +
            2881394185320000*t^5 +
            1822540508512500*t^6 +
            481936345350000*t^7 +
            12953167640625*t^8) / 300000000000000 := by positivity
      convert hp using 1
      ring
    simpa using H

theorem five_short {x : ℝ} (hl : 109/100 ≤ x) (hh : x ≤ 33/20) :
    3/10*(x-1) + (-117/10000) ≤ 61/200*loss x := by
  · have H : 3/10*(x-1) + (-117/10000) + 0*(x-1)^2 ≤ 61/200*loss x := by
      apply interval_cert (l := 109/100) (h := 33/20) (by norm_num) (by linarith) (by linarith) (by norm_num [loss])
      intro t ht
      have hp : (0:ℝ) ≤ (8882121106377 +
            54722469718344*t +
            4430065647726012*t^2 +
            26879196460588920*t^3 +
            66674401716861750*t^4 +
            83188045004715000*t^5 +
            52243423376637500*t^6 +
            13440917025325000*t^7 +
            206108098015625*t^8) / 10000000000000000 := by positivity
      convert hp using 1
      ring
    simpa using H

theorem five_long {x : ℝ} (hl : 43/40 ≤ x) (hh : x ≤ 7/4) :
    3/10*(x-1) + (-261/25000) ≤ 13/40*loss x := by
  by_cases h0 : x ≤ 199/160
  · have H : 3/10*(x-1) + (-261/25000) + 0*(x-1)^2 ≤ 13/40*loss x := by
      apply interval_cert (l := 43/40) (h := 199/160) (by norm_num) (by linarith) (by linarith) (by norm_num [loss])
      intro t ht
      have hp : (0:ℝ) ≤ (1569712172285952 +
            743762534289408*t +
            113032480177658880*t^2 +
            768469268037060864*t^3 +
            2057489669332491840*t^4 +
            2866326799458388464*t^5 +
            2214789248626333236*t^6 +
            903752754093928035*t^7 +
            152411473814896863*t^8) / 3355443200000000000 := by positivity
      convert hp using 1
      ring
    simpa using H
  by_cases h1 : x ≤ 113/80
  · have H : 3/10*(x-1) + (-261/25000) + 0*(x-1)^2 ≤ 13/40*loss x := by
      apply interval_cert (l := 199/160) (h := 113/80) (by norm_num) (by linarith) (by linarith) (by norm_num [loss])
      intro t ht
      have hp : (0:ℝ) ≤ (152411473814896863 +
            1534830826944421773*t +
            6632335758579789402*t^2 +
            16076253109241450052*t^3 +
            23931656118713238120*t^4 +
            22424474672196131952*t^5 +
            12924754974759536352*t^6 +
            4190931492330886848*t^7 +
            585331774845429888*t^8) / 3355443200000000000 := by positivity
      convert hp using 1
      ring
    simpa using H
  · have H : 3/10*(x-1) + (-261/25000) + 0*(x-1)^2 ≤ 13/40*loss x := by
      apply interval_cert (l := 113/80) (h := 7/4) (by norm_num) (by linarith) (by linarith) (by norm_num [loss])
      intro t ht
      have hp : (0:ℝ) ≤ (4572904490979921 +
            44266403215847997*t +
            181121128767103356*t^2 +
            406532033361971280*t^3 +
            541467706829976000*t^4 +
            428906932633440000*t^5 +
            187880800464000000*t^6 +
            35692726924800000*t^7 +
            355555584000000*t^8) / 26214400000000000 := by positivity
      convert hp using 1
      ring
    simpa using H

theorem paired_end {x : ℝ} (hl : 27/20 ≤ x) (hh : x ≤ 183/100) :
    1/3*(x-1) + (-19/240) ≤ 57/200*loss x := by
  · have H : 1/3*(x-1) + (-19/240) + 0*(x-1)^2 ≤ 57/200*loss x := by
      apply interval_cert (l := 27/20) (h := 183/100) (by norm_num) (by linarith) (by linarith) (by norm_num [loss])
      intro t ht
      have hp : (0:ℝ) ≤ (152325568921875 +
            1511308476075000*t +
            6411228433912500*t^2 +
            15038999079285000*t^3 +
            21054958186247250*t^4 +
            17616402511246920*t^5 +
            8201386558937076*t^6 +
            1684435997232696*t^7 +
            31247315820915*t^8) / 400000000000000 := by positivity
      convert hp using 1
      ring
    simpa using H

theorem paired_first {x : ℝ} (hl : 109/100 ≤ x) (hh : x ≤ 8/5) :
    5/69*(x-1) + (-1/1104) + 5/23*(x-1)^2 ≤ 57/200*loss x := by
  · have H : 5/69*(x-1) + (-1/1104) + 5/23*(x-1)^2 ≤ 57/200*loss x := by
      apply interval_cert (l := 109/100) (h := 8/5) (by norm_num) (by linarith) (by linarith) (by norm_num [loss])
      intro t ht
      have hp : (0:ℝ) ≤ (1716078306540392 +
            37949233339772050*t +
            311622583909531655*t^2 +
            1210105426231931200*t^3 +
            2560519680305120000*t^4 +
            3113720006303200000*t^5 +
            2143135302272000000*t^6 +
            752582751232000000*t^7 +
            97226468480000000*t^8) / 138000000000000000 := by positivity
      convert hp using 1
      ring
    simpa using H

theorem paired_second {x : ℝ} (hl : 109/100 ≤ x) (hh : x ≤ 27/20) :
    (-5/48)*(x-1) + (-1/384) + 5/8*(x-1)^2 ≤ 57/200*loss x := by
  · have H : (-5/48)*(x-1) + (-1/384) + 5/8*(x-1)^2 ≤ 57/200*loss x := by
      apply interval_cert (l := 109/100) (h := 27/20) (by norm_num) (by linarith) (by linarith) (by norm_num [loss])
      intro t ht
      have hp : (0:ℝ) ≤ (436883328276023 +
            5520798457189250*t +
            29002161149936595*t^2 +
            82761968211189300*t^3 +
            140971293845589375*t^4 +
            147340538095331250*t^5 +
            92444740516828125*t^6 +
            31801697764875000*t^7 +
            4569767067656250*t^8) / 12000000000000000 := by positivity
      convert hp using 1
      ring
    simpa using H

theorem cross_mean {x : ℝ} (hl : 1 ≤ x) (hh : x ≤ 3/2) :
    1*(x-1) + (-1/25) ≤ 1*loss x := by
  by_cases h0 : x ≤ 9/8
  · have H : 1*(x-1) + (-1/25) + 0*(x-1)^2 ≤ 1*loss x := by
      apply interval_cert (l := 1) (h := 9/8) (by norm_num) (by linarith) (by linarith) (by norm_num [loss])
      intro t ht
      have hp : (0:ℝ) ≤ (2097152 +
            11796480*t +
            26804224*t^2 +
            30928896*t^3 +
            18600960*t^4 +
            5749056*t^5 +
            1871840*t^6 +
            1283047*t^7 +
            383303*t^8) / 52428800 := by positivity
      convert hp using 1
      ring
    simpa using H
  by_cases h1 : x ≤ 5/4
  · have H : 1*(x-1) + (-1/25) + 0*(x-1)^2 ≤ 1*loss x := by
      apply interval_cert (l := 9/8) (h := 5/4) (by norm_num) (by linarith) (by linarith) (by norm_num [loss])
      intro t ht
      have hp : (0:ℝ) ≤ (383303 +
            4849801*t +
            26839118*t^2 +
            80656820*t^3 +
            143467000*t^4 +
            155783600*t^5 +
            101642400*t^6 +
            36670400*t^7 +
            5628800*t^8) / 52428800 := by positivity
      convert hp using 1
      ring
    simpa using H
  · have H : 1*(x-1) + (-1/25) + 0*(x-1)^2 ≤ 1*loss x := by
      apply interval_cert (l := 5/4) (h := 3/2) (by norm_num) (by linarith) (by linarith) (by norm_num [loss])
      intro t ht
      have hp : (0:ℝ) ≤ (43975 +
            482425*t +
            2225550*t^2 +
            5635300*t^3 +
            8567000*t^4 +
            7996720*t^5 +
            4456864*t^6 +
            1343168*t^7 +
            164224*t^8) / 409600 := by positivity
      convert hp using 1
      ring
    simpa using H

theorem axis_minorant {x : ℝ} (hl : 33/20 ≤ x) (hh : x ≤ 27/10) :
    1/12*(x-1) + 343/3000 ≤ 57/200*loss x := by
  · have H : 1/12*(x-1) + 343/3000 + 0*(x-1)^2 ≤ 57/200*loss x := by
      apply interval_cert (l := 33/20) (h := 27/10) (by norm_num) (by linarith) (by linarith) (by norm_num [loss])
      intro t ht
      have hp : (0:ℝ) ≤ (9646596777 +
            374406907335*t +
            2917492253634*t^2 +
            10276212285276*t^3 +
            19623019037160*t^4 +
            21148233698256*t^5 +
            12177235670880*t^6 +
            2967053842752*t^7 +
            38513175168*t^8) / 128000000000 := by positivity
      convert hp using 1
      ring
    simpa using H

theorem third_minorant {x : ℝ} (hl : 1 ≤ x) (hh : x ≤ 8/5) :
    1/3*(x-1) + (-113/3000) ≤ 57/200*loss x := by
  · have H : 1/3*(x-1) + (-113/3000) + 0*(x-1)^2 ≤ 57/200*loss x := by
      apply interval_cert (l := 1) (h := 8/5) (by norm_num) (by linarith) (by linarith) (by norm_num [loss])
      intro t ht
      have hp : (0:ℝ) ≤ (1765625 +
            11106250*t +
            47375000*t^2 +
            158837500*t^3 +
            337590500*t^4 +
            408474970*t^5 +
            257757332*t^6 +
            66458104*t^7 +
            388367*t^8) / 46875000 := by positivity
      convert hp using 1
      ring
    simpa using H

theorem third_wide {x : ℝ} (hl : 1 ≤ x) (hh : x ≤ 8/5) :
    1/3*(x-1) + (-7/600) ≤ 221/600*loss x := by
  by_cases h0 : x ≤ 43/40
  · have H : 1/3*(x-1) + (-7/600) + 0*(x-1)^2 ≤ 221/600*loss x := by
      apply interval_cert (l := 1) (h := 43/40) (by norm_num) (by linarith) (by linarith) (by norm_num [loss])
      intro t ht
      have hp : (0:ℝ) ≤ (28672000000 +
            180838400000*t +
            483650560000*t^2 +
            711860864000*t^3 +
            626774752000*t^4 +
            337773704960*t^5 +
            111312534292*t^6 +
            22509190769*t^7 +
            2572313437*t^8) / 2457600000000 := by positivity
      convert hp using 1
      ring
    simpa using H
  by_cases h1 : x ≤ 23/20
  · have H : 1/3*(x-1) + (-7/600) + 0*(x-1)^2 ≤ 221/600*loss x := by
      apply interval_cert (l := 43/40) (h := 23/20) (by norm_num) (by linarith) (by linarith) (by norm_num [loss])
      intro t ht
      have hp : (0:ℝ) ≤ (2572313437 +
            18647824223*t +
            84282968470*t^2 +
            259601101724*t^3 +
            506207394040*t^4 +
            605833288784*t^5 +
            431600739616*t^6 +
            168267218240*t^7 +
            27686017408*t^8) / 2457600000000 := by positivity
      convert hp using 1
      ring
    simpa using H
  by_cases h2 : x ≤ 13/10
  · have H : 1/3*(x-1) + (-7/600) + 0*(x-1)^2 ≤ 221/600*loss x := by
      apply interval_cert (l := 23/20) (h := 13/10) (by norm_num) (by linarith) (by linarith) (by norm_num [loss])
      intro t ht
      have hp : (0:ℝ) ≤ (216297011 +
            2561952979*t +
            12781688900*t^2 +
            35037787252*t^3 +
            57956244320*t^4 +
            59518839952*t^5 +
            37215858368*t^6 +
            12998065600*t^7 +
            1946557184*t^8) / 19200000000 := by positivity
      convert hp using 1
      ring
    simpa using H
  · have H : 1/3*(x-1) + (-7/600) + 0*(x-1)^2 ≤ 221/600*loss x := by
      apply interval_cert (l := 13/10) (h := 8/5) (by norm_num) (by linarith) (by linarith) (by norm_num [loss])
      intro t ht
      have hp : (0:ℝ) ≤ (15207478 +
            161884697*t +
            730289755*t^2 +
            1822787096*t^3 +
            2751858460*t^4 +
            2568728396*t^5 +
            1442074624*t^6 +
            441656960*t^7 +
            55626832*t^8) / 150000000 := by positivity
      convert hp using 1
      ring
    simpa using H

end
end Pure3DLJ6
