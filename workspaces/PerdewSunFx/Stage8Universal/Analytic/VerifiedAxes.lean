import Stage8Universal.Analytic.AxisCertificates
import Stage8Universal.Core.AxisRadial0
import Stage8Universal.Core.AxisRadial1
import Stage8Universal.Core.AxisRadial2
import Stage8Universal.Core.AxisRadial3
import Stage8Universal.Core.AxisRadial4
import Stage8Universal.Core.AxisRadial5
import Stage8Universal.Core.AxisRadial6
import Stage8Universal.Core.AxisRadial7
import Stage8Universal.Core.AxisRadial8
import Stage8Universal.Core.AxisRadial9
import Stage8Universal.Core.AxisRadial10
import Stage8Universal.Core.AxisRadial11
import Stage8Universal.Core.AxisRadial12
import Stage8Universal.Core.AxisRadial13
import Stage8Universal.Core.AxisRadial14
import Stage8Universal.Core.AxisRadial15
import Stage8Universal.Core.AxisRadial16
import Stage8Universal.Core.AxisRadial17
import Stage8Universal.Core.AxisRadial18
import Stage8Universal.Core.AxisRadial19
import Stage8Universal.Core.AxisRadial20
import Stage8Universal.Core.AxisRadial21
import Stage8Universal.Core.AxisRadial22
import Stage8Universal.Core.AxisRadial23
import Stage8Universal.Core.AxisAngular0
import Stage8Universal.Core.AxisAngular1
import Stage8Universal.Core.AxisAngular2
import Stage8Universal.Core.AxisAngular3
import Stage8Universal.Core.AxisAngular4
import Stage8Universal.Core.AxisAngular5
import Stage8Universal.Core.AxisAngular6
import Stage8Universal.Core.AxisAngular7
import Stage8Universal.Core.AxisAngular8
import Stage8Universal.Core.AxisAngular9
import Stage8Universal.Core.AxisAngular10
import Stage8Universal.Core.AxisAngular11
import Stage8Universal.Core.AxisAngular12
import Stage8Universal.Core.AxisAngular13
import Stage8Universal.Core.AxisAngular14
import Stage8Universal.Core.AxisAngular15
import Stage8Universal.Core.AxisAngular16
import Stage8Universal.Core.AxisAngular17
import Stage8Universal.Core.AxisAngular18
import Stage8Universal.Core.AxisAngular19
import Stage8Universal.Core.AxisAngular20
import Stage8Universal.Core.AxisAngular21
import Stage8Universal.Core.AxisAngular22
import Stage8Universal.Core.AxisAngular23
import Stage8Universal.Core.AxisAngular24

namespace Stage8Universal.D128.Basis.AxisCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem all_radial (i : ℕ) (hi : i < 24) : RadialCertificate i := by
  interval_cases i
  · exact radial_certificate 0 xr0 xl0
  · exact radial_certificate 1 xr1 xl1
  · exact radial_certificate 2 xr2 xl2
  · exact radial_certificate 3 xr3 xl3
  · exact radial_certificate 4 xr4 xl4
  · exact radial_certificate 5 xr5 xl5
  · exact radial_certificate 6 xr6 xl6
  · exact radial_certificate 7 xr7 xl7
  · exact radial_certificate 8 xr8 xl8
  · exact radial_certificate 9 xr9 xl9
  · exact radial_certificate 10 xr10 xl10
  · exact radial_certificate 11 xr11 xl11
  · exact radial_certificate 12 xr12 xl12
  · exact radial_certificate 13 xr13 xl13
  · exact radial_certificate 14 xr14 xl14
  · exact radial_certificate 15 xr15 xl15
  · exact radial_certificate 16 xr16 xl16
  · exact radial_certificate 17 xr17 xl17
  · exact radial_certificate 18 xr18 xl18
  · exact radial_certificate 19 xr19 xl19
  · exact radial_certificate 20 xr20 xl20
  · exact radial_certificate 21 xr21 xl21
  · exact radial_certificate 22 xr22 xl22
  · exact radial_certificate 23 xr23 xl23

theorem all_angular (j : ℕ) (hj : j < 50) : AngularCertificate j := by
  interval_cases j
  · exact angular_certificate 0 yr0 yl0 mid0
  · exact angular_certificate 1 yr1 yl1 mid1
  · exact angular_certificate 2 yr2 yl2 mid2
  · exact angular_certificate 3 yr3 yl3 mid3
  · exact angular_certificate 4 yr4 yl4 mid4
  · exact angular_certificate 5 yr5 yl5 mid5
  · exact angular_certificate 6 yr6 yl6 mid6
  · exact angular_certificate 7 yr7 yl7 mid7
  · exact angular_certificate 8 yr8 yl8 mid8
  · exact angular_certificate 9 yr9 yl9 mid9
  · exact angular_certificate 10 yr10 yl10 mid10
  · exact angular_certificate 11 yr11 yl11 mid11
  · exact angular_certificate 12 yr12 yl12 mid12
  · exact angular_certificate 13 yr13 yl13 mid13
  · exact angular_certificate 14 yr14 yl14 mid14
  · exact angular_certificate 15 yr15 yl15 mid15
  · exact angular_certificate 16 yr16 yl16 mid16
  · exact angular_certificate 17 yr17 yl17 mid17
  · exact angular_certificate 18 yr18 yl18 mid18
  · exact angular_certificate 19 yr19 yl19 mid19
  · exact angular_certificate 20 yr20 yl20 mid20
  · exact angular_certificate 21 yr21 yl21 mid21
  · exact angular_certificate 22 yr22 yl22 mid22
  · exact angular_certificate 23 yr23 yl23 mid23
  · exact angular_certificate 24 yr24 yl24 mid24
  · exact angular_certificate 25 yr0 yl25 mid25
  · exact angular_certificate 26 yr1 yl26 mid26
  · exact angular_certificate 27 yr2 yl27 mid27
  · exact angular_certificate 28 yr3 yl28 mid28
  · exact angular_certificate 29 yr4 yl29 mid29
  · exact angular_certificate 30 yr5 yl30 mid30
  · exact angular_certificate 31 yr6 yl31 mid31
  · exact angular_certificate 32 yr7 yl32 mid32
  · exact angular_certificate 33 yr8 yl33 mid33
  · exact angular_certificate 34 yr9 yl34 mid34
  · exact angular_certificate 35 yr10 yl35 mid35
  · exact angular_certificate 36 yr11 yl36 mid36
  · exact angular_certificate 37 yr12 yl37 mid37
  · exact angular_certificate 38 yr13 yl38 mid38
  · exact angular_certificate 39 yr14 yl39 mid39
  · exact angular_certificate 40 yr15 yl40 mid40
  · exact angular_certificate 41 yr16 yl41 mid41
  · exact angular_certificate 42 yr17 yl42 mid42
  · exact angular_certificate 43 yr18 yl43 mid43
  · exact angular_certificate 44 yr19 yl44 mid44
  · exact angular_certificate 45 yr20 yl45 mid45
  · exact angular_certificate 46 yr21 yl46 mid46
  · exact angular_certificate 47 yr22 yl47 mid47
  · exact angular_certificate 48 yr23 yl48 mid48
  · exact angular_certificate 49 yr24 yl49 mid49

end Stage8Universal.D128.Basis.AxisCheck
