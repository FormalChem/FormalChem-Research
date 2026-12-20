import Stage7CClosure.AdaptiveHermite
import Stage7CClosure.AdaptiveBounds
import Stage7CClosure.AdaptiveRange00
import Stage7CClosure.AdaptiveRange01
import Stage7CClosure.AdaptiveRange02
import Stage7CClosure.AdaptiveRange03
import Stage7CClosure.AdaptiveRange04
import Stage7CClosure.AdaptiveRange05
import Stage7CClosure.AdaptiveRange06
import Stage7CClosure.AdaptiveRange07
import Stage7CClosure.AdaptiveRange08
import Stage7CClosure.AdaptiveRange09
import Stage7CClosure.AdaptiveRange10
import Stage7CClosure.AdaptiveRange11
import Stage7CClosure.AdaptiveRange12
import Stage7CClosure.AdaptiveRange13
import Stage7CClosure.AdaptiveRange14

noncomputable section
namespace Stage7C.Adaptive
open Signed Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768


theorem mid {t u : ℝ} (ht : 0 < t)
    (hl : val ↑(0:ℕ) ≤ t*u)
    (hr : t*u ≤ val ↑(57848002376559538788773683263400595947:ℕ)) : Ebound t u 760 := by
  rcases le_total (t*u) (val ↑(4459740700865819502150987605000754179:ℕ)) with h|h
  · exact leadE coefficients_ok mid0 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(6550775845594986360133424567668969838:ℕ)) with h|h
  · exact leadE coefficients_ok mid1 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(8247083444695864600498346985716334372:ℕ)) with h|h
  · exact leadE coefficients_ok mid2 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(9806937814661446517014456186183559854:ℕ)) with h|h
  · exact leadE coefficients_ok mid3 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(11307242770415864202424474830350225898:ℕ)) with h|h
  · exact leadE coefficients_ok mid4 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(12785089089953499949245910750426395240:ℕ)) with h|h
  · exact leadE coefficients_ok mid5 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(14263275691858056634530810045109996351:ℕ)) with h|h
  · exact leadE coefficients_ok mid6 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(15770046012583972150746632806817865991:ℕ)) with h|h
  · exact leadE coefficients_ok mid7 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(17306080616865088374820305784764867698:ℕ)) with h|h
  · exact leadE coefficients_ok mid8 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(18886351928845926599144217461677999272:ℕ)) with h|h
  · exact leadE coefficients_ok mid9 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(20489422159410467700520175237289059316:ℕ)) with h|h
  · exact leadE coefficients_ok mid10 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(22103381425716478832726961000337935943:ℕ)) with h|h
  · exact leadE coefficients_ok mid11 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(23736056222203141580424232366795559821:ℕ)) with h|h
  · exact leadE coefficients_ok mid12 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(25416370550058735713006376178293631250:ℕ)) with h|h
  · exact leadE coefficients_ok mid13 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(27168824739701568799842755406567237539:ℕ)) with h|h
  · exact leadE coefficients_ok mid14 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(29016557992082264656448879524921738927:ℕ)) with h|h
  · exact leadE coefficients_ok mid15 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(30972160754776898005972893393832110838:ℕ)) with h|h
  · exact leadE coefficients_ok mid16 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(33044480369325413248464844753091579246:ℕ)) with h|h
  · exact leadE coefficients_ok mid17 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(35235218247562415076242050475737302991:ℕ)) with h|h
  · exact leadE coefficients_ok mid18 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(37549818907358638504719924555488190365:ℕ)) with h|h
  · exact leadE coefficients_ok mid19 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(40013463243866232980194756713294192216:ℕ)) with h|h
  · exact leadE coefficients_ok mid20 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(42633637469157459148862741190518807445:ℕ)) with h|h
  · exact leadE coefficients_ok mid21 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(45453897726198197134047189936913302381:ℕ)) with h|h
  · exact leadE coefficients_ok mid22 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(48578030136899333167104432207744366331:ℕ)) with h|h
  · exact leadE coefficients_ok mid23 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(52086001057487287786948361035758464822:ℕ)) with h|h
  · exact leadE coefficients_ok mid24 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(56168368613437786533118466201117388055:ℕ)) with h|h
  · exact leadE coefficients_ok mid25 ht ⟨hl,h⟩
  have hl := h
  exact leadE coefficients_ok mid26 ht ⟨hl,hr⟩

theorem long {t u : ℝ} (ht : 0 < t)
    (hl : val ↑(57848002376559538788773683263400595947:ℕ) ≤ t*u)
    (hr : t*u ≤ val ↑(1565298887836316931931523194186133772697:ℕ)) : Ebound t u 145 := by
  rcases le_total (t*u) (val ↑(58999858188586915487597206309557131343:ℕ)) with h|h
  · exact leadE coefficients_ok long0 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(60234402615776080233042329385319586414:ℕ)) with h|h
  · exact leadE coefficients_ok long1 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(61571372035408447455989928217919003717:ℕ)) with h|h
  · exact leadE coefficients_ok long2 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(63037308472103850356590146026735061172:ℕ)) with h|h
  · exact leadE coefficients_ok long3 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(64665219315453619965798930148688640295:ℕ)) with h|h
  · exact leadE coefficients_ok long4 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(66481986872444510422229887177766850776:ℕ)) with h|h
  · exact leadE coefficients_ok long5 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(68521979662135536510692817949320301204:ℕ)) with h|h
  · exact leadE coefficients_ok long6 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(70796767285002010138945477200001671698:ℕ)) with h|h
  · exact leadE coefficients_ok long7 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(73351607295844416122628493752599387429:ℕ)) with h|h
  · exact leadE coefficients_ok long8 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(76236861484967053354334447049013350094:ℕ)) with h|h
  · exact leadE coefficients_ok long9 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(79498127689537327588167429286639416633:ℕ)) with h|h
  · exact leadE coefficients_ok long10 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(83160927087074309208887193561034969661:ℕ)) with h|h
  · exact leadE coefficients_ok long11 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(87240912666456361385813055104141870516:ℕ)) with h|h
  · exact leadE coefficients_ok long12 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(91748973463424954149775841903397935782:ℕ)) with h|h
  · exact leadE coefficients_ok long13 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(96725603079643679177927695537087545874:ℕ)) with h|h
  · exact leadE coefficients_ok long14 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(102309636720816279363361672845042862224:ℕ)) with h|h
  · exact leadE coefficients_ok long15 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(108717834254671392507303943452197921182:ℕ)) with h|h
  · exact leadE coefficients_ok long16 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(116299325389669901473267929705777716933:ℕ)) with h|h
  · exact leadE coefficients_ok long17 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(125739438812790576326668868065149830656:ℕ)) with h|h
  · exact leadE coefficients_ok long18 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(138513298584635685306620487453530977546:ℕ)) with h|h
  · exact leadE coefficients_ok long19 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(157205689564336676981590581388972868937:ℕ)) with h|h
  · exact leadE coefficients_ok long20 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(185866652482986560943720234449128410084:ℕ)) with h|h
  · exact leadE coefficients_ok long21 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(225364928223334493090231442006770905228:ℕ)) with h|h
  · exact leadE coefficients_ok long22 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(278563992903020170591168501383438683871:ℕ)) with h|h
  · exact leadE coefficients_ok long23 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(367875523772190442527156190973802863954:ℕ)) with h|h
  · exact leadE coefficients_ok long24 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(544277562501638021048106124091824073005:ℕ)) with h|h
  · exact leadE coefficients_ok long25 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(844106821360648399036491294817496247715:ℕ)) with h|h
  · exact leadE coefficients_ok long26 ht ⟨hl,h⟩
  have hl := h
  rcases le_total (t*u) (val ↑(1428000397301588996939466954081134207666:ℕ)) with h|h
  · exact leadE coefficients_ok long27 ht ⟨hl,h⟩
  have hl := h
  exact leadE coefficients_ok long28 ht ⟨hl,hr⟩

theorem wide {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hr : t*u ≤ val ↑(1565298887836316931931523194186133772697:ℕ)) : Ebound t u 760 := by
  rcases le_total (t*u) (val ↑(57848002376559538788773683263400595947:ℕ)) with h|h
  · exact mid ht (by simpa [val] using (mul_pos ht hu).le) h
  · exact (long ht h hr).trans (mul_le_mul_of_nonneg_right
      (by norm_num : ((145:ℕ):ℝ) ≤ ↑(760:ℕ)) (by positivity))

end Stage7C.Adaptive
