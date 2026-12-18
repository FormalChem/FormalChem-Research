import BoxFirstAxisPBetaPart0
import BoxFirstAxisPBetaPart1
import BoxFirstAxisPBetaPart2
import BoxFirstAxisPBetaPart3
import BoxFirstAxisPBetaPart4
import BoxFirstAxisPBetaPart5
import BoxFirstAxisPBetaPart6
import BoxFirstAxisPBetaPart7
import BoxFirstAxisPBetaPart8
import BoxFirstAxisPBetaPart9
import BoxFirstAxisPBetaPart10
import BoxFirstAxisPBetaPart11
import BoxFirstAxisPBetaPart12
import BoxFirstAxisPBetaPart13
import BoxFirstAxisPBetaPart14
import BoxFirstAxisPBetaPart15
import BoxFirstAxisPBetaPart16
import BoxFirstAxisPBetaPart17
import BoxFirstAxisPQPart0
import BoxFirstAxisPQPart1
import BoxInputPData

namespace RefinedBMV.AllNCubic.Interior

set_option maxRecDepth 40000
set_option maxHeartbeats 0

def BoxFirstAxisPBetaLabels : List BoxQLabel := [BoxFirstAxisPBeta0Label, BoxFirstAxisPBeta1Label, BoxFirstAxisPBeta2Label, BoxFirstAxisPBeta3Label, BoxFirstAxisPBeta4Label, BoxFirstAxisPBeta5Label, BoxFirstAxisPBeta6Label, BoxFirstAxisPBeta7Label, BoxFirstAxisPBeta8Label, BoxFirstAxisPBeta9Label, BoxFirstAxisPBeta10Label, BoxFirstAxisPBeta11Label, BoxFirstAxisPBeta12Label, BoxFirstAxisPBeta13Label, BoxFirstAxisPBeta14Label, BoxFirstAxisPBeta15Label, BoxFirstAxisPBeta16Label, BoxFirstAxisPBeta17Label, BoxFirstAxisPBeta18Label, BoxFirstAxisPBeta19Label, BoxFirstAxisPBeta20Label, BoxFirstAxisPBeta21Label, BoxFirstAxisPBeta22Label, BoxFirstAxisPBeta23Label, BoxFirstAxisPBeta24Label, BoxFirstAxisPBeta25Label, BoxFirstAxisPBeta26Label, BoxFirstAxisPBeta27Label, BoxFirstAxisPBeta28Label, BoxFirstAxisPBeta29Label, BoxFirstAxisPBeta30Label, BoxFirstAxisPBeta31Label, BoxFirstAxisPBeta32Label, BoxFirstAxisPBeta33Label, BoxFirstAxisPBeta34Label, BoxFirstAxisPBeta35Label, BoxFirstAxisPBeta36Label, BoxFirstAxisPBeta37Label, BoxFirstAxisPBeta38Label, BoxFirstAxisPBeta39Label, BoxFirstAxisPBeta40Label, BoxFirstAxisPBeta41Label, BoxFirstAxisPBeta42Label, BoxFirstAxisPBeta43Label, BoxFirstAxisPBeta44Label, BoxFirstAxisPBeta45Label, BoxFirstAxisPBeta46Label, BoxFirstAxisPBeta47Label, BoxFirstAxisPBeta48Label, BoxFirstAxisPBeta49Label, BoxFirstAxisPBeta50Label, BoxFirstAxisPBeta51Label, BoxFirstAxisPBeta52Label, BoxFirstAxisPBeta53Label, BoxFirstAxisPBeta54Label, BoxFirstAxisPBeta55Label, BoxFirstAxisPBeta56Label, BoxFirstAxisPBeta57Label, BoxFirstAxisPBeta58Label, BoxFirstAxisPBeta59Label, BoxFirstAxisPBeta60Label, BoxFirstAxisPBeta61Label, BoxFirstAxisPBeta62Label, BoxFirstAxisPBeta63Label, BoxFirstAxisPBeta64Label, BoxFirstAxisPBeta65Label, BoxFirstAxisPBeta66Label, BoxFirstAxisPBeta67Label, BoxFirstAxisPBeta68Label, BoxFirstAxisPBeta69Label, BoxFirstAxisPBeta70Label, BoxFirstAxisPBeta71Label, BoxFirstAxisPBeta72Label, BoxFirstAxisPBeta73Label, BoxFirstAxisPBeta74Label, BoxFirstAxisPBeta75Label, BoxFirstAxisPBeta76Label, BoxFirstAxisPBeta77Label, BoxFirstAxisPBeta78Label, BoxFirstAxisPBeta79Label, BoxFirstAxisPBeta80Label, BoxFirstAxisPBeta81Label, BoxFirstAxisPBeta82Label, BoxFirstAxisPBeta83Label, BoxFirstAxisPBeta84Label, BoxFirstAxisPBeta85Label, BoxFirstAxisPBeta86Label, BoxFirstAxisPBeta87Label, BoxFirstAxisPBeta88Label, BoxFirstAxisPBeta89Label, BoxFirstAxisPBeta90Label, BoxFirstAxisPBeta91Label, BoxFirstAxisPBeta92Label, BoxFirstAxisPBeta93Label, BoxFirstAxisPBeta94Label, BoxFirstAxisPBeta95Label, BoxFirstAxisPBeta96Label, BoxFirstAxisPBeta97Label, BoxFirstAxisPBeta98Label, BoxFirstAxisPBeta99Label, BoxFirstAxisPBeta100Label, BoxFirstAxisPBeta101Label, BoxFirstAxisPBeta102Label, BoxFirstAxisPBeta103Label]
theorem BoxFirstAxisPBetaLabelsCover : ∀ a ∈ boxInputP, a.bLabel ∈ BoxFirstAxisPBetaLabels := by decide +kernel
def BoxFirstAxisPBetaV (a : BoxQLabel) : Array Int :=
  if a = BoxFirstAxisPBeta0Label then BoxFirstAxisPBeta0V else
  if a = BoxFirstAxisPBeta1Label then BoxFirstAxisPBeta1V else
  if a = BoxFirstAxisPBeta2Label then BoxFirstAxisPBeta2V else
  if a = BoxFirstAxisPBeta3Label then BoxFirstAxisPBeta3V else
  if a = BoxFirstAxisPBeta4Label then BoxFirstAxisPBeta4V else
  if a = BoxFirstAxisPBeta5Label then BoxFirstAxisPBeta5V else
  if a = BoxFirstAxisPBeta6Label then BoxFirstAxisPBeta6V else
  if a = BoxFirstAxisPBeta7Label then BoxFirstAxisPBeta7V else
  if a = BoxFirstAxisPBeta8Label then BoxFirstAxisPBeta8V else
  if a = BoxFirstAxisPBeta9Label then BoxFirstAxisPBeta9V else
  if a = BoxFirstAxisPBeta10Label then BoxFirstAxisPBeta10V else
  if a = BoxFirstAxisPBeta11Label then BoxFirstAxisPBeta11V else
  if a = BoxFirstAxisPBeta12Label then BoxFirstAxisPBeta12V else
  if a = BoxFirstAxisPBeta13Label then BoxFirstAxisPBeta13V else
  if a = BoxFirstAxisPBeta14Label then BoxFirstAxisPBeta14V else
  if a = BoxFirstAxisPBeta15Label then BoxFirstAxisPBeta15V else
  if a = BoxFirstAxisPBeta16Label then BoxFirstAxisPBeta16V else
  if a = BoxFirstAxisPBeta17Label then BoxFirstAxisPBeta17V else
  if a = BoxFirstAxisPBeta18Label then BoxFirstAxisPBeta18V else
  if a = BoxFirstAxisPBeta19Label then BoxFirstAxisPBeta19V else
  if a = BoxFirstAxisPBeta20Label then BoxFirstAxisPBeta20V else
  if a = BoxFirstAxisPBeta21Label then BoxFirstAxisPBeta21V else
  if a = BoxFirstAxisPBeta22Label then BoxFirstAxisPBeta22V else
  if a = BoxFirstAxisPBeta23Label then BoxFirstAxisPBeta23V else
  if a = BoxFirstAxisPBeta24Label then BoxFirstAxisPBeta24V else
  if a = BoxFirstAxisPBeta25Label then BoxFirstAxisPBeta25V else
  if a = BoxFirstAxisPBeta26Label then BoxFirstAxisPBeta26V else
  if a = BoxFirstAxisPBeta27Label then BoxFirstAxisPBeta27V else
  if a = BoxFirstAxisPBeta28Label then BoxFirstAxisPBeta28V else
  if a = BoxFirstAxisPBeta29Label then BoxFirstAxisPBeta29V else
  if a = BoxFirstAxisPBeta30Label then BoxFirstAxisPBeta30V else
  if a = BoxFirstAxisPBeta31Label then BoxFirstAxisPBeta31V else
  if a = BoxFirstAxisPBeta32Label then BoxFirstAxisPBeta32V else
  if a = BoxFirstAxisPBeta33Label then BoxFirstAxisPBeta33V else
  if a = BoxFirstAxisPBeta34Label then BoxFirstAxisPBeta34V else
  if a = BoxFirstAxisPBeta35Label then BoxFirstAxisPBeta35V else
  if a = BoxFirstAxisPBeta36Label then BoxFirstAxisPBeta36V else
  if a = BoxFirstAxisPBeta37Label then BoxFirstAxisPBeta37V else
  if a = BoxFirstAxisPBeta38Label then BoxFirstAxisPBeta38V else
  if a = BoxFirstAxisPBeta39Label then BoxFirstAxisPBeta39V else
  if a = BoxFirstAxisPBeta40Label then BoxFirstAxisPBeta40V else
  if a = BoxFirstAxisPBeta41Label then BoxFirstAxisPBeta41V else
  if a = BoxFirstAxisPBeta42Label then BoxFirstAxisPBeta42V else
  if a = BoxFirstAxisPBeta43Label then BoxFirstAxisPBeta43V else
  if a = BoxFirstAxisPBeta44Label then BoxFirstAxisPBeta44V else
  if a = BoxFirstAxisPBeta45Label then BoxFirstAxisPBeta45V else
  if a = BoxFirstAxisPBeta46Label then BoxFirstAxisPBeta46V else
  if a = BoxFirstAxisPBeta47Label then BoxFirstAxisPBeta47V else
  if a = BoxFirstAxisPBeta48Label then BoxFirstAxisPBeta48V else
  if a = BoxFirstAxisPBeta49Label then BoxFirstAxisPBeta49V else
  if a = BoxFirstAxisPBeta50Label then BoxFirstAxisPBeta50V else
  if a = BoxFirstAxisPBeta51Label then BoxFirstAxisPBeta51V else
  if a = BoxFirstAxisPBeta52Label then BoxFirstAxisPBeta52V else
  if a = BoxFirstAxisPBeta53Label then BoxFirstAxisPBeta53V else
  if a = BoxFirstAxisPBeta54Label then BoxFirstAxisPBeta54V else
  if a = BoxFirstAxisPBeta55Label then BoxFirstAxisPBeta55V else
  if a = BoxFirstAxisPBeta56Label then BoxFirstAxisPBeta56V else
  if a = BoxFirstAxisPBeta57Label then BoxFirstAxisPBeta57V else
  if a = BoxFirstAxisPBeta58Label then BoxFirstAxisPBeta58V else
  if a = BoxFirstAxisPBeta59Label then BoxFirstAxisPBeta59V else
  if a = BoxFirstAxisPBeta60Label then BoxFirstAxisPBeta60V else
  if a = BoxFirstAxisPBeta61Label then BoxFirstAxisPBeta61V else
  if a = BoxFirstAxisPBeta62Label then BoxFirstAxisPBeta62V else
  if a = BoxFirstAxisPBeta63Label then BoxFirstAxisPBeta63V else
  if a = BoxFirstAxisPBeta64Label then BoxFirstAxisPBeta64V else
  if a = BoxFirstAxisPBeta65Label then BoxFirstAxisPBeta65V else
  if a = BoxFirstAxisPBeta66Label then BoxFirstAxisPBeta66V else
  if a = BoxFirstAxisPBeta67Label then BoxFirstAxisPBeta67V else
  if a = BoxFirstAxisPBeta68Label then BoxFirstAxisPBeta68V else
  if a = BoxFirstAxisPBeta69Label then BoxFirstAxisPBeta69V else
  if a = BoxFirstAxisPBeta70Label then BoxFirstAxisPBeta70V else
  if a = BoxFirstAxisPBeta71Label then BoxFirstAxisPBeta71V else
  if a = BoxFirstAxisPBeta72Label then BoxFirstAxisPBeta72V else
  if a = BoxFirstAxisPBeta73Label then BoxFirstAxisPBeta73V else
  if a = BoxFirstAxisPBeta74Label then BoxFirstAxisPBeta74V else
  if a = BoxFirstAxisPBeta75Label then BoxFirstAxisPBeta75V else
  if a = BoxFirstAxisPBeta76Label then BoxFirstAxisPBeta76V else
  if a = BoxFirstAxisPBeta77Label then BoxFirstAxisPBeta77V else
  if a = BoxFirstAxisPBeta78Label then BoxFirstAxisPBeta78V else
  if a = BoxFirstAxisPBeta79Label then BoxFirstAxisPBeta79V else
  if a = BoxFirstAxisPBeta80Label then BoxFirstAxisPBeta80V else
  if a = BoxFirstAxisPBeta81Label then BoxFirstAxisPBeta81V else
  if a = BoxFirstAxisPBeta82Label then BoxFirstAxisPBeta82V else
  if a = BoxFirstAxisPBeta83Label then BoxFirstAxisPBeta83V else
  if a = BoxFirstAxisPBeta84Label then BoxFirstAxisPBeta84V else
  if a = BoxFirstAxisPBeta85Label then BoxFirstAxisPBeta85V else
  if a = BoxFirstAxisPBeta86Label then BoxFirstAxisPBeta86V else
  if a = BoxFirstAxisPBeta87Label then BoxFirstAxisPBeta87V else
  if a = BoxFirstAxisPBeta88Label then BoxFirstAxisPBeta88V else
  if a = BoxFirstAxisPBeta89Label then BoxFirstAxisPBeta89V else
  if a = BoxFirstAxisPBeta90Label then BoxFirstAxisPBeta90V else
  if a = BoxFirstAxisPBeta91Label then BoxFirstAxisPBeta91V else
  if a = BoxFirstAxisPBeta92Label then BoxFirstAxisPBeta92V else
  if a = BoxFirstAxisPBeta93Label then BoxFirstAxisPBeta93V else
  if a = BoxFirstAxisPBeta94Label then BoxFirstAxisPBeta94V else
  if a = BoxFirstAxisPBeta95Label then BoxFirstAxisPBeta95V else
  if a = BoxFirstAxisPBeta96Label then BoxFirstAxisPBeta96V else
  if a = BoxFirstAxisPBeta97Label then BoxFirstAxisPBeta97V else
  if a = BoxFirstAxisPBeta98Label then BoxFirstAxisPBeta98V else
  if a = BoxFirstAxisPBeta99Label then BoxFirstAxisPBeta99V else
  if a = BoxFirstAxisPBeta100Label then BoxFirstAxisPBeta100V else
  if a = BoxFirstAxisPBeta101Label then BoxFirstAxisPBeta101V else
  if a = BoxFirstAxisPBeta102Label then BoxFirstAxisPBeta102V else
  BoxFirstAxisPBeta103V

def BoxFirstAxisPBetaM (a : BoxQLabel) : Array Int :=
  if a = BoxFirstAxisPBeta0Label then BoxFirstAxisPBeta0M else
  if a = BoxFirstAxisPBeta1Label then BoxFirstAxisPBeta1M else
  if a = BoxFirstAxisPBeta2Label then BoxFirstAxisPBeta2M else
  if a = BoxFirstAxisPBeta3Label then BoxFirstAxisPBeta3M else
  if a = BoxFirstAxisPBeta4Label then BoxFirstAxisPBeta4M else
  if a = BoxFirstAxisPBeta5Label then BoxFirstAxisPBeta5M else
  if a = BoxFirstAxisPBeta6Label then BoxFirstAxisPBeta6M else
  if a = BoxFirstAxisPBeta7Label then BoxFirstAxisPBeta7M else
  if a = BoxFirstAxisPBeta8Label then BoxFirstAxisPBeta8M else
  if a = BoxFirstAxisPBeta9Label then BoxFirstAxisPBeta9M else
  if a = BoxFirstAxisPBeta10Label then BoxFirstAxisPBeta10M else
  if a = BoxFirstAxisPBeta11Label then BoxFirstAxisPBeta11M else
  if a = BoxFirstAxisPBeta12Label then BoxFirstAxisPBeta12M else
  if a = BoxFirstAxisPBeta13Label then BoxFirstAxisPBeta13M else
  if a = BoxFirstAxisPBeta14Label then BoxFirstAxisPBeta14M else
  if a = BoxFirstAxisPBeta15Label then BoxFirstAxisPBeta15M else
  if a = BoxFirstAxisPBeta16Label then BoxFirstAxisPBeta16M else
  if a = BoxFirstAxisPBeta17Label then BoxFirstAxisPBeta17M else
  if a = BoxFirstAxisPBeta18Label then BoxFirstAxisPBeta18M else
  if a = BoxFirstAxisPBeta19Label then BoxFirstAxisPBeta19M else
  if a = BoxFirstAxisPBeta20Label then BoxFirstAxisPBeta20M else
  if a = BoxFirstAxisPBeta21Label then BoxFirstAxisPBeta21M else
  if a = BoxFirstAxisPBeta22Label then BoxFirstAxisPBeta22M else
  if a = BoxFirstAxisPBeta23Label then BoxFirstAxisPBeta23M else
  if a = BoxFirstAxisPBeta24Label then BoxFirstAxisPBeta24M else
  if a = BoxFirstAxisPBeta25Label then BoxFirstAxisPBeta25M else
  if a = BoxFirstAxisPBeta26Label then BoxFirstAxisPBeta26M else
  if a = BoxFirstAxisPBeta27Label then BoxFirstAxisPBeta27M else
  if a = BoxFirstAxisPBeta28Label then BoxFirstAxisPBeta28M else
  if a = BoxFirstAxisPBeta29Label then BoxFirstAxisPBeta29M else
  if a = BoxFirstAxisPBeta30Label then BoxFirstAxisPBeta30M else
  if a = BoxFirstAxisPBeta31Label then BoxFirstAxisPBeta31M else
  if a = BoxFirstAxisPBeta32Label then BoxFirstAxisPBeta32M else
  if a = BoxFirstAxisPBeta33Label then BoxFirstAxisPBeta33M else
  if a = BoxFirstAxisPBeta34Label then BoxFirstAxisPBeta34M else
  if a = BoxFirstAxisPBeta35Label then BoxFirstAxisPBeta35M else
  if a = BoxFirstAxisPBeta36Label then BoxFirstAxisPBeta36M else
  if a = BoxFirstAxisPBeta37Label then BoxFirstAxisPBeta37M else
  if a = BoxFirstAxisPBeta38Label then BoxFirstAxisPBeta38M else
  if a = BoxFirstAxisPBeta39Label then BoxFirstAxisPBeta39M else
  if a = BoxFirstAxisPBeta40Label then BoxFirstAxisPBeta40M else
  if a = BoxFirstAxisPBeta41Label then BoxFirstAxisPBeta41M else
  if a = BoxFirstAxisPBeta42Label then BoxFirstAxisPBeta42M else
  if a = BoxFirstAxisPBeta43Label then BoxFirstAxisPBeta43M else
  if a = BoxFirstAxisPBeta44Label then BoxFirstAxisPBeta44M else
  if a = BoxFirstAxisPBeta45Label then BoxFirstAxisPBeta45M else
  if a = BoxFirstAxisPBeta46Label then BoxFirstAxisPBeta46M else
  if a = BoxFirstAxisPBeta47Label then BoxFirstAxisPBeta47M else
  if a = BoxFirstAxisPBeta48Label then BoxFirstAxisPBeta48M else
  if a = BoxFirstAxisPBeta49Label then BoxFirstAxisPBeta49M else
  if a = BoxFirstAxisPBeta50Label then BoxFirstAxisPBeta50M else
  if a = BoxFirstAxisPBeta51Label then BoxFirstAxisPBeta51M else
  if a = BoxFirstAxisPBeta52Label then BoxFirstAxisPBeta52M else
  if a = BoxFirstAxisPBeta53Label then BoxFirstAxisPBeta53M else
  if a = BoxFirstAxisPBeta54Label then BoxFirstAxisPBeta54M else
  if a = BoxFirstAxisPBeta55Label then BoxFirstAxisPBeta55M else
  if a = BoxFirstAxisPBeta56Label then BoxFirstAxisPBeta56M else
  if a = BoxFirstAxisPBeta57Label then BoxFirstAxisPBeta57M else
  if a = BoxFirstAxisPBeta58Label then BoxFirstAxisPBeta58M else
  if a = BoxFirstAxisPBeta59Label then BoxFirstAxisPBeta59M else
  if a = BoxFirstAxisPBeta60Label then BoxFirstAxisPBeta60M else
  if a = BoxFirstAxisPBeta61Label then BoxFirstAxisPBeta61M else
  if a = BoxFirstAxisPBeta62Label then BoxFirstAxisPBeta62M else
  if a = BoxFirstAxisPBeta63Label then BoxFirstAxisPBeta63M else
  if a = BoxFirstAxisPBeta64Label then BoxFirstAxisPBeta64M else
  if a = BoxFirstAxisPBeta65Label then BoxFirstAxisPBeta65M else
  if a = BoxFirstAxisPBeta66Label then BoxFirstAxisPBeta66M else
  if a = BoxFirstAxisPBeta67Label then BoxFirstAxisPBeta67M else
  if a = BoxFirstAxisPBeta68Label then BoxFirstAxisPBeta68M else
  if a = BoxFirstAxisPBeta69Label then BoxFirstAxisPBeta69M else
  if a = BoxFirstAxisPBeta70Label then BoxFirstAxisPBeta70M else
  if a = BoxFirstAxisPBeta71Label then BoxFirstAxisPBeta71M else
  if a = BoxFirstAxisPBeta72Label then BoxFirstAxisPBeta72M else
  if a = BoxFirstAxisPBeta73Label then BoxFirstAxisPBeta73M else
  if a = BoxFirstAxisPBeta74Label then BoxFirstAxisPBeta74M else
  if a = BoxFirstAxisPBeta75Label then BoxFirstAxisPBeta75M else
  if a = BoxFirstAxisPBeta76Label then BoxFirstAxisPBeta76M else
  if a = BoxFirstAxisPBeta77Label then BoxFirstAxisPBeta77M else
  if a = BoxFirstAxisPBeta78Label then BoxFirstAxisPBeta78M else
  if a = BoxFirstAxisPBeta79Label then BoxFirstAxisPBeta79M else
  if a = BoxFirstAxisPBeta80Label then BoxFirstAxisPBeta80M else
  if a = BoxFirstAxisPBeta81Label then BoxFirstAxisPBeta81M else
  if a = BoxFirstAxisPBeta82Label then BoxFirstAxisPBeta82M else
  if a = BoxFirstAxisPBeta83Label then BoxFirstAxisPBeta83M else
  if a = BoxFirstAxisPBeta84Label then BoxFirstAxisPBeta84M else
  if a = BoxFirstAxisPBeta85Label then BoxFirstAxisPBeta85M else
  if a = BoxFirstAxisPBeta86Label then BoxFirstAxisPBeta86M else
  if a = BoxFirstAxisPBeta87Label then BoxFirstAxisPBeta87M else
  if a = BoxFirstAxisPBeta88Label then BoxFirstAxisPBeta88M else
  if a = BoxFirstAxisPBeta89Label then BoxFirstAxisPBeta89M else
  if a = BoxFirstAxisPBeta90Label then BoxFirstAxisPBeta90M else
  if a = BoxFirstAxisPBeta91Label then BoxFirstAxisPBeta91M else
  if a = BoxFirstAxisPBeta92Label then BoxFirstAxisPBeta92M else
  if a = BoxFirstAxisPBeta93Label then BoxFirstAxisPBeta93M else
  if a = BoxFirstAxisPBeta94Label then BoxFirstAxisPBeta94M else
  if a = BoxFirstAxisPBeta95Label then BoxFirstAxisPBeta95M else
  if a = BoxFirstAxisPBeta96Label then BoxFirstAxisPBeta96M else
  if a = BoxFirstAxisPBeta97Label then BoxFirstAxisPBeta97M else
  if a = BoxFirstAxisPBeta98Label then BoxFirstAxisPBeta98M else
  if a = BoxFirstAxisPBeta99Label then BoxFirstAxisPBeta99M else
  if a = BoxFirstAxisPBeta100Label then BoxFirstAxisPBeta100M else
  if a = BoxFirstAxisPBeta101Label then BoxFirstAxisPBeta101M else
  if a = BoxFirstAxisPBeta102Label then BoxFirstAxisPBeta102M else
  BoxFirstAxisPBeta103M

theorem BoxFirstAxisPBetaLookup (k : Fin 19) : ∀ a ∈ BoxFirstAxisPBetaLabels, (BoxFirstAxisPBetaV a)[k.val]?.getD 0 = a.jet 18 k.val 18 ((1 <<< 456 : Nat):Int) ∧ (BoxFirstAxisPBetaM a)[k.val]?.getD 0 = a.mass 18 k.val 18 := by
  simp only [BoxFirstAxisPBetaLabels,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  constructor
  · exact ⟨(BoxFirstAxisPBeta0Check k).1.symm,(BoxFirstAxisPBeta0Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta1Check k).1.symm,(BoxFirstAxisPBeta1Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta2Check k).1.symm,(BoxFirstAxisPBeta2Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta3Check k).1.symm,(BoxFirstAxisPBeta3Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta4Check k).1.symm,(BoxFirstAxisPBeta4Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta5Check k).1.symm,(BoxFirstAxisPBeta5Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta6Check k).1.symm,(BoxFirstAxisPBeta6Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta7Check k).1.symm,(BoxFirstAxisPBeta7Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta8Check k).1.symm,(BoxFirstAxisPBeta8Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta9Check k).1.symm,(BoxFirstAxisPBeta9Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta10Check k).1.symm,(BoxFirstAxisPBeta10Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta11Check k).1.symm,(BoxFirstAxisPBeta11Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta12Check k).1.symm,(BoxFirstAxisPBeta12Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta13Check k).1.symm,(BoxFirstAxisPBeta13Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta14Check k).1.symm,(BoxFirstAxisPBeta14Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta15Check k).1.symm,(BoxFirstAxisPBeta15Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta16Check k).1.symm,(BoxFirstAxisPBeta16Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta17Check k).1.symm,(BoxFirstAxisPBeta17Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta18Check k).1.symm,(BoxFirstAxisPBeta18Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta19Check k).1.symm,(BoxFirstAxisPBeta19Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta20Check k).1.symm,(BoxFirstAxisPBeta20Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta21Check k).1.symm,(BoxFirstAxisPBeta21Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta22Check k).1.symm,(BoxFirstAxisPBeta22Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta23Check k).1.symm,(BoxFirstAxisPBeta23Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta24Check k).1.symm,(BoxFirstAxisPBeta24Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta25Check k).1.symm,(BoxFirstAxisPBeta25Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta26Check k).1.symm,(BoxFirstAxisPBeta26Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta27Check k).1.symm,(BoxFirstAxisPBeta27Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta28Check k).1.symm,(BoxFirstAxisPBeta28Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta29Check k).1.symm,(BoxFirstAxisPBeta29Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta30Check k).1.symm,(BoxFirstAxisPBeta30Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta31Check k).1.symm,(BoxFirstAxisPBeta31Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta32Check k).1.symm,(BoxFirstAxisPBeta32Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta33Check k).1.symm,(BoxFirstAxisPBeta33Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta34Check k).1.symm,(BoxFirstAxisPBeta34Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta35Check k).1.symm,(BoxFirstAxisPBeta35Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta36Check k).1.symm,(BoxFirstAxisPBeta36Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta37Check k).1.symm,(BoxFirstAxisPBeta37Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta38Check k).1.symm,(BoxFirstAxisPBeta38Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta39Check k).1.symm,(BoxFirstAxisPBeta39Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta40Check k).1.symm,(BoxFirstAxisPBeta40Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta41Check k).1.symm,(BoxFirstAxisPBeta41Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta42Check k).1.symm,(BoxFirstAxisPBeta42Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta43Check k).1.symm,(BoxFirstAxisPBeta43Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta44Check k).1.symm,(BoxFirstAxisPBeta44Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta45Check k).1.symm,(BoxFirstAxisPBeta45Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta46Check k).1.symm,(BoxFirstAxisPBeta46Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta47Check k).1.symm,(BoxFirstAxisPBeta47Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta48Check k).1.symm,(BoxFirstAxisPBeta48Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta49Check k).1.symm,(BoxFirstAxisPBeta49Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta50Check k).1.symm,(BoxFirstAxisPBeta50Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta51Check k).1.symm,(BoxFirstAxisPBeta51Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta52Check k).1.symm,(BoxFirstAxisPBeta52Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta53Check k).1.symm,(BoxFirstAxisPBeta53Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta54Check k).1.symm,(BoxFirstAxisPBeta54Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta55Check k).1.symm,(BoxFirstAxisPBeta55Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta56Check k).1.symm,(BoxFirstAxisPBeta56Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta57Check k).1.symm,(BoxFirstAxisPBeta57Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta58Check k).1.symm,(BoxFirstAxisPBeta58Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta59Check k).1.symm,(BoxFirstAxisPBeta59Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta60Check k).1.symm,(BoxFirstAxisPBeta60Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta61Check k).1.symm,(BoxFirstAxisPBeta61Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta62Check k).1.symm,(BoxFirstAxisPBeta62Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta63Check k).1.symm,(BoxFirstAxisPBeta63Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta64Check k).1.symm,(BoxFirstAxisPBeta64Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta65Check k).1.symm,(BoxFirstAxisPBeta65Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta66Check k).1.symm,(BoxFirstAxisPBeta66Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta67Check k).1.symm,(BoxFirstAxisPBeta67Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta68Check k).1.symm,(BoxFirstAxisPBeta68Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta69Check k).1.symm,(BoxFirstAxisPBeta69Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta70Check k).1.symm,(BoxFirstAxisPBeta70Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta71Check k).1.symm,(BoxFirstAxisPBeta71Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta72Check k).1.symm,(BoxFirstAxisPBeta72Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta73Check k).1.symm,(BoxFirstAxisPBeta73Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta74Check k).1.symm,(BoxFirstAxisPBeta74Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta75Check k).1.symm,(BoxFirstAxisPBeta75Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta76Check k).1.symm,(BoxFirstAxisPBeta76Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta77Check k).1.symm,(BoxFirstAxisPBeta77Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta78Check k).1.symm,(BoxFirstAxisPBeta78Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta79Check k).1.symm,(BoxFirstAxisPBeta79Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta80Check k).1.symm,(BoxFirstAxisPBeta80Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta81Check k).1.symm,(BoxFirstAxisPBeta81Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta82Check k).1.symm,(BoxFirstAxisPBeta82Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta83Check k).1.symm,(BoxFirstAxisPBeta83Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta84Check k).1.symm,(BoxFirstAxisPBeta84Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta85Check k).1.symm,(BoxFirstAxisPBeta85Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta86Check k).1.symm,(BoxFirstAxisPBeta86Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta87Check k).1.symm,(BoxFirstAxisPBeta87Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta88Check k).1.symm,(BoxFirstAxisPBeta88Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta89Check k).1.symm,(BoxFirstAxisPBeta89Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta90Check k).1.symm,(BoxFirstAxisPBeta90Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta91Check k).1.symm,(BoxFirstAxisPBeta91Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta92Check k).1.symm,(BoxFirstAxisPBeta92Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta93Check k).1.symm,(BoxFirstAxisPBeta93Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta94Check k).1.symm,(BoxFirstAxisPBeta94Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta95Check k).1.symm,(BoxFirstAxisPBeta95Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta96Check k).1.symm,(BoxFirstAxisPBeta96Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta97Check k).1.symm,(BoxFirstAxisPBeta97Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta98Check k).1.symm,(BoxFirstAxisPBeta98Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta99Check k).1.symm,(BoxFirstAxisPBeta99Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta100Check k).1.symm,(BoxFirstAxisPBeta100Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta101Check k).1.symm,(BoxFirstAxisPBeta101Check k).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPBeta102Check k).1.symm,(BoxFirstAxisPBeta102Check k).2.symm⟩
  exact ⟨(BoxFirstAxisPBeta103Check k).1.symm,(BoxFirstAxisPBeta103Check k).2.symm⟩

def BoxFirstAxisPQLabels : List BoxQLabel := [BoxFirstAxisPQ0Label, BoxFirstAxisPQ1Label, BoxFirstAxisPQ2Label, BoxFirstAxisPQ3Label, BoxFirstAxisPQ4Label, BoxFirstAxisPQ5Label, BoxFirstAxisPQ6Label, BoxFirstAxisPQ7Label, BoxFirstAxisPQ8Label, BoxFirstAxisPQ9Label, BoxFirstAxisPQ10Label, BoxFirstAxisPQ11Label]
theorem BoxFirstAxisPQLabelsCover : ∀ a ∈ boxInputP, a.qLabel ∈ BoxFirstAxisPQLabels := by decide +kernel
def BoxFirstAxisPQV (a : BoxQLabel) : Array Int :=
  if a = BoxFirstAxisPQ0Label then BoxFirstAxisPQ0V else
  if a = BoxFirstAxisPQ1Label then BoxFirstAxisPQ1V else
  if a = BoxFirstAxisPQ2Label then BoxFirstAxisPQ2V else
  if a = BoxFirstAxisPQ3Label then BoxFirstAxisPQ3V else
  if a = BoxFirstAxisPQ4Label then BoxFirstAxisPQ4V else
  if a = BoxFirstAxisPQ5Label then BoxFirstAxisPQ5V else
  if a = BoxFirstAxisPQ6Label then BoxFirstAxisPQ6V else
  if a = BoxFirstAxisPQ7Label then BoxFirstAxisPQ7V else
  if a = BoxFirstAxisPQ8Label then BoxFirstAxisPQ8V else
  if a = BoxFirstAxisPQ9Label then BoxFirstAxisPQ9V else
  if a = BoxFirstAxisPQ10Label then BoxFirstAxisPQ10V else
  BoxFirstAxisPQ11V

def BoxFirstAxisPQM (a : BoxQLabel) : Array Int :=
  if a = BoxFirstAxisPQ0Label then BoxFirstAxisPQ0M else
  if a = BoxFirstAxisPQ1Label then BoxFirstAxisPQ1M else
  if a = BoxFirstAxisPQ2Label then BoxFirstAxisPQ2M else
  if a = BoxFirstAxisPQ3Label then BoxFirstAxisPQ3M else
  if a = BoxFirstAxisPQ4Label then BoxFirstAxisPQ4M else
  if a = BoxFirstAxisPQ5Label then BoxFirstAxisPQ5M else
  if a = BoxFirstAxisPQ6Label then BoxFirstAxisPQ6M else
  if a = BoxFirstAxisPQ7Label then BoxFirstAxisPQ7M else
  if a = BoxFirstAxisPQ8Label then BoxFirstAxisPQ8M else
  if a = BoxFirstAxisPQ9Label then BoxFirstAxisPQ9M else
  if a = BoxFirstAxisPQ10Label then BoxFirstAxisPQ10M else
  BoxFirstAxisPQ11M

theorem BoxFirstAxisPQLookup  : ∀ a ∈ BoxFirstAxisPQLabels, (BoxFirstAxisPQV a)[0]?.getD 0 = a.qJet 13 18 130 ((1 <<< 456 : Nat):Int) ∧ (BoxFirstAxisPQM a)[0]?.getD 0 = a.qMass 13 18 := by
  simp only [BoxFirstAxisPQLabels,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  constructor
  · exact ⟨(BoxFirstAxisPQ0Check).1.symm,(BoxFirstAxisPQ0Check).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPQ1Check).1.symm,(BoxFirstAxisPQ1Check).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPQ2Check).1.symm,(BoxFirstAxisPQ2Check).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPQ3Check).1.symm,(BoxFirstAxisPQ3Check).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPQ4Check).1.symm,(BoxFirstAxisPQ4Check).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPQ5Check).1.symm,(BoxFirstAxisPQ5Check).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPQ6Check).1.symm,(BoxFirstAxisPQ6Check).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPQ7Check).1.symm,(BoxFirstAxisPQ7Check).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPQ8Check).1.symm,(BoxFirstAxisPQ8Check).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPQ9Check).1.symm,(BoxFirstAxisPQ9Check).2.symm⟩
  constructor
  · exact ⟨(BoxFirstAxisPQ10Check).1.symm,(BoxFirstAxisPQ10Check).2.symm⟩
  exact ⟨(BoxFirstAxisPQ11Check).1.symm,(BoxFirstAxisPQ11Check).2.symm⟩

end RefinedBMV.AllNCubic.Interior
