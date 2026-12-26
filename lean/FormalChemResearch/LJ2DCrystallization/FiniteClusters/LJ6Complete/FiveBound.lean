module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Procrustes

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Matrix Five Six
namespace FiveFloor
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_FiveBound_conditioning : gramLower (89/100) ((GeneralRigidityUniqueness.center reference)ᵀ * GeneralRigidityUniqueness.center reference) := by
  intro v
  norm_num [Function.swap,quadratic,dotProduct,mulVec,Matrix.mul_apply,transpose_apply,
    GeneralRigidityUniqueness.center,GeneralRigidityUniqueness.translate,centerShift,reference,trapezoid,Fin.sum_univ_succ]
  linarith only [sq_nonneg (v 0),sq_nonneg (v 1)]

def _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_FiveBound_lower (D : Points 2 5) :=
  lowerTerm (-3160669541/100000000000) (946673/40000000) (-4/10) (15/1000) (projection trapezoid D 0 1) (sqDist D 0 1) +
  lowerTerm (-49992750491/50000000000) (-9176171/125000000) (179/10) (52/100) (projection trapezoid D 0 2) (sqDist D 0 2) +
  lowerTerm (-370072403/5000000000) (73034359/1000000000) (-4/10) (15/1000) (projection trapezoid D 0 3) (sqDist D 0 3) +
  lowerTerm (-1999238521/2000000000) (-24026213/200000000) (179/10) (52/100) (projection trapezoid D 0 4) (sqDist D 0 4) +
  lowerTerm (-370072403/5000000000) (73034359/1000000000) (-4/10) (15/1000) (projection trapezoid D 1 2) (sqDist D 1 2) +
  lowerTerm (-49992750491/50000000000) (-9176171/125000000) (179/10) (52/100) (projection trapezoid D 1 3) (sqDist D 1 3) +
  lowerTerm (-1999238521/2000000000) (-24026213/200000000) (179/10) (52/100) (projection trapezoid D 1 4) (sqDist D 1 4) +
  lowerTerm (-19988791303/20000000000) (-14654211/100000000) (179/10) (52/100) (projection trapezoid D 2 3) (sqDist D 2 3) +
  lowerTerm (-99999999613/100000000000) (186931/500000000) (179/10) (52/100) (projection trapezoid D 2 4) (sqDist D 2 4) +
  lowerTerm (-99999999613/100000000000) (186931/500000000) (179/10) (52/100) (projection trapezoid D 3 4) (sqDist D 3 4)

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_FiveBound_floor (D : Points 2 5) (hs : rigidSlice trapezoid D) :
    -1435604751/200000000 ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_FiveBound_lower D := by
  have x := hs.1 0
  have y := hs.1 1
  have rot := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hs.2
  change (∑ i, D i 1 * trapezoid i 0) = ∑ i, D i 0 * trapezoid i 1 at rot
  have r := congrArg (fun u : ℝ => u^2) (sub_eq_zero.mpr rot)
  have u := congrArg (fun u : ℝ => u^2) x
  have v := congrArg (fun u : ℝ => u^2) y
  norm_num [_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_FiveBound_lower,lowerTerm,projection,sqDist,trapezoid,Fin.sum_univ_succ] at r u v ⊢
  have s0 := sq_nonneg (71467020266678120375*D 0 0-17880417740788072639*D 0 1+28952620455576218256*D 1 0+15352928185436451604*D 2 0
      +19293021311442082073*D 2 1+27089445038286901504*D 3 0-1292223739051699264*D 3 1
      -17862013945977691739*D 4 0-120379831602310170*D 4 1+47172945615)
  have s1 := sq_nonneg (21480965527776854291442057395046550318341*D 0 1+2070739793744754651340342376106583590336*D 1 0
      +39745940089610092086138393791485850000*D 1 1+455181916729568722683302882145832176324*D 2 0
      +2938870855282961296814436607010956443463*D 2 1-4590067287540067903091194149263704444776*D 3 0
      +3678446123280328349580494187828596792716*D 3 1-1292708834827496543379950028297191271884*D 4 0
      +7595481686909306157576873416322410595480*D 4 1-12712516344432717258642924989310)
  have s2 := sq_nonneg (422741760490360948240715115701039816623763168882460739800625*D 1 0
      +127933576612892869834518069665561021187906653941148819769833*D 1 1
      +148334617217897897511062962723821024390769550737194540614912*D 2 0
      -53808156372015776657363612497104721645830177586330578697504*D 2 1
      +42434403496637787634043826106291748622604675489538625729356*D 3 0
      -143277626810232694587036667701478569801012618267508419139519*D 3 1
      -72962673990678424919850257348920712906040431403401072807293*D 4 0
      -17128618170009175729298721804752046005063858087309821932810*D 4 1
      -443916618923789334345701000813116849585179371989545)
  have s3 := sq_nonneg (376455599974383360185292243587117847803612781633740055385991726542133897252141081*D 1 1
      +84016789520174861661840227622379240300110092800314311422700602672327807066653384*D 2 0
      +78356521409656676369495803407595599431922958431076568156028202000325863211536972*D 2 1
      +2460982974699398835191241610486291683550496174311256911886286352312088028792492*D 3 0
      +58263965985455189036825636984786049097339981665800090771114240296049491833352867*D 3 1
      +15955463301034264630628878096637571322362201386948364615948963720240934468867324*D 4 0
      +138362232631376410961308769649779586501990137628000925205955331161490747702969080*D 4 1
      -189867937311948955061264473721967821105675065834418304916166152221551190)
  have s4 := sq_nonneg (9624371454153702573327977983343727886495758633559055601368316527315373734826800222972858053562294176*D 2 0
      -1849436107493764635588120388524945265245522800329803877182114471240412168500604253449299578553538491*D 2 1
      -722874670897819413480781627444833309595281101390174478278435736794318727172733129949375212239069786*D 3 0
      +1637750965196990397419895196341399492436858487621917525287284615240779456333915745151451342919022264*D 3 1
      +2360563004994278038257840166906500930950531931047990889078939979653282121117221638577257874195812510*D 4 0
      -2701022234327349434212095736812630963497035566792222737777110012572357253471200491702151764365483773*D 4 1
      -10768719740731144864299060393646816042380727458741957431397526279800158539133898588934296200)
  have s5 := sq_nonneg (
      1523565138323733502972097948479447492652026293106900882858590788590902746208807156985633766206949685574832616980543567337*D 2 1
      -317951543555693324692703185814768549148762208980163450712422545519549955545726383185188124653628981387760064806598915330*D 3 0
      +328031941802013885954146991762408729833176203142788675724543214514650569235195675723720033512105933014194107197546857752*D 3 1
      -223039635898777219759904757345749031292121441141397969007347528050972512327661294326063485814173895139416598293823164170*D 4 0
      -418871708290723571956808636708138190358886394830177777729081868441715421268550964134760742437987863589026724178090425089*D 4 1
      +338072164793198287741316820942088583787659461150049023547530644739437435579987699420190286879896874428307780120)
  have s6 := sq_nonneg (
      17374374759299974848368948652678014095406610683969463748689408611093600277173722243036825464475176577527110525968389103220520356135290185258*D 3 0
      +4447740680394038107336005815257075737785471152930520333452863886987227446567248831853941651957026505298742439070274526638740216866577205411*D 3 1
      +4301937572929041208814100038946236687564579250976911074678230262550491235188114130871949339051865744539437450270329644708123336726346700022*D 4 0
      +3795636816283005561214480858536054026745982867365984284095125502047799393116243279079705331344099353548996754563228254361259783133422794589*D 4 1
      +19555437745063468409151150068566164991640828247897214464967108910014623188642414490498116983343882670534835275216074946548690699940)
  have s7 := sq_nonneg (
      12264640497129238628046555363207012662335745386525010843513340299021947551876902408685865157151089308825979860499859383803916588418047739262942819089466673138*D 3 1
      +1588634252739857401050393529699830081867162883714825469374544355368360667238147866532125146782944596531725802330593200953646542028757782478056053534114686716*D 4 0
      -2216981928179572077726736985873877150976120147948544468152408120057517470227281492733837053834404464020689573576733553929888696984553084262942819089466673138*D 4 1
      +4415654526482912877348046632920438427247678520425998966795052030265174615635168403745552514657898373292895991997753782960196472020770912334908099865)
  have s8 := sq_nonneg (D 4 0)
  have s9 := sq_nonneg (4341014687102847600737464635297847253293309010604738345866297162507367364382807*D 4 1
      +1166203902251305624869888216649202468719574259207984774657282556835772)
  have s10 := sq_nonneg ((1:ℝ))
  linarith only [congrArg (fun z : ℝ => z^2) r,congrArg (fun z : ℝ => z^2) u,congrArg (fun z : ℝ => z^2) v,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_FiveBound_spanEdge (X : Points 2 5) (i j : Fin 5) (hne : i ≠ j) :
    sqDist X i j ≤ 2*frobSq X := by
  let r := fun k => ∑ l, X k l ^ 2
  have le : ∑ k ∈ ({i,j} : Finset (Fin 5)), r k ≤ frobSq X :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp [r,hne,Fin.sum_univ_two] at le
  simp only [sqDist,Fin.sum_univ_two]
  linarith only [le,sq_nonneg (X i 0+X j 0),sq_nonneg (X i 1+X j 1)]

theorem bound (X : Config 2 5) (h : GlobalMinimizer (ljEnergy 2 5) X)
    (m : mask X = 21) : -1435604751/200000000 ≤ ljEnergy 2 5 X := by
  obtain ⟨reg,hd⟩ := candidate_region X h m
  obtain ⟨Z,_,hs,hz,eq⟩ := align_planar X reference (δ:=104/1000) (R:=85/1000)
    _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_FiveBound_conditioning hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let D := Z-reference
  have step (i j : Fin 5) : sqDist X i j-sqDist trapezoid i j =
      2*projection trapezoid D i j+sqDist D i j := by
    have subval (k : Fin 5) (a : Fin 2) : D k a = Z k a - trapezoid k a := rfl
    rw [← eq]
    simp only [projection,sqDist,subval,Fin.sum_univ_two]
    ring
  have small (i j : Fin 5) (ne : i ≠ j) : sqDist D i j ≤ 2*(12/100)^2 := by
    have t := _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_FiveBound_spanEdge D i j ne
    change frobSq D ≤ _ at hz
    linarith only [t,hz]
  have pos (i j : Fin 5) : 0 ≤ sqDist D i j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨r01,r03,r12,r04,r14,r02,r13,r23,r24,r34⟩ := reg
  have sub : Set.Icc (976/1000:ℝ) (1024/1000) ⊆ Set.Icc (936/1000) (1064/1000) :=
    Set.Icc_subset_Icc (by norm_num) (by norm_num)
  refine (_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_FiveBound_floor D hs).trans ?_
  norm_num [ljEnergy,pairs5]
  unfold _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_FiveBound_lower
  have l01 := longTerm (a:=(sqDist trapezoid 0 1)) (b:=-3160669541/100000000000) (k:=946673/40000000)
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two]) r01
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two,ljPair])
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two,Curvature.g])
    (small 0 1 (by decide)) (pos 0 1) (step 0 1)
  have l02 := shortTerm (a:=(sqDist trapezoid 0 2)) (b:=-49992750491/50000000000) (k:=-9176171/125000000)
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two]) (sub r02)
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two,ljPair])
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two,Curvature.g])
    (small 0 2 (by decide)) (pos 0 2) (step 0 2)
  have l03 := longTerm (a:=(sqDist trapezoid 0 3)) (b:=-370072403/5000000000) (k:=73034359/1000000000)
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two]) r03
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two,ljPair])
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two,Curvature.g])
    (small 0 3 (by decide)) (pos 0 3) (step 0 3)
  have l04 := shortTerm (a:=(sqDist trapezoid 0 4)) (b:=-1999238521/2000000000) (k:=-24026213/200000000)
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two]) (sub r04)
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two,ljPair])
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two,Curvature.g])
    (small 0 4 (by decide)) (pos 0 4) (step 0 4)
  have l12 := longTerm (a:=(sqDist trapezoid 1 2)) (b:=-370072403/5000000000) (k:=73034359/1000000000)
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two]) r12
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two,ljPair])
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two,Curvature.g])
    (small 1 2 (by decide)) (pos 1 2) (step 1 2)
  have l13 := shortTerm (a:=(sqDist trapezoid 1 3)) (b:=-49992750491/50000000000) (k:=-9176171/125000000)
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two]) (sub r13)
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two,ljPair])
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two,Curvature.g])
    (small 1 3 (by decide)) (pos 1 3) (step 1 3)
  have l14 := shortTerm (a:=(sqDist trapezoid 1 4)) (b:=-1999238521/2000000000) (k:=-24026213/200000000)
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two]) (sub r14)
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two,ljPair])
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two,Curvature.g])
    (small 1 4 (by decide)) (pos 1 4) (step 1 4)
  have l23 := shortTerm (a:=(sqDist trapezoid 2 3)) (b:=-19988791303/20000000000) (k:=-14654211/100000000)
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two]) (sub r23)
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two,ljPair])
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two,Curvature.g])
    (small 2 3 (by decide)) (pos 2 3) (step 2 3)
  have l24 := shortTerm (a:=(sqDist trapezoid 2 4)) (b:=-99999999613/100000000000) (k:=186931/500000000)
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two]) (sub r24)
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two,ljPair])
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two,Curvature.g])
    (small 2 4 (by decide)) (pos 2 4) (step 2 4)
  have l34 := shortTerm (a:=(sqDist trapezoid 3 4)) (b:=-99999999613/100000000000) (k:=186931/500000000)
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two]) (sub r34)
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two,ljPair])
    (by norm_num [sqDist,trapezoid,Fin.sum_univ_two,Curvature.g])
    (small 3 4 (by decide)) (pos 3 4) (step 3 4)
  linarith only [l01,l02,l03,l04,l12,l13,l14,l23,l24,l34]

end FiveFloor

/-- A rational five-body _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_FiveBound_floor from the localized five-body minimum. -/
theorem lj5_subcluster_lower (Y : Config 2 5) (hf : CollisionFree Y) :
    -1435604751/200000000 ≤ ljEnergy 2 5 Y := by
  obtain ⟨X,h,_⟩ := lj5_global_minimizer_exists
  obtain ⟨σ,m,t⟩ := lj5_global_minimizer_census X h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with r|r|r|r
  · exact (Five.Replay.exclude0 _ m r).elim
  · exact (Five.Replay.exclude1 _ m r).elim
  · exact (Five.Replay.exclude3 _ m r).elim
  · exact (FiveFloor.bound _ m r).trans (m.2 Y hf)

end
end MorseAnd2DLJ
