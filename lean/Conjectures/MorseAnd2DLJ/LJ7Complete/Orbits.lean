import Conjectures.MorseAnd2DLJ.LJ7Complete.Bits

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Seven
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192


abbrev Adjacency := Fin 7 → Fin 7 → ℕ

/-- Symmetric adjacency matrix in lexicographic edge order. -/
def adjacency (n : ℕ) : Adjacency :=
  ![![0,(bit n 0).toNat,(bit n 1).toNat,(bit n 2).toNat,(bit n 3).toNat,(bit n 4).toNat,(bit n 5).toNat],
    ![(bit n 0).toNat,0,(bit n 6).toNat,(bit n 7).toNat,(bit n 8).toNat,(bit n 9).toNat,(bit n 10).toNat],
    ![(bit n 1).toNat,(bit n 6).toNat,0,(bit n 11).toNat,(bit n 12).toNat,(bit n 13).toNat,(bit n 14).toNat],
    ![(bit n 2).toNat,(bit n 7).toNat,(bit n 11).toNat,0,(bit n 15).toNat,(bit n 16).toNat,(bit n 17).toNat],
    ![(bit n 3).toNat,(bit n 8).toNat,(bit n 12).toNat,(bit n 15).toNat,0,(bit n 18).toNat,(bit n 19).toNat],
    ![(bit n 4).toNat,(bit n 9).toNat,(bit n 13).toNat,(bit n 16).toNat,(bit n 18).toNat,0,(bit n 20).toNat],
    ![(bit n 5).toNat,(bit n 10).toNat,(bit n 14).toNat,(bit n 17).toNat,(bit n 19).toNat,(bit n 20).toNat,0]]

private def total (f : Fin 7 → ℕ) := f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6)))))

private theorem permTotal (p : Perm) (f : Fin 7 → ℕ) :
    total (fun i => f (p i)) = total f := by
  have h := Equiv.sum_comp p f
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
  exact h

private def degree (A : Adjacency) (i : Fin 7) := total (A i)
private def common (A : Adjacency) (i j : Fin 7) := total fun k => A i k * A j k

/-- Fifth moment of the two degrees, common-neighbor count and adjacency
of an ordered pair. Injectivity is checked only on the enumerated family. -/
def signature (A : Adjacency) : ℕ :=
  total fun i => total fun j =>
    (degree A i + 7*degree A j + 49*common A i j + 343*A i j)^5

theorem signature_relabel (A : Adjacency) (p : Perm) :
    signature (fun i j => A (p i) (p j)) = signature A := by
  have d (i : Fin 7) : degree (fun i j => A (p i) (p j)) i = degree A (p i) :=
    permTotal p (A (p i))
  have c (i j : Fin 7) : common (fun i j => A (p i) (p j)) i j = common A (p i) (p j) :=
    permTotal p (fun k => A (p i) k * A (p j) k)
  unfold signature
  simp only [d,c]
  rw [← permTotal p (fun i => total fun j =>
    (degree A i + 7*degree A j + 49*common A i j + 343*A i j)^5)]
  exact congrArg total (funext fun i => permTotal p (fun j =>
    (degree A (p i) + 7*degree A j + 49*common A (p i) j + 343*A (p i) j)^5))

private def identify (s : ℕ) : ℕ :=
  if s < 153292796174546 then
    if s < 103922710154214 then
      if s < 75312361539940 then
        if s < 59940050887010 then
          if s < 46486133317568 then
            if s < 33247138318436 then
              if s < 21313002139072 then
                if s < 10656501005696 then
                  0
                else 1
              else if s < 22590636657540 then
                  68
                else if s < 31969503400128 then
                    3
                  else 2320
            else if s < 43903640107012 then
                if s < 34538352855664 then
                  76
                else if s < 36030204638022 then
                    69
                  else 7
              else if s < 45181275519240 then
                  2352
                else if s < 45194855044080 then
                    216
                  else 2321
          else if s < 57142636033504 then
              if s < 47992191658726 then
                if s < 46686708140198 then
                  202
                else if s < 47858856147256 then
                    92
                  else 198
              else if s < 51358195299152 then
                  77
                else if s < 57128993266324 then
                    15
                  else 2416
            else if s < 58620847817322 then
                if s < 58433914800912 then
                  2856
                else if s < 58515359263032 then
                    2388
                  else 2840
              else if s < 58648695688422 then
                  248
                else if s < 59738899671920 then
                    2353
                  else 2380
        else if s < 71686682670624 then
            if s < 63335246287656 then
              if s < 61332934114018 then
                if s < 59954242943210 then
                  218
                else 2323
              else if s < 61460995782508 then
                  206
                else if s < 62014703448208 then
                    217
                  else 124
            else if s < 70381697305696 then
                if s < 67892493440352 then
                  93
                else if s < 69185502587460 then
                    67
                  else 31
              else if s < 70395403315216 then
                  6824
                else if s < 70449499000636 then
                    42096
                  else 6576
          else if s < 73295050156202 then
              if s < 71916358491474 then
                if s < 71887834846674 then
                  6808
                else if s < 71902103192934 then
                    2420
                  else 2858
              else if s < 71989439071074 then
                  6820
                else if s < 73207164989042 then
                    2872
                  else 2396
            else if s < 74807474352100 then
                if s < 73394062489832 then
                  2842
                else if s < 73423125833372 then
                    498
                  else 2417
              else if s < 74821977401500 then
                  470
                else if s < 75283202381800 then
                    2389
                  else 250
      else if s < 89953319125110 then
          if s < 86675524339544 then
            if s < 81178528259584 then
              if s < 76698086954748 then
                if s < 76443342175788 then
                  2355
                else 462
              else if s < 76819813146258 then
                  222
                else if s < 78548996028608 then
                    249
                  else 2248
            else if s < 85154950464066 then
                if s < 82268936856834 then
                  125
                else if s < 83634466690768 then
                    71
                  else 44336
              else if s < 85169282052666 then
                  6840
                else if s < 85242911921286 then
                    42100
                  else 7088
          else if s < 88089063274492 then
              if s < 86769592870604 then
                if s < 86690395626884 then
                  2924
                else if s < 86764012447784 then
                    6825
                  else 6577
              else if s < 86784172210064 then
                  2936
                else if s < 87099849373964 then
                    6828
                  else 3896
            else if s < 88565472670612 then
                if s < 88183087608532 then
                  2908
                else if s < 88311482960302 then
                    6812
                  else 2922
              else if s < 88675266964732 then
                  2428
                else if s < 89205498744544 then
                    2874
                  else 39456
        else if s < 100036851719756 then
            if s < 92925441286370 then
              if s < 90423634968996 then
                if s < 90173140191750 then
                  2906
                else if s < 90202892977050 then
                    502
                  else 2421
              else if s < 90483134744772 then
                  63
                else if s < 91849919397278 then
                    2264
                  else 478
            else if s < 96666534432216 then
                if s < 94231051877578 then
                  2326
                else if s < 94565547033496 then
                    2249
                  else 254
              else if s < 98579561244164 then
                  203
                else if s < 99957114777296 then
                    79
                  else 42232
          else if s < 102038237735224 then
              if s < 101593227574174 then
                if s < 100051507349276 then
                  7864
                else if s < 101572464870814 then
                    44340
                  else 7090
              else if s < 101672672568754 then
                  42218
                else if s < 101915593193974 then
                    7092
                  else 7860
            else if s < 103469885300922 then
                if s < 102430854007216 then
                  7740
                else if s < 103463758345752 then
                    39457
                  else 7084
              else if s < 103586101395882 then
                  2940
                else if s < 103827165619842 then
                    6844
                  else 3898
    else if s < 124976496772470 then
        if s < 118126698096246 then
          if s < 109236070320580 then
            if s < 105375659081420 then
              if s < 104887556834634 then
                if s < 104859582478854 then
                  2296
                else 2544
              else if s < 105111562945760 then
                  39458
                else if s < 105357031679480 then
                    7068
                  else 6579
            else if s < 107323040703032 then
                if s < 106178912621222 then
                  2938
                else if s < 107258002471228 then
                    2520
                  else 1006
              else if s < 107700011692840 then
                  2857
                else if s < 108628728219340 then
                    2265
                  else 2390
          else if s < 112999239017546 then
              if s < 110027643123888 then
                if s < 109582089500016 then
                  2358
                else if s < 109762809004926 then
                    990
                  else 510
              else if s < 110556740232708 then
                  2381
                else if s < 111085286166498 then
                    2327
                  else 2387
            else if s < 116581859567544 then
                if s < 115751361844888 then
                  219
                else if s < 116496307499124 then
                    40496
                  else 44404
              else if s < 116745659239104 then
                  15796
                else if s < 117436885322232 then
                    44856
                  else 95
        else if s < 122097782067982 then
            if s < 120556699880890 then
              if s < 118759010732012 then
                if s < 118389480438572 then
                  39536
                else if s < 118622465072762 then
                    7804
                  else 15276
              else if s < 119632927335404 then
                  7868
                else if s < 119662143259064 then
                    2552
                  else 39459
            else if s < 120590923027904 then
                if s < 120570030839860 then
                  7100
                else if s < 120576591439304 then
                    3964
                  else 6826
              else if s < 120684150322064 then
                  39524
                else if s < 121896061843192 then
                    42097
                  else 6809
          else if s < 123129560260098 then
              if s < 122533983485032 then
                if s < 122472108682308 then
                  2546
                else if s < 122504697842212 then
                    15260
                  else 2862
              else if s < 123047558720002 then
                  39522
                else if s < 123059018141430 then
                    6821
                  else 2297
            else if s < 124041462782790 then
                if s < 123517225607790 then
                  3962
                else if s < 123919709487840 then
                    2522
                  else 2846
              else if s < 124446550549650 then
                  2545
                else if s < 124961529670530 then
                    6549
                  else 2422
      else if s < 138868076099144 then
          if s < 135479423386594 then
            if s < 129430038994396 then
              if s < 127440070949828 then
                if s < 126382445921018 then
                  2859
                else 2397
              else if s < 127581138486004 then
                  2419
                else if s < 129354954732136 then
                    1022
                  else 499
            else if s < 133843850288456 then
                if s < 131879689008354 then
                  2359
                else if s < 133003031976836 then
                    251
                  else 40498
              else if s < 135364515862114 then
                  44337
                else if s < 135379463439514 then
                    6904
                  else 39540
          else if s < 137394765836202 then
              if s < 136314971745274 then
                if s < 135784996073664 then
                  42220
                else if s < 135787096719064 then
                    39441
                  else 42108
              else if s < 136408824618514 then
                  43814
                else if s < 137021773412412 then
                    43888
                  else 39525
            else if s < 138244019481162 then
                if s < 137424671201622 then
                  3064
                else if s < 137936227066932 then
                    39538
                  else 6892
              else if s < 138339545429022 then
                  6841
                else if s < 138359768433642 then
                    7089
                  else 42101
        else if s < 145801182261896 then
            if s < 140801524417820 then
              if s < 139754071155888 then
                if s < 138898746401240 then
                  199
                else if s < 139355810868260 then
                    2554
                  else 6876
              else if s < 139872541403840 then
                  127
                else if s < 139887791139740 then
                    2926
                  else 6827
            else if s < 142760259847408 then
                if s < 140823433544780 then
                  6581
                else if s < 141555352286908 then
                    6829
                  else 2910
              else if s < 142817186356348 then
                  2925
                else if s < 145287074018646 then
                    2878
                  else 2429
          else if s < 151218051670224 then
              if s < 150276651948444 then
                if s < 149524582769800 then
                  2319
                else if s < 150161446919106 then
                    2841
                  else 39473
              else if s < 150383043010284 then
                  40564
                else if s < 151117475734344 then
                    48692
                  else 44280
            else if s < 153148667041412 then
                if s < 152578966183532 then
                  44472
                else if s < 152860529631362 then
                    40562
                  else 43892
              else if s < 153169506034832 then
                  7866
                else if s < 153271142790332 then
                    42234
                  else 44341
  else if s < 200614740702978 then
      if s < 181839800635640 then
        if s < 168336803193034 then
          if s < 156979290314658 then
            if s < 155733299081290 then
              if s < 154206861485432 then
                if s < 153939029706532 then
                  2251
                else 39443
              else if s < 154759846006570 then
                  44348
                else if s < 155081631167470 then
                    6908
                  else 42222
            else if s < 156165693550720 then
                if s < 155755490842210 then
                  7094
                else if s < 155996510869150 then
                    43815
                  else 7862
              else if s < 156377585635894 then
                  42233
                else if s < 156457692265672 then
                    207
                  else 41952
          else if s < 163949304686482 then
              if s < 160221015726758 then
                if s < 157955963192118 then
                  3066
                else if s < 158014578511818 then
                    7091
                  else 3902
              else if s < 160505409913436 then
                  2521
                else if s < 161458726932524 then
                    2942
                  else 6640
            else if s < 165871794284336 then
                if s < 165255069221970 then
                  39462
                else if s < 165688523129724 then
                    6612
                  else 2335
              else if s < 167034096953430 then
                  42418
                else if s < 167717978521268 then
                    2873
                  else 2518
        else if s < 176067484345228 then
            if s < 170824385909296 then
              if s < 169365782627356 then
                if s < 168354907127078 then
                  39537
                else 2843
              else if s < 169654615201876 then
                  2510
                else if s < 170280669881322 then
                    2267
                  else 39475
            else if s < 173918247111924 then
                if s < 172183307895102 then
                  2391
                else if s < 172227593079080 then
                    41954
                  else 39509
              else if s < 174640943225000 then
                  471
                else if s < 174662003350520 then
                    6890
                  else 39523
          else if s < 179680254045012 then
              if s < 177202935412174 then
                if s < 176487535618142 then
                  6811
                else if s < 176576920526188 then
                    223
                  else 2553
              else if s < 177681804801928 then
                  39664
                else if s < 178724217739032 then
                    41953
                  else 6644
            else if s < 180302867706822 then
                if s < 180022293380412 then
                  39532
                else if s < 180131482507326 then
                    42412
                  else 2863
              else if s < 180999877899260 then
                  7152
                else if s < 181631952217100 then
                    39516
                  else 39463
      else if s < 190508642927470 then
          if s < 186646689206642 then
            if s < 184080310547518 then
              if s < 182801786166860 then
                if s < 182786755822580 then
                  6641
                else 6830
              else if s < 182876682278038 then
                  39526
                else if s < 184068626649684 then
                    6620
                  else 44466
            else if s < 185769026035446 then
                if s < 184207812334588 then
                  2550
                else if s < 185271648454018 then
                    6813
                  else 6823
              else if s < 185895665468968 then
                  2526
                else if s < 186120528325172 then
                    2937
                  else 42422
          else if s < 188387127583326 then
              if s < 187323679299876 then
                if s < 186926486804106 then
                  43884
                else if s < 187209216065886 then
                    6551
                  else 2547
              else if s < 187922877511712 then
                  2909
                else if s < 188023458921872 then
                    44339
                  else 48690
            else if s < 188598763828930 then
                if s < 188480831792946 then
                  2923
                else if s < 188566394528624 then
                    2875
                  else 2299
              else if s < 189084762415500 then
                  39541
                else if s < 189572622073870 then
                    2367
                  else 41958
        else if s < 197377366112290 then
            if s < 194060547081352 then
              if s < 192445903489518 then
                if s < 190650686191308 then
                  43878
                else if s < 190957461804284 then
                    43868
                  else 2423
              else if s < 192947670769644 then
                  6905
                else if s < 193538996105658 then
                    48560
                  else 42109
            else if s < 194995080863072 then
                if s < 194483465721062 then
                  503
                else if s < 194838960772022 then
                    39672
                  else 48048
              else if s < 196009280461736 then
                  40502
                else if s < 196069388864972 then
                    6843
                  else 44342
          else if s < 198655154280730 then
              if s < 197746429263250 then
                if s < 197698002485830 then
                  39548
                else if s < 197713328511790 then
                    7156
                  else 39666
              else if s < 198281416183368 then
                  42414
                else if s < 198553736916850 then
                    6652
                  else 43821
            else if s < 199295688420948 then
                if s < 198903966321970 then
                  43889
                else if s < 199178408194780 then
                    44460
                  else 7865
              else if s < 200112844985858 then
                  39533
                else if s < 200437899453708 then
                    255
                  else 7086
    else if s < 249443819009630 then
        if s < 228733389698912 then
          if s < 204726234891094 then
            if s < 202126755203156 then
              if s < 201770743093458 then
                if s < 200829614442618 then
                  39542
                else 7154
              else if s < 201792715462758 then
                  7093
                else if s < 201868122386658 then
                    42219
                  else 7741
            else if s < 204365066336396 then
                if s < 202173775295996 then
                  7070
                else if s < 203352741341456 then
                    3054
                  else 6893
              else if s < 204509798607184 then
                  6845
                else if s < 204518342920136 then
                    3038
                  else 7085
          else if s < 223798888423600 then
              if s < 207490157376124 then
                if s < 206760595072136 then
                  2558
                else if s < 207090892035034 then
                    40497
                  else 6583
              else if s < 214208764205184 then
                  2941
                else if s < 216876548190568 then
                    2383
                  else 39447
            else if s < 224963242563444 then
                if s < 224739456189794 then
                  42419
                else if s < 224865277763840 then
                    2847
                  else 42099
              else if s < 228079011433532 then
                  48689
                else if s < 228656103675006 then
                    40499
                  else 6613
        else if s < 240618476558530 then
            if s < 235571340091612 then
              if s < 231778540123214 then
                if s < 231296570357230 then
                  463
                else if s < 231302246647570 then
                    39665
                  else 41964
              else if s < 234431338139418 then
                  2523
                else if s < 235475535076796 then
                    39539
                  else 39517
            else if s < 239182586525876 then
                if s < 236818344307076 then
                  2399
                else if s < 238415708747832 then
                    39479
                  else 42047
              else if s < 239209538067416 then
                  7153
                else if s < 239389906063168 then
                    41955
                  else 3897
          else if s < 245041539049496 then
              if s < 243208238511434 then
                if s < 242312656737844 then
                  44008
                else if s < 243103537178208 then
                    3065
                  else 39658
              else if s < 243756037740558 then
                  2907
                else if s < 244530231748796 then
                    42221
                  else 39642
            else if s < 247564778769056 then
                if s < 246226392591956 then
                  6645
                else if s < 246247959791036 then
                    6894
                  else 39527
              else if s < 247922205660304 then
                  42103
                else if s < 249371327170504 then
                    6877
                  else 6891
      else if s < 293947748808252 then
          if s < 262368662560564 then
            if s < 255170705784498 then
              if s < 250375205783640 then
                if s < 250041805474174 then
                  2879
                else 6831
              else if s < 251952169428582 then
                  479
                else if s < 253173465996822 then
                    2555
                  else 2927
            else if s < 259623114041284 then
                if s < 257683549595276 then
                  7861
                else if s < 259345422283444 then
                    39654
                  else 7069
              else if s < 260504772993388 then
                  6643
                else if s < 261468032179032 then
                    2431
                  else 2247
          else if s < 283060794224152 then
              if s < 272124542404568 then
                if s < 264873180508902 then
                  3899
                else if s < 272060935705468 then
                    2939
                  else 1007
              else if s < 275595095925156 then
                  39376
                else if s < 280392678288422 then
                    511
                  else 2255
            else if s < 291049193160838 then
                if s < 284058690992412 then
                  6543
                else if s < 289639449350104 then
                    39408
                  else 39511
              else if s < 292370156784846 then
                  39470
                else if s < 293717311337688 then
                    39377
                  else 58931
        else if s < 318335426325042 then
            if s < 305855236518888 then
              if s < 300679010753142 then
                if s < 294655824023022 then
                  6875
                else if s < 299348476337092 then
                    6815
                  else 2519
              else if s < 301977863289270 then
                  6621
                else if s < 304318121789710 then
                    2271
                  else 39920
            else if s < 311326051699376 then
                if s < 305898605129180 then
                  39409
                else if s < 309494156376650 then
                    6559
                  else 2911
              else if s < 312754218980644 then
                  39534
                else if s < 313971316469314 then
                    39518
                  else 39471
          else if s < 354175555206480 then
              if s < 329360564427384 then
                if s < 320966011325120 then
                  6887
                else if s < 327140366272986 then
                    2551
                  else 2303
              else if s < 344278720538256 then
                  375841
                else if s < 350230094316522 then
                    991
                  else 39455
            else if s < 373169539438430 then
                if s < 364832075125616 then
                  2511
                else if s < 368651326720362 then
                    42413
                  else 39379
              else if s < 377292606309808 then
                  6615
                else if s < 507386676051276 then
                    2527
                  else 6607

private def valid (m : ℕ) : Prop :=
  total (degree (adjacency m)) ≤ 18 ∧ identify (signature (adjacency m)) = m

private instance (m : ℕ) : Decidable (valid m) := by unfold valid; infer_instance

private def group0 : List ℕ := [0, 1, 3, 7, 15, 31, 63, 67, 68, 69, 71, 76, 77, 79, 92, 93, 95, 124, 125, 127, 198, 199]
private theorem checked0 : ∀ m ∈ group0, valid m := by decide +kernel
private def group1 : List ℕ := [202, 203, 206, 207, 216, 217, 218, 219, 222, 223, 248, 249, 250, 251, 254, 255, 462, 463, 470, 471, 478, 479]
private theorem checked1 : ∀ m ∈ group1, valid m := by decide +kernel
private def group2 : List ℕ := [498, 499, 502, 503, 510, 511, 990, 991, 1006, 1007, 1022, 2247, 2248, 2249, 2251, 2255, 2264, 2265, 2267, 2271, 2296, 2297]
private theorem checked2 : ∀ m ∈ group2, valid m := by decide +kernel
private def group3 : List ℕ := [2299, 2303, 2319, 2320, 2321, 2323, 2326, 2327, 2335, 2352, 2353, 2355, 2358, 2359, 2367, 2380, 2381, 2383, 2387, 2388, 2389, 2390]
private theorem checked3 : ∀ m ∈ group3, valid m := by decide +kernel
private def group4 : List ℕ := [2391, 2396, 2397, 2399, 2416, 2417, 2419, 2420, 2421, 2422, 2423, 2428, 2429, 2431, 2510, 2511, 2518, 2519, 2520, 2521, 2522, 2523]
private theorem checked4 : ∀ m ∈ group4, valid m := by decide +kernel
private def group5 : List ℕ := [2526, 2527, 2544, 2545, 2546, 2547, 2550, 2551, 2552, 2553, 2554, 2555, 2558, 2840, 2841, 2842, 2843, 2846, 2847, 2856, 2857, 2858]
private theorem checked5 : ∀ m ∈ group5, valid m := by decide +kernel
private def group6 : List ℕ := [2859, 2862, 2863, 2872, 2873, 2874, 2875, 2878, 2879, 2906, 2907, 2908, 2909, 2910, 2911, 2922, 2923, 2924, 2925, 2926, 2927, 2936]
private theorem checked6 : ∀ m ∈ group6, valid m := by decide +kernel
private def group7 : List ℕ := [2937, 2938, 2939, 2940, 2941, 2942, 3038, 3054, 3064, 3065, 3066, 3896, 3897, 3898, 3899, 3902, 3962, 3964, 6543, 6549, 6551, 6559]
private theorem checked7 : ∀ m ∈ group7, valid m := by decide +kernel
private def group8 : List ℕ := [6576, 6577, 6579, 6581, 6583, 6607, 6612, 6613, 6615, 6620, 6621, 6640, 6641, 6643, 6644, 6645, 6652, 6808, 6809, 6811, 6812, 6813]
private theorem checked8 : ∀ m ∈ group8, valid m := by decide +kernel
private def group9 : List ℕ := [6815, 6820, 6821, 6823, 6824, 6825, 6826, 6827, 6828, 6829, 6830, 6831, 6840, 6841, 6843, 6844, 6845, 6875, 6876, 6877, 6887, 6890]
private theorem checked9 : ∀ m ∈ group9, valid m := by decide +kernel
private def group10 : List ℕ := [6891, 6892, 6893, 6894, 6904, 6905, 6908, 7068, 7069, 7070, 7084, 7085, 7086, 7088, 7089, 7090, 7091, 7092, 7093, 7094, 7100, 7152]
private theorem checked10 : ∀ m ∈ group10, valid m := by decide +kernel
private def group11 : List ℕ := [7153, 7154, 7156, 7740, 7741, 7804, 7860, 7861, 7862, 7864, 7865, 7866, 7868, 15260, 15276, 15796, 39376, 39377, 39379, 39408, 39409, 39441]
private theorem checked11 : ∀ m ∈ group11, valid m := by decide +kernel
private def group12 : List ℕ := [39443, 39447, 39455, 39456, 39457, 39458, 39459, 39462, 39463, 39470, 39471, 39473, 39475, 39479, 39509, 39511, 39516, 39517, 39518, 39522, 39523, 39524]
private theorem checked12 : ∀ m ∈ group12, valid m := by decide +kernel
private def group13 : List ℕ := [39525, 39526, 39527, 39532, 39533, 39534, 39536, 39537, 39538, 39539, 39540, 39541, 39542, 39548, 39642, 39654, 39658, 39664, 39665, 39666, 39672, 39920]
private theorem checked13 : ∀ m ∈ group13, valid m := by decide +kernel
private def group14 : List ℕ := [40496, 40497, 40498, 40499, 40502, 40562, 40564, 41952, 41953, 41954, 41955, 41958, 41964, 42047, 42096, 42097, 42099, 42100, 42101, 42103, 42108, 42109]
private theorem checked14 : ∀ m ∈ group14, valid m := by decide +kernel
private def group15 : List ℕ := [42218, 42219, 42220, 42221, 42222, 42232, 42233, 42234, 42412, 42413, 42414, 42418, 42419, 42422, 43814, 43815, 43821, 43868, 43878, 43884, 43888, 43889]
private theorem checked15 : ∀ m ∈ group15, valid m := by decide +kernel
private def group16 : List ℕ := [43892, 44008, 44280, 44336, 44337, 44339, 44340, 44341, 44342, 44348, 44404, 44460, 44466, 44472, 44856, 48048, 48560, 48689, 48690, 48692, 58931, 375841]
private theorem checked16 : ∀ m ∈ group16, valid m := by decide +kernel

private theorem checked (m : ℕ) (h : m ∈ representatives) : valid m := by
  change m ∈ (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16) at h
  simp only [List.mem_append, or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact checked0 m h
  · exact checked1 m h
  · exact checked2 m h
  · exact checked3 m h
  · exact checked4 m h
  · exact checked5 m h
  · exact checked6 m h
  · exact checked7 m h
  · exact checked8 m h
  · exact checked9 m h
  · exact checked10 m h
  · exact checked11 m h
  · exact checked12 m h
  · exact checked13 m h
  · exact checked14 m h
  · exact checked15 m h
  · exact checked16 m h

theorem permutation_count : Fintype.card Perm = 5040 := by
  rw [Fintype.card_perm,Fintype.card_fin]
  decide

theorem representatives_nonisomorphic (a b : ℕ) (ha : a ∈ representatives)
    (hb : b ∈ representatives) (p : Perm)
    (e : ∀ i j, adjacency a i j = adjacency b (p i) (p j)) : a = b := by
  have t : signature (adjacency a) = signature (adjacency b) := by
    rw [show adjacency a = (fun i j => adjacency b (p i) (p j)) from funext fun i => funext (e i)]
    exact signature_relabel _ _
  exact (checked a ha).2.symm.trans ((congrArg identify t).trans (checked b hb).2)

theorem adjacency_mask (X : Config 2 7) (i j : Fin 7) (ne : i ≠ j) :
    adjacency (mask X) i j = (edge X i j).toNat := by
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := readMask X rfl
  have f (a b : Fin 7) : edge X b a = edge X a b := by unfold edge; rw [sym X a b]
  unfold adjacency
  simp only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20]
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | rfl |
    exact congrArg Bool.toNat (f _ _).symm

end
end MorseAnd2DLJ.Seven
