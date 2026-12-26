module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Alignment
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Taylor
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Model

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


theorem refined_lower (X : Points 2 6) (hs : rigidSlice reference (X-reference))
    (hx : frobSq (X-reference) ≤ (12/100)^2) (reg : region X)
    : -187165487/20000000 + 1/2*frobSq (X-reference) ≤ ljEnergy 2 6 X := by
  let D := X-reference
  have step (i j : Fin 6) : sqDist X i j-sqDist fan i j =
      2*projection fan D i j+sqDist D i j := by
    have subval (k : Fin 6) (a : Fin 2) : D k a = X k a - fan k a := rfl
    simp only [projection,sqDist,subval,Fin.sum_univ_two]
    ring
  have small (i j : Fin 6) (ne : i ≠ j) : sqDist D i j ≤ 2*(12/100)^2 :=
    (spanEdge D i j ne).trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  have pos (i j : Fin 6) : 0 ≤ sqDist D i j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨r01,r03,r04,r12,r14,r23,r02,r05,r13,r15,r24,r25,r34,r35,r45⟩ := reg
  have b : model D ≤ ljEnergy 2 6 X := by
    norm_num [ljEnergy,pairs6]
    unfold model
    have l01 := longTerm (a:=(sqDist fan 0 1)) (b:=-7808968791/100000000000) (k:=39192353/500000000)
      (by norm_num [sqDist,fan,Fin.sum_univ_two]) r01
      (by norm_num [sqDist,fan,Fin.sum_univ_two,ljPair])
      (by norm_num [sqDist,fan,Fin.sum_univ_two,Curvature.g])
      (small 0 1 (by decide)) (pos 0 1) (step 0 1)
    have l02 := shortTerm (a:=(sqDist fan 0 2)) (b:=-99999884049/100000000000) (k:=3225801/500000000)
      (by norm_num [sqDist,fan,Fin.sum_univ_two]) r02
      (by norm_num [sqDist,fan,Fin.sum_univ_two,ljPair])
      (by norm_num [sqDist,fan,Fin.sum_univ_two,Curvature.g])
      (small 0 2 (by decide)) (pos 0 2) (step 0 2)
    have l03 := longTerm (a:=(sqDist fan 0 3)) (b:=-1599870103/50000000000) (k:=1202803/50000000)
      (by norm_num [sqDist,fan,Fin.sum_univ_two]) r03
      (by norm_num [sqDist,fan,Fin.sum_univ_two,ljPair])
      (by norm_num [sqDist,fan,Fin.sum_univ_two,Curvature.g])
      (small 0 3 (by decide)) (pos 0 3) (step 0 3)
    have l04 := longTerm (a:=(sqDist fan 0 4)) (b:=-1481271291/20000000000) (k:=36549137/500000000)
      (by norm_num [sqDist,fan,Fin.sum_univ_two]) r04
      (by norm_num [sqDist,fan,Fin.sum_univ_two,ljPair])
      (by norm_num [sqDist,fan,Fin.sum_univ_two,Curvature.g])
      (small 0 4 (by decide)) (pos 0 4) (step 0 4)
    have l05 := shortTerm (a:=(sqDist fan 0 5)) (b:=-49904143799/50000000000) (k:=-139078847/500000000)
      (by norm_num [sqDist,fan,Fin.sum_univ_two]) r05
      (by norm_num [sqDist,fan,Fin.sum_univ_two,ljPair])
      (by norm_num [sqDist,fan,Fin.sum_univ_two,Curvature.g])
      (small 0 5 (by decide)) (pos 0 5) (step 0 5)
    have l12 := longTerm (a:=(sqDist fan 1 2)) (b:=-1599870103/50000000000) (k:=1202803/50000000)
      (by norm_num [sqDist,fan,Fin.sum_univ_two]) r12
      (by norm_num [sqDist,fan,Fin.sum_univ_two,ljPair])
      (by norm_num [sqDist,fan,Fin.sum_univ_two,Curvature.g])
      (small 1 2 (by decide)) (pos 1 2) (step 1 2)
    have l13 := shortTerm (a:=(sqDist fan 1 3)) (b:=-99999884049/100000000000) (k:=3225801/500000000)
      (by norm_num [sqDist,fan,Fin.sum_univ_two]) r13
      (by norm_num [sqDist,fan,Fin.sum_univ_two,ljPair])
      (by norm_num [sqDist,fan,Fin.sum_univ_two,Curvature.g])
      (small 1 3 (by decide)) (pos 1 3) (step 1 3)
    have l14 := longTerm (a:=(sqDist fan 1 4)) (b:=-1481271291/20000000000) (k:=36549137/500000000)
      (by norm_num [sqDist,fan,Fin.sum_univ_two]) r14
      (by norm_num [sqDist,fan,Fin.sum_univ_two,ljPair])
      (by norm_num [sqDist,fan,Fin.sum_univ_two,Curvature.g])
      (small 1 4 (by decide)) (pos 1 4) (step 1 4)
    have l15 := shortTerm (a:=(sqDist fan 1 5)) (b:=-49904143799/50000000000) (k:=-139078847/500000000)
      (by norm_num [sqDist,fan,Fin.sum_univ_two]) r15
      (by norm_num [sqDist,fan,Fin.sum_univ_two,ljPair])
      (by norm_num [sqDist,fan,Fin.sum_univ_two,Curvature.g])
      (small 1 5 (by decide)) (pos 1 5) (step 1 5)
    have l23 := longTerm (a:=(sqDist fan 2 3)) (b:=-7360553871/100000000000) (k:=72502359/1000000000)
      (by norm_num [sqDist,fan,Fin.sum_univ_two]) r23
      (by norm_num [sqDist,fan,Fin.sum_univ_two,ljPair])
      (by norm_num [sqDist,fan,Fin.sum_univ_two,Curvature.g])
      (small 2 3 (by decide)) (pos 2 3) (step 2 3)
    have l24 := shortTerm (a:=(sqDist fan 2 4)) (b:=-99988411533/100000000000) (k:=-65518587/1000000000)
      (by norm_num [sqDist,fan,Fin.sum_univ_two]) r24
      (by norm_num [sqDist,fan,Fin.sum_univ_two,ljPair])
      (by norm_num [sqDist,fan,Fin.sum_univ_two,Curvature.g])
      (small 2 4 (by decide)) (pos 2 4) (step 2 4)
    have l25 := shortTerm (a:=(sqDist fan 2 5)) (b:=-99957293099/100000000000) (k:=-127422157/1000000000)
      (by norm_num [sqDist,fan,Fin.sum_univ_two]) r25
      (by norm_num [sqDist,fan,Fin.sum_univ_two,ljPair])
      (by norm_num [sqDist,fan,Fin.sum_univ_two,Curvature.g])
      (small 2 5 (by decide)) (pos 2 5) (step 2 5)
    have l34 := shortTerm (a:=(sqDist fan 3 4)) (b:=-99988411533/100000000000) (k:=-65518587/1000000000)
      (by norm_num [sqDist,fan,Fin.sum_univ_two]) r34
      (by norm_num [sqDist,fan,Fin.sum_univ_two,ljPair])
      (by norm_num [sqDist,fan,Fin.sum_univ_two,Curvature.g])
      (small 3 4 (by decide)) (pos 3 4) (step 3 4)
    have l35 := shortTerm (a:=(sqDist fan 3 5)) (b:=-99957293099/100000000000) (k:=-127422157/1000000000)
      (by norm_num [sqDist,fan,Fin.sum_univ_two]) r35
      (by norm_num [sqDist,fan,Fin.sum_univ_two,ljPair])
      (by norm_num [sqDist,fan,Fin.sum_univ_two,Curvature.g])
      (small 3 5 (by decide)) (pos 3 5) (step 3 5)
    have l45 := shortTerm (a:=(sqDist fan 4 5)) (b:=-49968983191/50000000000) (k:=-154422473/1000000000)
      (by norm_num [sqDist,fan,Fin.sum_univ_two]) r45
      (by norm_num [sqDist,fan,Fin.sum_univ_two,ljPair])
      (by norm_num [sqDist,fan,Fin.sum_univ_two,Curvature.g])
      (small 4 5 (by decide)) (pos 4 5) (step 4 5)
    linarith only [l01,l02,l03,l04,l05,l12,l13,l14,l15,l23,l24,l25,l34,l35,l45]
  exact (model_bound D hs).trans b

end
end MorseAnd2DLJ.Six
