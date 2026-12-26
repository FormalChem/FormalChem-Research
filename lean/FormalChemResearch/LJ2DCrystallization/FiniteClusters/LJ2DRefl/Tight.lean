module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ2DRefl.Bands

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness
namespace MorseAnd2DLJ.Replay
noncomputable section
set_option maxHeartbeats 4500000

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_weak269 {q : ℝ} (h : (2237/2500:ℝ)^2 ≤ q) (w : -1/10 ≤ ljPair q) :
    269/100 ≤ q := by
  have lo := weakLong h w
  by_contra! hn
  have hi := ljPair_strictMonoOn (show (1:ℝ) ≤ q by linarith)
    (show (1:ℝ) ≤ 269/100 by norm_num) hn
  have : ljPair (269/100) < -1/10 := by norm_num [ljPair]
  linarith

def _ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_site (X : Config 2 6) (a b i : Fin 6) : Site :=
  ⟨sqDist X a i,sqDist X b i,2*altitude X 0 1 i⟩

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_shapeL (X : Config 2 6) (i : Fin 6) :
    (_ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_site X 0 1 i).realized (sqDist X 0 1) := by
  simp only [Site.realized,Site.d,_ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_site,sqDist,Fin.sum_univ_two,altitude]; ring

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_shapeR (X : Config 2 6) (i : Fin 6) :
    (_ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_site X 1 0 i).realized (sqDist X 0 1) := by
  simp only [Site.realized,Site.d,_ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_site,sqDist,Fin.sum_univ_two,altitude]; ring

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_localPair (X : Config 2 6) (a b i j : Fin 6)
    (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) (h : 4/5 ≤ sqDist X i j) :
    Within (sqDist X 0 1) (_ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_site X a b i) (_ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_site X a b j) := by
  apply le_trans (mul_le_mul_of_nonneg_left h (show 0 ≤ 4*sqDist X 0 1 by
    simp only [sqDist,Fin.sum_univ_two]; positivity))
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [Site.d,_ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_site,sqDist,Fin.sum_univ_two,altitude] <;> exact le_of_eq (by ring)

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_crossPair (X : Config 2 6) (i j : Fin 6) :
    Across (sqDist X 0 1) (_ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_site X 0 1 i) (_ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_site X 1 0 j) (sqDist X i j) := by
  simp only [Across,Site.d,_ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_site,sqDist,Fin.sum_univ_two,altitude]; ring

-- N6/exclusion/121.tight.json.gz. The two five-point deletion rows are
-- induction premises. The stronger root argument covers all four leaves.
theorem tight121 (X : Config 2 6)
    (energy : ljEnergy 2 6 X ≤ -935827434899/100000000000)
    (sep : ∀ i j, i ≠ j → (2237/2500:ℝ)^2 ≤ sqDist X i j)
    (prior : ∀ f : Fin 5 ↪ Fin 6, -1435604751/200000000 ≤ ljEnergy 2 5 (fun i => X (f i)))
    (mask : weakPairs (fun r => ljPair (r^2)) X (1/10) =
      {(0,1),(0,4),(0,5),(1,2),(1,3)}) : False := by
  have radius (i j : Fin 6) (ne : i ≠ j) : 4/5 ≤ sqDist X i j := by
    linarith only [sep i j ne]
  have classify (i j : Fin 6) (lt : i < j) :
      (i,j) ∈ ({(0,1),(0,4),(0,5),(1,2),(1,3)} : Finset (Fin 6 × Fin 6)) ↔
        -1/10 ≤ ljPair (sqDist X i j) := by
    rw [← mask]
    simp [weakPairs,unorderedPairs,lt,pairEnergy,
      Real.sq_sqrt (show 0 ≤ sqDist X i j by linarith [radius i j lt.ne])]
    norm_num
  have w01 := (classify 0 1 (by decide)).mp (by decide)
  have w04 := (classify 0 4 (by decide)).mp (by decide)
  have w05 := (classify 0 5 (by decide)).mp (by decide)
  have w12 := (classify 1 2 (by decide)).mp (by decide)
  have w13 := (classify 1 3 (by decide)).mp (by decide)
  have e02 := ljPair_ge_neg_one (sqDist X 0 2)
  have e03 := ljPair_ge_neg_one (sqDist X 0 3)
  have e14 := ljPair_ge_neg_one (sqDist X 1 4)
  have e15 := ljPair_ge_neg_one (sqDist X 1 5)
  have pairs5 : unorderedPairs 5 = {(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)} :=
    by decide +kernel
  have pairs6 : unorderedPairs 6 = {(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),
      (2,3),(2,4),(2,5),(3,4),(3,5),(4,5)} := by decide +kernel
  have del0 := prior ⟨![1,2,3,4,5], by
    intro i j; fin_cases i <;> fin_cases j <;> decide⟩
  have del1 := prior ⟨![0,2,3,4,5], by
    intro i j; fin_cases i <;> fin_cases j <;> decide⟩
  norm_num [ljEnergy,pairs5,pairs6] at del0 del1 energy
  change -(1435604751/200000000) ≤ ljPair (sqDist X 1 2) + (ljPair (sqDist X 1 3) + (ljPair (sqDist X 1 4) + (ljPair (sqDist X 1 5) + (ljPair (sqDist X 2 3) + (ljPair (sqDist X 2 4) + (ljPair (sqDist X 2 5) + (ljPair (sqDist X 3 4) + (ljPair (sqDist X 3 5) + (ljPair (sqDist X 4 5)))))))))) at del0
  change -(1435604751/200000000) ≤ ljPair (sqDist X 0 2) + (ljPair (sqDist X 0 3) + (ljPair (sqDist X 0 4) + (ljPair (sqDist X 0 5) + (ljPair (sqDist X 2 3) + (ljPair (sqDist X 2 4) + (ljPair (sqDist X 2 5) + (ljPair (sqDist X 3 4) + (ljPair (sqDist X 3 5) + (ljPair (sqDist X 4 5)))))))))) at del1
  have star0 : ljPair (sqDist X 0 1) + ljPair (sqDist X 0 2) + ljPair (sqDist X 0 3) +
      ljPair (sqDist X 0 4) + ljPair (sqDist X 0 5) ≤ -218025/100000 := by
    linarith only [energy,del0]
  have star1 : ljPair (sqDist X 0 1) + ljPair (sqDist X 1 2) + ljPair (sqDist X 1 3) +
      ljPair (sqDist X 1 4) + ljPair (sqDist X 1 5) ≤ -218025/100000 := by
    linarith only [energy,del1]
  let i : Bool → Fin 6 := fun b => if b then 3 else 2
  let j : Bool → Fin 6 := fun b => if b then 5 else 4
  apply frameImpossible (q := sqDist X 0 1) (p := fun t => _ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_site X 0 1 (i t))
    (r := fun t => _ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_site X 1 0 (j t)) (s := fun t u => sqDist X (i t) (j u))
  refine ⟨_ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_weak269 (sep 0 1 (by decide)) w01,w01,?_,?_,fun _ _ => _ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_crossPair X _ _,?_,?_⟩
  · refine ⟨fun _ => _ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_shapeL X _,?_,?_,?_,?_,?_,_ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_localPair X _ _ 2 3 (Or.inl ⟨rfl,rfl⟩)
      (radius 2 3 (by decide))⟩
    · intro t; exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 4/5)
        (radius 0 (i t) (by cases t <;> decide))
    · intro t; cases t
      · exact _ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_weak269 (sep 1 2 (by decide)) w12
      · exact _ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_weak269 (sep 1 3 (by decide)) w13
    · intro t; cases t <;> simp [_ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_site,i] <;> linarith only [star0,e02,e03,w04,w05]
    · intro t; cases t <;> simp [_ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_site,i] <;> linarith only [star1,e14,e15,w12,w13]
    · simp [_ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_site,i]; linarith only [star1,e14,e15]
  · refine ⟨fun _ => _ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_shapeR X _,?_,?_,?_,?_,?_,_ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_localPair X _ _ 4 5 (Or.inr ⟨rfl,rfl⟩)
      (radius 4 5 (by decide))⟩
    · intro t; exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 4/5)
        (radius 1 (j t) (by cases t <;> decide))
    · intro t; cases t
      · exact _ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_weak269 (sep 0 4 (by decide)) w04
      · exact _ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_weak269 (sep 0 5 (by decide)) w05
    · intro t; cases t <;> simp [_ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_site,j] <;> linarith only [star1,e14,e15,w12,w13]
    · intro t; cases t <;> simp [_ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_site,j] <;> linarith only [star0,e02,e03,w04,w05]
    · simp [_ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Tight_site,j]; linarith only [star0,e02,e03]
  · intro t u
    have lt : i t < j u := by cases t <;> cases u <;> decide
    have strong := mt (classify _ _ lt).mpr (by cases t <;> cases u <;> decide)
    exact ⟨radius _ _ lt.ne,clipUpper (by norm_num)
      (show -1/10 ≤ ljPair (2692/1000) by norm_num [ljPair]) (le_of_not_ge strong)⟩
  · have e23 := ljPair_ge_neg_one (sqDist X 2 3)
    have e45 := ljPair_ge_neg_one (sqDist X 4 5)
    simp [i,j]
    linarith only [energy,e02,e03,e14,e15,w04,w05,w12,w13,e23,e45]

end
end MorseAnd2DLJ.Replay
