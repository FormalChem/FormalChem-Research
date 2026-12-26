module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Rows

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness
namespace MorseAnd2DLJ.Replay
noncomputable section
variable {n : ℕ}

def altitude (X : Config 2 n) (a b i : Fin n) :=
  (X b 0-X a 0)*(X i 1-X a 1) - (X b 1-X a 1)*(X i 0-X a 0)

theorem project (X : Config 2 n) (a b i j : Fin n) :
    4*sqDist X a b*sqDist X i j =
      (sqDist X i a-sqDist X i b-(sqDist X j a-sqDist X j b))^2 +
      4*(altitude X a b i-altitude X a b j)^2 := by
  simp only [sqDist, Fin.sum_univ_two, altitude]
  ring

theorem heightBound (X : Config 2 n) (a b i : Fin n) :
    altitude X a b i ^ 2 ≤ sqDist X a b * sqDist X i a := by
  have h := project X a b i a
  simp [show altitude X a b a = 0 by unfold altitude; ring] at h
  linarith [sq_nonneg (sqDist X i a-sqDist X i b-(sqDist X a a-sqDist X a b))]

theorem opposite (X : Config 2 n) (a b i j : Fin n)
    (ab : 4/5 ≤ sqDist X a b) (ij : 268/100 ≤ sqDist X i j)
    (ia : sqDist X i a ∈ Set.Icc (4/5:ℝ) (7/5))
    (ib : sqDist X i b ∈ Set.Icc (4/5:ℝ) (7/5))
    (ja : sqDist X j a ∈ Set.Icc (4/5:ℝ) (7/5))
    (jb : sqDist X j b ∈ Set.Icc (4/5:ℝ) (7/5)) :
    altitude X a b i * altitude X a b j < 0 := by
  let d := sqDist X i a-sqDist X i b-(sqDist X j a-sqDist X j b)
  have hd : d^2 ≤ (6/5:ℝ)^2 := by
    apply sq_le_sq'
    · dsimp [d]; linarith [ia.1,ib.2,ja.2,jb.1]
    · dsimp [d]; linarith [ia.2,ib.1,ja.1,jb.2]
  have hp : 0 ≤ sqDist X a b := by linarith
  have hi := (heightBound X a b i).trans (mul_le_mul_of_nonneg_left ia.2 hp)
  have hj := (heightBound X a b j).trans (mul_le_mul_of_nonneg_left ja.2 hp)
  have h := mul_le_mul_of_nonneg_left ij hp
  have gap : 7/5*sqDist X a b < (altitude X a b i-altitude X a b j)^2 := by
    dsimp [d] at hd
    linarith only [project X a b i j,h,ab,hd]
  by_contra! hn
  rcases le_total (altitude X a b i ^ 2) (altitude X a b j ^ 2) with hle|hle
  · have h' : altitude X a b i ^ 2 ≤ altitude X a b i * altitude X a b j := by
      apply le_of_sq_le_sq _ hn
      nlinarith only [mul_le_mul_of_nonneg_left hle (sq_nonneg (altitude X a b i))]
    nlinarith
  · have h' : altitude X a b j ^ 2 ≤ altitude X a b i * altitude X a b j := by
      apply le_of_sq_le_sq _ hn
      nlinarith only [mul_le_mul_of_nonneg_left hle (sq_nonneg (altitude X a b j))]
    nlinarith

theorem orientationCycle {x y z : ℝ} (a : x*y < 0) (b : x*z < 0) (c : y*z < 0) : False := by
  have h := mul_pos_of_neg_of_neg a b
  nlinarith only [h,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) c.le]

theorem weakLong {q : ℝ} (lo : (2237/2500:ℝ)^2 ≤ q) (w : -1/10 ≤ ljPair q) :
    268/100 ≤ q := by
  rcases le_total q 1 with h|h
  · have h' := ljPair_strictAntiOn.antitoneOn
      (show (2237/2500:ℝ)^2 ∈ Set.Ioc (0:ℝ) 1 by constructor <;> norm_num)
      ⟨by linarith,h⟩ lo
    have : ljPair ((2237/2500:ℝ)^2) < -1/10 := by norm_num [ljPair]
    linarith
  · by_contra! h'
    have hi := ljPair_strictMonoOn h (show (1:ℝ) ≤ 268/100 by norm_num) h'
    have : ljPair (268/100) < -1/10 := by norm_num [ljPair]
    linarith

theorem clipUpper {q b cap : ℝ} (hb : 1 ≤ b) (hc : cap ≤ ljPair b)
    (he : ljPair q ≤ cap) : q ≤ b := by
  by_contra! h
  exact (ljPair_strictMonoOn hb (hb.trans h.le) h).not_ge (he.trans hc)

end
end MorseAnd2DLJ.Replay
