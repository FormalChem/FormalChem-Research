module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Complete.Curvature
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Complete.Frame
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Cones

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Rhombus
open Curvature MorseAnd2DLJ.Frame
noncomputable section

def diamond (a b : ℝ) : Config 2 4 :=
  ![![Real.sqrt a / 2,0],![-Real.sqrt a / 2,0],![0,Real.sqrt b / 2],![0,-Real.sqrt b / 2]]

def value (a b : ℝ) := ljPair a + ljPair b + 4*ljPair ((a+b)/4)

theorem distances {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let Y := diamond a b
    sqDist Y 0 1 = a ∧ sqDist Y 2 3 = b ∧
    sqDist Y 0 2 = (a+b)/4 ∧ sqDist Y 0 3 = (a+b)/4 ∧
    sqDist Y 1 2 = (a+b)/4 ∧ sqDist Y 1 3 = (a+b)/4 := by
  simp [sqDist,diamond,Fin.sum_univ_two]
  constructor
  · convert Real.sq_sqrt ha.le using 1
    ring
  constructor
  · convert Real.sq_sqrt hb.le using 1
    ring
  repeat' first | constructor | linarith only [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]

theorem compare (X : Config 2 4) (h : GlobalMinimizer (ljEnergy 2 4) X)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ljEnergy 2 4 X ≤ value a b := by
  obtain ⟨h01,h23,h02,h03,h12,h13⟩ := distances ha hb
  have hf : CollisionFree (diamond a b) := by
    suffices t : ∀ i j, i < j → 0 < sqDist (diamond a b) i j by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h'|h'
      · exact t i j h'
      · rw [show sqDist (diamond a b) i j = sqDist (diamond a b) j i by
          simp only [sqDist,Fin.sum_univ_two]; ring]
        exact t j i h'
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij <;> norm_num [h01,h02,h03,h12,h13,h23] <;> linarith
  refine (h.2 _ hf).trans_eq ?_
  norm_num [ljEnergy,Pilot.pairs4,value,h01,h02,h03,h12,h13,h23]
  ring

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Rhombus_avg {x y : ℝ} (hx : x ∈ band) (hy : y ∈ band) : (x+y)/2 ∈ band := by
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem equal_sides {a b x y z w : ℝ}
    (ha : 26/10 ≤ a) (hx : x ∈ band) (hy : y ∈ band) (hz : z ∈ band) (hw : w ∈ band)
    (ht : 0 ≤ x+y+z+w-a-b ∧ x+y+z+w-a-b ≤ 2*spread x y z w)
    (he : ljPair a + ljPair b + ljPair x + ljPair y + ljPair z + ljPair w ≤
      value (x+y+z+w-b) b) :
    x = (a+b)/4 ∧ y = (a+b)/4 ∧ z = (a+b)/4 ∧ w = (a+b)/4 := by
  have h := short (_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Rhombus_avg hx hy) (_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Rhombus_avg hz hw)
  rw [show ((x+y)/2+(z+w)/2)/2 = (x+y+z+w-b+b)/4 by ring] at h
  have q := cost ha (show a ≤ x+y+z+w-b by linarith [ht.1])
  unfold value at he
  have hs : spread x y z w ≤ 0 := by
    unfold spread at *
    linarith only [h,he,q,ht.2,short hx hy,short hz hw]
  have t : x+y+z+w-a-b = 0 := by linarith [ht.1,ht.2]
  unfold spread at hs
  have p : x-y = 0 := by nlinarith [sq_nonneg (z-w),sq_nonneg (x+y-z-w)]
  have r : z-w = 0 := by nlinarith [sq_nonneg (x-y),sq_nonneg (x+y-z-w)]
  have s : x+y-z-w = 0 := by nlinarith [sq_nonneg (x-y),sq_nonneg (z-w)]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem parameters {a b c d : ℝ} (ha : 26/10 ≤ a) (hc : 26/10 ≤ c)
    (hb : b ∈ band) (hd : d ∈ band) (hu : (a+b)/4 ∈ band) (hv : (c+d)/4 ∈ band)
    (h : value a b + value c d ≤ 2 * value ((a+c)/2) ((b+d)/2)) :
    a = c ∧ b = d := by
  have s := short hu hv
  rw [show ((a+b)/4+(c+d)/4)/2 = ((a+c)/2+(b+d)/2)/4 by ring] at s
  unfold value at h
  have e : (a-c)^2 + (b-d)^2 ≤ 0 := by
    linarith only [h,s,short hb hd,long ha hc,sq_nonneg (a-c+2*(b-d)),
      sq_nonneg (b-d),sq_nonneg (a-c)]
  constructor <;> nlinarith [sq_nonneg (a-c),sq_nonneg (b-d)]
end
end MorseAnd2DLJ.Rhombus
