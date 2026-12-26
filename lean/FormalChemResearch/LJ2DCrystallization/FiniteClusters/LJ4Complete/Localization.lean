module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Complete.Contraction
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Complete.Rhombus

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Reduced
open Curvature Rhombus
noncomputable section

theorem critical {X : Config 2 4} (h : GlobalMinimizer (ljEnergy 2 4) X)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (he : ljEnergy 2 4 X = value a b) :
    sideStep ((a+b)/4) b = (a+b)/4 ∧ baseStep ((a+b)/4) b = b := by
  have m : IsLocalMin (fun t => value t b) a := by
    filter_upwards [lt_mem_nhds ha] with t ht using he.symm.trans_le (Rhombus.compare X h ht hb)
  have n : IsLocalMin (fun t => value a t) b := by
    filter_upwards [lt_mem_nhds hb] with t ht using he.symm.trans_le (Rhombus.compare X h ha ht)
  have p := first (show 0 < (a+b)/4 by positivity)
  have u : HasDerivAt (fun t => value t b) (g a + g ((a+b)/4)) a := by
    convert ((first ha).add_const (ljPair b)).add
      ((p.comp a (((hasDerivAt_id' a).add_const b).div_const 4)).const_mul 4) using 1
    · rfl
    ring
  have v : HasDerivAt (fun t => value a t) (g b + g ((a+b)/4)) b := by
    convert ((first hb).const_add (ljPair a)).add
      ((p.comp b (((hasDerivAt_id' b).const_add a).div_const 4)).const_mul 4) using 1
    · rfl
    ring
  unfold sideStep baseStep
  rw [show 4*((a+b)/4)-b = a by ring]
  constructor <;> linarith [m.hasDerivAt_eq_zero u,n.hasDerivAt_eq_zero v]

/-- The strict branch choices in node order 0,1,3,5,7,9,11,14,16,18,20,22,24
of N4/localization.json.gz. They select 26, excluding all thirteen siblings. -/
def path26 (X : Config 2 4) : Prop :=
  sqDist X 0 2 < 7862535978869497/4503599627370496 ∧
  sqDist X 2 3 < 7862535978869497/4503599627370496 ∧
  sqDist X 0 2 < 1433552470232667/1125899906842624 ∧
  sqDist X 2 3 < 1433552470232667/1125899906842624 ∧
  sqDist X 0 2 < 4670046831961253/4503599627370496 ∧
  sqDist X 2 3 < 4670046831961253/4503599627370496 ∧
  6401329191177605/2251799813685248 < sqDist X 0 1 ∧
  8275930614953091/9007199254740992 < sqDist X 0 2 ∧
  8275930614953091/9007199254740992 < sqDist X 0 3 ∧
  8275930614953091/9007199254740992 < sqDist X 1 2 ∧
  8275930614953091/9007199254740992 < sqDist X 1 3 ∧
  8275930614953091/9007199254740992 < sqDist X 2 3 ∧
  3286098371539809/1125899906842624 < sqDist X 0 1

def reference := diamond (4*side-base) base

theorem localize (X : Config 2 4) (h : GlobalMinimizer (ljEnergy 2 4) X)
    (a b : ℝ) (ha : 26/10 ≤ a) (hb : b ∈ band) (hs : (a+b)/4 ∈ band)
    (he : ljEnergy 2 4 X = value a b)
    (p : sqDist X 0 1 = a) (q : sqDist X 2 3 = b)
    (x : sqDist X 0 2 = (a+b)/4) (y : sqDist X 0 3 = (a+b)/4)
    (z : sqDist X 1 2 = (a+b)/4) (w : sqDist X 1 3 = (a+b)/4) :
    path26 X ∧ distanceError X reference ≤ 3/10^17 := by
  obtain ⟨u,v⟩ := critical h (show 0 < a by linarith) (show 0 < b by linarith [hb.1]) he
  obtain ⟨ds,db⟩ := locate hs hb u v
  rw [abs_le] at ds db
  have da : |a-(4*side-base)| ≤ 5/1000000000 := by
    rw [abs_le]
    constructor <;> linarith
  constructor
  · unfold path26
    rw [p,q,x,y,z,w]
    unfold side at ds
    unfold base at db
    repeat' apply And.intro
    all_goals linarith only [ds.1,ds.2,db.1,db.2]
  · obtain ⟨d01,d23,d02,d03,d12,d13⟩ := distances
      (show 0 < 4*side-base by norm_num [side,base]) (show 0 < base by norm_num [base])
    simp [distanceError,Pilot.pairs4,reference,d01,d23,d02,d03,d12,d13,p,q,x,y,z,w]
    have sq (t r : ℝ) (ht : |t| ≤ r) : t^2 ≤ r^2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg t) ht 2
    linarith only [sq _ _ da,sq _ _ (abs_le.mpr ds),sq _ _ (abs_le.mpr db)]
end
end MorseAnd2DLJ.Reduced
