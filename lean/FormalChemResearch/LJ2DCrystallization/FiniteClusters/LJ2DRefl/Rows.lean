module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ2DRefl.Force

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness MorseAnd2DLJ.Pilot
namespace MorseAnd2DLJ.Replay
noncomputable section
set_option maxHeartbeats 1000000

-- Integer row arithmetic remains in Pilot. Factors can be sparse, reordered,
-- or repeated. The real Gram identity is required for each matrix entry.
variable {ι : Type} {z : List ℝ} {n : ℕ}

def combine (r : ι → Row) : List (ι × ℤ) → Row
  | [] => []
  | (i,w)::xs => plus (times w (r i)) (combine r xs)

def evaluate (f : ι → ℝ) : List (ι × ℤ) → ℝ
  | [] => 0
  | (i,w)::xs => w * f i + evaluate f xs

theorem dotCombine (r : ι → Row) (xs : List (ι × ℤ)) :
    dot (combine r xs) z = evaluate (fun i => dot (r i) z) xs := by
  induction xs with
  | nil => simp [combine,dot,evaluate]
  | cons x xs ih => cases x; rw [combine,dot_plus,dot_times,ih,evaluate]

def factor (M : ι → ι → Row) (xs : List (ι × ℤ)) :=
  combine (fun i => combine (M i) xs) xs

theorem factorSound {M : ι → ι → Row} (x y : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (entry : ∀ i j, dot (M i j) z = x i*x j + y i*y j + c)
    (xs : List (ι × ℤ)) : Valid z (factor M xs) := by
  have ev (a b d : ℝ) (l : List (ι × ℤ)) :
      evaluate (fun j => a*x j+b*y j+d) l =
        a*evaluate x l+b*evaluate y l+d*evaluate (fun _ => 1) l := by
    induction l with
    | nil => simp [evaluate]
    | cons t l ih => cases t; simp only [evaluate,ih]; ring
  unfold Valid factor
  simp only [dotCombine,entry,ev]
  have eq : (fun i => x i*evaluate x xs+y i*evaluate y xs+c*evaluate (fun _ => 1) xs) =
      (fun i => evaluate x xs*x i+evaluate y xs*y i+c*evaluate (fun _ => 1) xs) := by
    funext i; ring
  rw [eq,ev]
  nlinarith only [sq_nonneg (evaluate x xs),sq_nonneg (evaluate y xs),
    mul_nonneg hc (sq_nonneg (evaluate (fun _ => 1) xs))]

theorem shorFactor {M : ι → ι → Row} (x : ι → ℝ)
    (entry : ∀ i j, dot (M i j) z = x i*x j)
    (xs : List (ι × ℤ)) : Valid z (factor M xs) :=
  factorSound x (fun _ => 0) 0 le_rfl (by simp [entry]) xs

theorem centerFactor (X : Config 2 n) {M : Fin n → Fin n → Row}
    (entry : ∀ i j, dot (M i j) z =
      (n:ℝ)^2 * gramFromDistances X i j + n)
    (xs : List (Fin n × ℤ)) : Valid z (factor M xs) := by
  apply factorSound (fun i => (n:ℝ)*centered X i 0)
    (fun i => (n:ℝ)*centered X i 1) n (by positivity)
  intro i j
  rw [entry,show gramFromDistances X = centeredGram X from (centered_gram_eq_double_centered X).symm]
  simp only [centeredGram,coordDot,Fin.sum_univ_two]; ring

theorem tensorFactor (X : Config 2 n) {M : Edge n → Edge n → Row}
    (entry : ∀ e f, dot (M e f) z =
      (sqDist X e.val.1 f.val.2 + sqDist X e.val.2 f.val.1 -
       sqDist X e.val.1 f.val.1 - sqDist X e.val.2 f.val.2)^2 -
       2*edgeSqDist X e*edgeSqDist X f)
    (xs : List (Edge n × ℤ)) : Valid z (factor M xs) := by
  let a := fun e : Edge n => edgeVec X e 0 ^ 2 - edgeVec X e 1 ^ 2
  let b := fun e : Edge n => 2*edgeVec X e 0*edgeVec X e 1
  apply factorSound (fun e => a e+b e) (fun e => a e-b e) 0 le_rfl
  intro e f
  rw [entry]
  have h := edge_inner_eq_sqDist X e f
  rw [show sqDist X e.val.1 f.val.2 + sqDist X e.val.2 f.val.1 -
       sqDist X e.val.1 f.val.1 - sqDist X e.val.2 f.val.2 =
       2*coordDot (edgeVec X e) (edgeVec X f) by linarith only [h]]
  simp only [a,b,coordDot,edgeSqDist,sqDist,edgeVec,Fin.sum_univ_two]
  ring

-- Keep and outside are sets of unordered edges. The bound for the retained
-- cluster must come from induction. The complement can also be the whole set.
def cost (X : Config 2 n) (e : Fin n × Fin n) := ljPair (sqDist X e.1 e.2)

theorem supportCap (X : Config 2 n) (keep : Finset (Fin n × Fin n))
    (sub : keep ⊆ unorderedPairs n) (e : Fin n × Fin n)
    (out : e ∈ unorderedPairs n \ keep) (m : Fin n × Fin n → ℝ)
    {U L : ℝ} (energy : ljEnergy 2 n X ≤ U) (prior : L ≤ ∑ f ∈ keep, cost X f)
    (bounds : ∀ f ∈ ((unorderedPairs n \ keep).erase e), m f ≤ cost X f) :
    cost X e ≤ U - L - ∑ f ∈ ((unorderedPairs n \ keep).erase e), m f := by
  have split := Finset.sum_sdiff sub (f := cost X)
  have peel := Finset.sum_erase_add (unorderedPairs n \ keep) (cost X) out
  change ∑ f ∈ unorderedPairs n, cost X f ≤ U at energy
  linarith only [split,peel,energy,prior,Finset.sum_le_sum bounds]

theorem clipLower {q a cap : ℝ} (pos : 0 < q) (ha : 0 < a) (h1 : a ≤ 1)
    (cover : cap ≤ ljPair a) (en : ljPair q ≤ cap) : a ≤ q := by
  by_contra! h
  exact (ljPair_strictAntiOn ⟨pos,h.le.trans h1⟩ ⟨ha,h1⟩ h).not_ge (en.trans cover)

end
end MorseAnd2DLJ.Replay
