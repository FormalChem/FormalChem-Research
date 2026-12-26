module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Attainment

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ
noncomputable section
namespace Six

def code (a b c d e f g h i j k l m n o : Bool) : Nat :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat + 64*g.toNat + 128*h.toNat + 256*i.toNat + 512*j.toNat + 1024*k.toNat + 2048*l.toNat + 4096*m.toNat + 8192*n.toNat + 16384*o.toNat

def edge (X : Config 2 6) (i j : Fin 6) : Bool :=
  decide (-(1:ℝ)/10 ≤ ljPair (sqDist X i j))

def mask (X : Config 2 6) : Nat :=
  code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 3 4) (edge X 3 5) (edge X 4 5)

-- Representatives use the least integer in each orbit.
def representatives : List Nat := [0,1,3,36,7,35,37,44,656,15,39,45,60,102,106,120,657,616,31,47,61,103,107,110,121,122,632,617,659,684,692,662,920,63,111,123,126,238,246,615,619,633,655,663,685,691,693,700,760,694,1880,922,921,5905]

def survivors : List Nat := [0,1,3,36,7,35,37,44,656,39,45,60,102,106,120,657,616,103,107,110,121,122,632,617,659,684,692,662,920,615,619,633,685,691,693,700,760,694,1880,922,921,5905]

theorem sizes : representatives.length = 54 ∧ representatives.Nodup ∧
    survivors.length = 42 ∧ survivors.Nodup := by
  decide +kernel

def _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_high (f g h i j k l m n o : Bool) : Nat :=
  f.toNat + 2*g.toNat + 4*h.toNat + 8*i.toNat + 16*j.toNat + 32*k.toNat + 64*l.toNat + 128*m.toNat + 256*n.toNat + 512*o.toNat

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_census : ∀ f g h i j k l m n o : Bool,
    let top := _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_high f g h i j k l m n o;
    top ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_high f g i h j l k n m o →
    top ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_high f h g i k j l m o n →
    top ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_high g f h i j m n k l o →
    top ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_high i g h f n o l m j k →
    top ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_high f j k l g h i m n o →
    top ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_high k m h o j f l g n i →
    top ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_high l n o i j k f m g h →
    top ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_high f k j l h g i m o n →
    top ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_high f j l k g i h n m o →
    top ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_high m g j n h k o f i l →
    ∀ a b c d e : Bool,
    a.toNat+b.toNat+c.toNat+d.toNat+e.toNat+f.toNat+g.toNat+h.toNat+i.toNat+j.toNat+k.toNat+l.toNat+m.toNat+n.toNat+o.toNat ≤ 6 →
    let val := code a b c d e f g h i j k l m n o;
    val ≤ code a b c e d f g i h j l k n m o →
    val ≤ code a b d c e f h g i k j l m o n →
    val ≤ code a c b d e g f h i j m n k l o →
    val ≤ code a e c d b i g h f n o l m j k →
    val ≤ code b a c d e f j k l g h i m n o →
    val ≤ code d b c a e k m h o j f l g n i →
    val ≤ code e b c d a l n o i j k f m g h →
    val ≤ code a f g h i b c d e j k l m n o →
    val ≤ code b a d c e f k j l h g i m o n →
    val ≤ code f a i g h b l j k e c d n o m →
    val ≤ code a f h i g b d e c k l j o m n →
    val ≤ code b a c e d f j l k g i h n m o →
    val ≤ code c d a b e m g j n h k o f i l →
    val ∈ representatives ∧
      (a.toNat+b.toNat+c.toNat+d.toNat+e.toNat ≤ 3 → a.toNat+b.toNat+c.toNat+d.toNat+e.toNat+f.toNat+g.toNat+h.toNat+i.toNat ≤ 5 → val ∈ survivors) := by
  decide +kernel

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry (X : Config 2 6) (i j : Fin 6) : edge X j i = edge X i j := by
  unfold edge
  rw [Six.sym X i j]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_budget (X : Config 2 6) (he : ljEnergy 2 6 X ≤ U6) :
    (∑ p ∈ unorderedPairs 6, (edge X p.1 p.2).toNat) ≤ 6 := by
  have h (p : Fin 6 × Fin 6) (_ : p ∈ unorderedPairs 6) :
      (9:ℝ)/10 * (edge X p.1 p.2).toNat ≤ ljPair (sqDist X p.1 p.2) + 1 := by
    unfold edge
    by_cases e : -(1:ℝ)/10 ≤ ljPair (sqDist X p.1 p.2) <;> simp only [e, decide_true,decide_false] <;> norm_num <;> linarith [ljPair_ge_neg_one (sqDist X p.1 p.2)]
  have b := Finset.sum_le_sum h
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,unordered_pairs_card] at b
  unfold ljEnergy U6 at he
  norm_num [Nat.choose] at b
  by_contra! hn
  have hn' : (7:ℝ) ≤ ∑ p ∈ unorderedPairs 6, ((edge X p.1 p.2).toNat : ℝ) := by
    exact_mod_cast (show 7 ≤ ∑ p ∈ unorderedPairs 6, (edge X p.1 p.2).toNat from hn)
  linarith


theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_top_le (a b c d e u v w x y : Bool) (p q : Nat)
    (h : a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*p ≤
      u.toNat + 2*v.toNat + 4*w.toNat + 8*x.toNat + 16*y.toNat + 32*q) : p ≤ q := by
  have bnd (z : Bool) : z.toNat ≤ 1 := by cases z <;> decide
  have := bnd u
  have := bnd v
  have := bnd w
  have := bnd x
  have := bnd y
  omega

set_option maxHeartbeats 5000000 in
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_canonical (X : Config 2 6) (he : ljEnergy 2 6 X ≤ U6)
    (hm : ∀ σ : Perm, mask X ≤ mask (X ∘ σ)) :
    mask X ∈ representatives ∧
      ((edge X 0 1).toNat+(edge X 0 2).toNat+(edge X 0 3).toNat+(edge X 0 4).toNat+(edge X 0 5).toNat ≤ 3 → (edge X 0 1).toNat+(edge X 0 2).toNat+(edge X 0 3).toNat+(edge X 0 4).toNat+(edge X 0 5).toNat+(edge X 1 2).toNat+(edge X 1 3).toNat+(edge X 1 4).toNat+(edge X 1 5).toNat ≤ 5 → mask X ∈ survivors) := by
  have h0 := hm (Equiv.swap 4 5)
  change mask X ≤ code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 3 5) (edge X 3 4) (edge X 5 4) at h0
  rw [_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 4 5] at h0
  have h1 := hm (Equiv.swap 3 4)
  change mask X ≤ code (edge X 0 1) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 4 3) (edge X 4 5) (edge X 3 5) at h1
  rw [_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 3 4] at h1
  have h2 := hm (Equiv.swap 2 3)
  change mask X ≤ code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 5) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 5) (edge X 3 2) (edge X 3 4) (edge X 3 5) (edge X 2 4) (edge X 2 5) (edge X 4 5) at h2
  rw [_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 2 3] at h2
  have h3 := hm (Equiv.swap 2 5)
  change mask X ≤ code (edge X 0 1) (edge X 0 5) (edge X 0 3) (edge X 0 4) (edge X 0 2) (edge X 1 5) (edge X 1 3) (edge X 1 4) (edge X 1 2) (edge X 5 3) (edge X 5 4) (edge X 5 2) (edge X 3 4) (edge X 3 2) (edge X 4 2) at h3
  rw [_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 3 5, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 4 5, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 2 5, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 2 3, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 2 4] at h3
  have h4 := hm (Equiv.swap 1 2)
  change mask X ≤ code (edge X 0 2) (edge X 0 1) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 2 1) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 3 4) (edge X 3 5) (edge X 4 5) at h4
  rw [_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 1 2] at h4
  have h5 := hm (Equiv.swap 1 4)
  change mask X ≤ code (edge X 0 4) (edge X 0 2) (edge X 0 3) (edge X 0 1) (edge X 0 5) (edge X 4 2) (edge X 4 3) (edge X 4 1) (edge X 4 5) (edge X 2 3) (edge X 2 1) (edge X 2 5) (edge X 3 1) (edge X 3 5) (edge X 1 5) at h5
  rw [_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 2 4, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 3 4, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 1 4, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 1 2, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 1 3] at h5
  have h6 := hm (Equiv.swap 1 5)
  change mask X ≤ code (edge X 0 5) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 1) (edge X 5 2) (edge X 5 3) (edge X 5 4) (edge X 5 1) (edge X 2 3) (edge X 2 4) (edge X 2 1) (edge X 3 4) (edge X 3 1) (edge X 4 1) at h6
  rw [_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 2 5, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 3 5, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 4 5, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 1 5, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 1 2, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 1 3, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 1 4] at h6
  have h7 := hm (Equiv.swap 0 1)
  change mask X ≤ code (edge X 1 0) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 3 4) (edge X 3 5) (edge X 4 5) at h7
  rw [_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 0 1] at h7
  have h8 := hm ((Equiv.swap 3 4).trans (Equiv.swap 1 2))
  change mask X ≤ code (edge X 0 2) (edge X 0 1) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 2 1) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 4 3) (edge X 4 5) (edge X 3 5) at h8
  rw [_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 1 2, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 3 4] at h8
  have h9 := hm ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 1))))
  change mask X ≤ code (edge X 1 2) (edge X 1 0) (edge X 1 5) (edge X 1 3) (edge X 1 4) (edge X 2 0) (edge X 2 5) (edge X 2 3) (edge X 2 4) (edge X 0 5) (edge X 0 3) (edge X 0 4) (edge X 5 3) (edge X 5 4) (edge X 3 4) at h9
  rw [_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 0 1, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 0 2, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 3 5, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 4 5] at h9
  have h10 := hm ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans (Equiv.swap 0 1)))
  change mask X ≤ code (edge X 1 0) (edge X 1 2) (edge X 1 4) (edge X 1 5) (edge X 1 3) (edge X 0 2) (edge X 0 4) (edge X 0 5) (edge X 0 3) (edge X 2 4) (edge X 2 5) (edge X 2 3) (edge X 4 5) (edge X 4 3) (edge X 5 3) at h10
  rw [_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 0 1, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 3 4, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 3 5] at h10
  have h11 := hm ((Equiv.swap 4 5).trans (Equiv.swap 1 2))
  change mask X ≤ code (edge X 0 2) (edge X 0 1) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 2 1) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 3 5) (edge X 3 4) (edge X 5 4) at h11
  rw [_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 1 2, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 4 5] at h11
  have h12 := hm ((Equiv.swap 2 4).trans (Equiv.swap 1 3))
  change mask X ≤ code (edge X 0 3) (edge X 0 4) (edge X 0 1) (edge X 0 2) (edge X 0 5) (edge X 3 4) (edge X 3 1) (edge X 3 2) (edge X 3 5) (edge X 4 1) (edge X 4 2) (edge X 4 5) (edge X 1 2) (edge X 1 5) (edge X 2 5) at h12
  rw [_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 1 3, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 2 3, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 1 4, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_symmetry X 2 4] at h12
  have b := _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_budget X he
  norm_num [pairs6] at b
  unfold mask at *
  apply _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_census
  · apply _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_top_le (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 4)
    unfold _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_high
    unfold code at h0
    linarith only [h0]
  · apply _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_top_le (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 1) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 5)
    unfold _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_high
    unfold code at h1
    linarith only [h1]
  · apply _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_top_le (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 5)
    unfold _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_high
    unfold code at h2
    linarith only [h2]
  · apply _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_top_le (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 1) (edge X 0 5) (edge X 0 3) (edge X 0 4) (edge X 0 2)
    unfold _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_high
    unfold code at h3
    linarith only [h3]
  · apply _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_top_le (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 2) (edge X 0 1) (edge X 0 3) (edge X 0 4) (edge X 0 5)
    unfold _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_high
    unfold code at h4
    linarith only [h4]
  · apply _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_top_le (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 4) (edge X 0 2) (edge X 0 3) (edge X 0 1) (edge X 0 5)
    unfold _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_high
    unfold code at h5
    linarith only [h5]
  · apply _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_top_le (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 5) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 1)
    unfold _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_high
    unfold code at h6
    linarith only [h6]
  · apply _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_top_le (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 2) (edge X 0 1) (edge X 0 4) (edge X 0 3) (edge X 0 5)
    unfold _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_high
    unfold code at h8
    linarith only [h8]
  · apply _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_top_le (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 2) (edge X 0 1) (edge X 0 3) (edge X 0 5) (edge X 0 4)
    unfold _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_high
    unfold code at h11
    linarith only [h11]
  · apply _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_top_le (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 3) (edge X 0 4) (edge X 0 1) (edge X 0 2) (edge X 0 5)
    unfold _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_high
    unfold code at h12
    linarith only [h12]
  · simpa only [add_assoc] using b
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_charge (X : Config 2 6) (i j : Fin 6) :
    (9:ℝ)/10 * (edge X i j).toNat ≤ ljPair (sqDist X i j) + 1 := by
  unfold edge
  by_cases e : -(1:ℝ)/10 ≤ ljPair (sqDist X i j) <;>
    simp only [e,decide_true,decide_false] <;> norm_num <;> linarith [ljPair_ge_neg_one (sqDist X i j)]

set_option maxHeartbeats 1200000 in
theorem deletion (X : Config 2 6) (hf : CollisionFree X) (he : ljEnergy 2 6 X ≤ U6) :
    (edge X 0 1).toNat+(edge X 0 2).toNat+(edge X 0 3).toNat+(edge X 0 4).toNat+(edge X 0 5).toNat ≤ 3 ∧
    (edge X 0 1).toNat+(edge X 0 2).toNat+(edge X 0 3).toNat+(edge X 0 4).toNat+(edge X 0 5).toNat+(edge X 1 2).toNat+(edge X 1 3).toNat+(edge X 1 4).toNat+(edge X 1 5).toNat ≤ 5 := by
  have t := lj5_subcluster_lower (fun i => X i.succ)
    (fun _ _ h => hf _ _ ((Fin.succ_injective _).ne h))
  norm_num [ljEnergy,Five.pairs5] at t
  change -(1435604751/200000000) ≤ ljPair (sqDist X 1 2) + (ljPair (sqDist X 1 3) + (ljPair (sqDist X 1 4) + (ljPair (sqDist X 1 5) + (ljPair (sqDist X 2 3) + (ljPair (sqDist X 2 4) + (ljPair (sqDist X 2 5) + (ljPair (sqDist X 3 4) + (ljPair (sqDist X 3 5) + (ljPair (sqDist X 4 5)))))))))) at t
  norm_num [ljEnergy,pairs6,U6] at he
  constructor
  · by_contra! h
    have l : (4:ℝ) ≤ (((edge X 0 1).toNat+(edge X 0 2).toNat+(edge X 0 3).toNat+(edge X 0 4).toNat+(edge X 0 5).toNat : ℕ) : ℝ) := by
      exact_mod_cast (show 4 ≤ (edge X 0 1).toNat+(edge X 0 2).toNat+(edge X 0 3).toNat+(edge X 0 4).toNat+(edge X 0 5).toNat from h)
    push_cast at l
    linarith only [he,l,t,_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_charge X 0 1,_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_charge X 0 2,_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_charge X 0 3,_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_charge X 0 4,_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_charge X 0 5]
  · by_contra! h
    have l : (6:ℝ) ≤ (((edge X 0 1).toNat+(edge X 0 2).toNat+(edge X 0 3).toNat+(edge X 0 4).toNat+(edge X 0 5).toNat+(edge X 1 2).toNat+(edge X 1 3).toNat+(edge X 1 4).toNat+(edge X 1 5).toNat : ℕ) : ℝ) := by
      exact_mod_cast (show 6 ≤ (edge X 0 1).toNat+(edge X 0 2).toNat+(edge X 0 3).toNat+(edge X 0 4).toNat+(edge X 0 5).toNat+(edge X 1 2).toNat+(edge X 1 3).toNat+(edge X 1 4).toNat+(edge X 1 5).toNat from h)
    push_cast at l
    linarith only [he,l,tail4 X hf,_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_charge X 0 1,_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_charge X 0 2,_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_charge X 0 3,_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_charge X 0 4,_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_charge X 0 5,_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_charge X 1 2,_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_charge X 1 3,_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_charge X 1 4,_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_charge X 1 5]

end Six

theorem lj6_global_minimizer_census (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X) :
    ∃ σ : Six.Perm, GlobalMinimizer (ljEnergy 2 6) (X ∘ σ) ∧
      Six.mask (X ∘ σ) ∈ Six.representatives ∧ Six.mask (X ∘ σ) ∈ Six.survivors := by
  obtain ⟨σ,_,hm⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Six.Perm => Six.mask (X ∘ σ)) Finset.univ_nonempty
  have m : GlobalMinimizer (ljEnergy 2 6) (X ∘ σ) :=
    ⟨fun _ _ ne => h.1 _ _ (σ.injective.ne ne),fun Z hz =>
      (Six.invariant X σ ljPair (by norm_num [ljPair])).trans_le (h.2 Z hz)⟩
  have e := lj6_minimum_upper _ m
  obtain ⟨a,b⟩ := Six.deletion _ m.1 e
  have c := Six._ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Census_canonical _ e (fun τ => hm (τ.trans σ) (Finset.mem_univ _))
  exact ⟨σ,m,c.1,c.2 a b⟩

end
end MorseAnd2DLJ
