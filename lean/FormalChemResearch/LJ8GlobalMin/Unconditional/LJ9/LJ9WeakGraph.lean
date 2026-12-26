module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.LJ9.LJ9UpperAndWitness

@[expose] public section
set_option warningAsError false

open scoped Matrix.Norms.Frobenius
open GeneralSoundnessKernel GeneralRigidityUniqueness LJ2DSeparationAndWitness
namespace LJ9GlobalMin
noncomputable section

abbrev Cloud := Points 3 9
abbrev Perm9 := Equiv.Perm (Fin 9)
def radial (r : ℝ) := ljPair (r^2)

theorem radial_pair (X : Cloud) (p : Fin 9 × Fin 9) :
    GeneralSoundnessKernel.pairEnergy radial X p = ljPair (sqDist X p.1 p.2) := by
  unfold GeneralSoundnessKernel.pairEnergy radial
  rw [Real.sq_sqrt (by unfold sqDist; positivity)]

theorem radial_energy (X : Cloud) : energy radial X = ljEnergy 3 9 X :=
  Finset.sum_congr rfl fun p _ => radial_pair X p

def tauWeakGraph (τ : ℝ) (X : Cloud) : WeakGraph 9 :=
  Finset.univ.filter fun e : Edge 9 => -τ ≤ ljPair (edgeSqDist X e)

theorem mem_weak (τ : ℝ) (X : Cloud) (e : Edge 9) :
    e ∈ tauWeakGraph τ X ↔ -τ ≤ ljPair (sqDist X e.val.1 e.val.2) := by
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

def permEdge (σ : Perm9) (e : Edge 9) : Edge 9 :=
  if h : σ e.val.1 < σ e.val.2 then ⟨(σ e.val.1, σ e.val.2), h⟩
  else ⟨(σ e.val.2, σ e.val.1), lt_of_le_of_ne (le_of_not_gt h)
    (σ.injective.ne e.property.ne).symm⟩

theorem weak_equivariant (τ : ℝ) (σ : Perm9) (X : Cloud) (e : Edge 9) :
    e ∈ tauWeakGraph τ (relabel σ X) ↔ permEdge σ e ∈ tauWeakGraph τ X := by
  rw [mem_weak, mem_weak]
  unfold permEdge
  split
  · rfl
  · have h : sqDist X (σ e.val.2) (σ e.val.1) = sqDist X (σ e.val.1) (σ e.val.2) := by
      unfold sqDist
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [show sqDist (relabel σ X) e.val.1 e.val.2 = sqDist X (σ e.val.1) (σ e.val.2) by rfl, ← h]

def orbit (X : Cloud) : Set (WeakGraph 9) :=
  Set.range fun σ : Perm9 => tauWeakGraph (1/8) (relabel σ X)

theorem orbit_relabel (σ : Perm9) (X : Cloud) : orbit (relabel σ X) = orbit X := by
  ext g
  constructor
  · rintro ⟨π,rfl⟩
    exact ⟨π.trans σ,rfl⟩
  · rintro ⟨π,rfl⟩
    refine ⟨π.trans σ.symm, ?_⟩
    have h : relabel (π.trans σ.symm) (relabel σ X) = relabel π X := by
      ext i j
      simp [relabel]
    exact congrArg (tauWeakGraph (1/8)) h

def canonical (X : Cloud) : WeakGraph 9 :=
  Classical.choose (show (orbit X).Nonempty from ⟨_,1,rfl⟩)

theorem canonical_mem (X : Cloud) : canonical X ∈ orbit X :=
  Classical.choose_spec (show (orbit X).Nonempty from ⟨_,1,rfl⟩)

theorem canonical_relabel (σ : Perm9) (X : Cloud) : canonical (relabel σ X) = canonical X := by
  unfold canonical
  congr 1
  rw [orbit_relabel]

theorem weak_card (X : Cloud) (τ : ℝ) :
    (tauWeakGraph τ X).card = (weakPairs radial X τ).card := by
  apply Finset.card_bij (fun e _ => e.val)
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.property⟩,
      (radial_pair X e.val).symm ▸ (mem_weak τ X e).mp he⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro p hp
    obtain ⟨hu,hw⟩ := Finset.mem_filter.mp hp
    let e : Edge 9 := ⟨p,(Finset.mem_filter.mp hu).2⟩
    exact ⟨e,(mem_weak τ X e).mpr ((radial_pair X p) ▸ hw),rfl⟩

theorem weak_max (X : Cloud) (hf : CollisionFree X) (hu : ljEnergy 3 9 X ≤ U9) :
    (tauWeakGraph (1/8) X).card ≤ 13 := by
  rw [weak_card]
  by_contra! h
  have hb := weak_edge_count_le radial X (1/8) U9 (fun r _ => ljPair_ge_neg_one _)
    hf (by norm_num) 14 h ((radial_energy X).trans_le hu)
  norm_num [U9] at hb

def deletionFloor (k : ℕ) : ℝ :=
  if k = 1 then -19821489193/10^9 else if k = 2 then -165053841681/10^10 else -3267/257

theorem retained_floor (X : Cloud) (hf : CollisionFree X) (S : Finset (Fin 9)) {L : ℝ}
    (hl : ∀ Z : Config 3 (9-S.card), CollisionFree Z → L ≤ ljEnergy 3 (9-S.card) Z) :
    L ≤ retainedEnergy radial X S := by
  let A := Sᶜ
  have hc : A.card = 9-S.card := by simp [A, Finset.card_compl]
  let e := A.orderIsoOfFin hc
  let f (i : Fin (9-S.card)) : Fin 9 := e i
  have ht (i j) : f i < f j ↔ i < j := e.lt_iff_lt
  have hn (i) : f i ∉ S := Finset.mem_compl.mp (e i).property
  have hi : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  refine (hl (fun i => X (f i)) (fun i j h => hf _ _ (hi.ne h))).trans_eq ?_
  unfold ljEnergy retainedEnergy
  refine Finset.sum_nbij (fun p => (f p.1, f p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(ht _ _).mpr (Finset.mem_filter.mp hp).2⟩,hn _,hn _⟩
  · intro p _ q _ h
    exact Prod.ext (hi (congrArg Prod.fst h)) (hi (congrArg Prod.snd h))
  · rintro ⟨i,j⟩ hp
    obtain ⟨hu,hi',hj'⟩ := Finset.mem_filter.mp hp
    obtain ⟨a,ha⟩ := e.surjective ⟨i,Finset.mem_compl.mpr hi'⟩
    obtain ⟨b,hb⟩ := e.surjective ⟨j,Finset.mem_compl.mpr hj'⟩
    have h1 : f a = i := congrArg Subtype.val ha
    have h2 : f b = j := congrArg Subtype.val hb
    refine ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ht a b).mp ?_⟩,Prod.ext h1 h2⟩
    rw [h1,h2]
    exact (Finset.mem_filter.mp hu).2
  · intro p _
    exact (radial_pair X (f p.1,f p.2)).symm

theorem deletion_bound (X : Cloud) (hf : CollisionFree X) (hu : ljEnergy 3 9 X ≤ U9)
    (S : Finset (Fin 9)) (hk : S.card = 1 ∨ S.card = 2 ∨ S.card = 3)
    (hl : ∀ Z : Config 3 (9-S.card), CollisionFree Z →
      deletionFloor S.card ≤ ljEnergy 3 (9-S.card) Z) :
    (weakIncidentPairs radial X S (1/8)).card ≤
      if S.card = 1 then 4 else if S.card = 2 then 8 else 10 := by
  by_contra! h
  have hb := vertex_deletion_energy_lower_bound radial X S (1/8) _
    (fun r _ => ljPair_ge_neg_one _) hf (by norm_num) (retained_floor X hf S hl) _ (Nat.succ_le_of_lt h)
  rw [incident_pairs_card, radial_energy] at hb
  have ht := hb.trans hu
  rcases hk with k|k|k <;> norm_num [k, deletionFloor, U9, Nat.choose] at ht

end
end LJ9GlobalMin
