module

public import FormalChemResearch.CoupledCluster.Support.TrivectorReduction

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

open Module Matrix

namespace FormalChemResearch.CoupledCluster.Trivectors.Trivector

noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private def combine (w : Fin 4 → V) : (Fin 4 → K) →ₗ[K] V where
  toFun := fun t => ∑ i : Fin 4, t i • w i
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]

private theorem combine_injective (b : Basis (Fin 3 ⊕ Fin 4) K V) :
    Function.Injective (combine (K := K) (b ∘ Sum.inr)) := by
  have he (t : Fin 4 → K) (i : Fin 4) :
      b.repr (combine (b ∘ Sum.inr) t) (.inr i) = t i := by
    change b.repr (∑ j : Fin 4, t j • b (.inr j)) (.inr i) = _
    simp [map_sum, Finsupp.single_apply]
  intro s t h
  funext i
  rw [← he s i, ← he t i, h]

variable (ω : Trivector K V)

private theorem ev_combine (w : Fin 4 → V) (t : Fin 4 → K) (x y : V) :
    ev ω x y (combine w t) = ∑ j, ev ω x y (w j) * t j := by
  change ev ω x y (∑ j, t j • w j) = _
  simp [map_sum, mul_comm]

private theorem sectionTwo_skew (w : Fin 4 → V) (x : V) (j k : Fin 4) :
    (sectionTwo ω x w).skew j k = ev ω x (w j) (w k) := by
  fin_cases j <;> fin_cases k <;> simp [Two.skew, sectionTwo] <;> exact (swap ω _ _ _).symm

private theorem vanish_mixed (w : Fin 4 → V) (x y z : V) (t : Fin 4 → K)
    (i : Fin 3) (k : Fin 4) :
    ((readCoords ω x y z w).tailMatrixᵀ *ᵥ t) (.inl (i,k)) =
      -ev ω (![x,y,z] i) (w k) (combine w t) := by
  have ha : (readCoords ω x y z w).b i = sectionTwo ω (![x,y,z] i) w := by
    fin_cases i <;> rfl
  rw [ev_combine, ← Finset.sum_neg_distrib]
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro j _
  change ((readCoords ω x y z w).b i).skew j k * t j = _
  rw [ha, sectionTwo_skew, swap ω _ (w k) (w j), neg_mul]

private theorem vanish_pair (w : Fin 4 → V) (x y z : V) (t : Fin 4 → K) :
    (∀ i j, ((readCoords ω x y z w).tailMatrixᵀ *ᵥ t) (.inr (i,j)) = 0) ↔
      (∀ i j, ev ω (w i) (w j) (combine w t) = 0) := by
  let d := (readCoords ω x y z w).d
  let P := fun i j => t i * d j - t j * d i
  let Q := fun i j => ev ω (w i) (w j) (combine w t)
  have hp (i j) : ((readCoords ω x y z w).tailMatrixᵀ *ᵥ t) (.inr (i,j)) = P i j := by
    simp [Matrix.mulVec, dotProduct, Coords.tailMatrix, mul_sub, Finset.sum_sub_distrib,
      mul_ite, P, d, mul_comm]
  have pq : (Q 0 1 = -P 2 3) ∧ (Q 0 2 = P 1 3) ∧ (Q 0 3 = -P 1 2) ∧
      (Q 1 2 = -P 0 3) ∧ (Q 1 3 = P 0 2) ∧ (Q 2 3 = -P 0 1) := by
    have e1 := swap ω (w 0) (w 1) (w 2)
    have e2 := swap ω (w 0) (w 1) (w 3)
    have e3 := swap ω (w 0) (w 2) (w 3)
    have e4 := swap ω (w 1) (w 2) (w 3)
    have e5 := cycle ω (w 0) (w 1) (w 2)
    have e6 := cycle ω (w 0) (w 1) (w 3)
    have e7 := cycle ω (w 0) (w 2) (w 3)
    have e8 := cycle ω (w 1) (w 2) (w 3)
    simp [P, Q, d, readCoords, ev_combine, Fin.sum_univ_four, e1,e2,e3,e4,e5,e6,e7,e8]
    repeat' first | constructor | ring1
  simp_rw [hp]
  change (∀ i j, P i j = 0) ↔ (∀ i j, Q i j = 0)
  have six (R : Fin 4 → Fin 4 → K) (hs : ∀ i j, R i j = -R j i) (hz : ∀ i, R i i = 0) :
      (∀ i j, R i j = 0) ↔ R 0 1 = 0 ∧ R 0 2 = 0 ∧ R 0 3 = 0 ∧
        R 1 2 = 0 ∧ R 1 3 = 0 ∧ R 2 3 = 0 := by
    refine ⟨fun h => ⟨h _ _,h _ _,h _ _,h _ _,h _ _,h _ _⟩, ?_⟩
    rintro ⟨a,b,c,d,e,f⟩ i j
    fin_cases i <;> fin_cases j <;> first | exact hz _ | assumption | rw [hs]; simp [a,b,c,d,e,f]
  rw [six P (by intros; simp [P]) (by intro; simp [P]),
    six Q (fun i j => flip ω (w j) (w i) _) (by intro; simp [Q]),
    pq.1, pq.2.1, pq.2.2.1, pq.2.2.2.1, pq.2.2.2.2.1, pq.2.2.2.2.2]
  simp only [neg_eq_zero]
  tauto

private theorem ker_iff (u : V) : u ∈ LinearMap.ker ω.curryLeft ↔ ∀ x y, ev ω x y u = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h x y
    rw [cycle ω u x y]
    exact DFunLike.congr_fun h ![x,y]
  · intro h
    ext v
    have hv : ![v 0,v 1] = v := by funext i; fin_cases i <;> rfl
    rw [← hv]
    exact (cycle ω u _ _).symm.trans (h (v 0) (v 1))

private theorem on_basis (b : Basis (Fin 3 ⊕ Fin 4) K V) (u : V)
    (h : ∀ i j, ev ω (b i) (b j) u = 0) : u ∈ LinearMap.ker ω.curryLeft := by
  rw [ker_iff]
  have hp (i) : ev ω u (b i) = 0 := by
    apply b.ext
    intro j
    exact (cycle ω u _ _).symm.trans (h i j)
  intro x y
  have hq : ev ω y u = 0 := by
    apply b.ext
    intro i
    rw [cycle ω (b i) y u, cycle ω u (b i) y, hp]
    rfl
  rw [← cycle, hq]
  rfl

theorem represents_support [FiniteDimensional K V] {a : Coords K}
    (ha : Represents ω a) (hd : finrank K V = 7) :
    a.supportDim = finrank K (LinearMap.range ω.curryLeft) := by
  obtain ⟨b, ht, ho, he⟩ := represents_basis ω ha hd
  let x := b (.inl 0)
  let y := b (.inl 1)
  let z := b (.inl 2)
  let w := b ∘ Sum.inr
  change ev ω x y z = 1 at ht
  change a = readCoords ω x y z w at he
  change ∀ j, ev ω y z (w j) = 0 ∧ ev ω z x (w j) = 0 ∧ ev ω x y (w j) = 0 at ho
  let N := LinearMap.ker a.tailMatrixᵀ.mulVecLin
  have hk : LinearMap.ker ω.curryLeft = N.map (combine w) := by
    have heq (t : Fin 4 → K) :
        t ∈ N ↔ (∀ i k, ev ω (![x,y,z] i) (w k) (combine w t) = 0) ∧
          ∀ i j, ev ω (w i) (w j) (combine w t) = 0 := by
      change a.tailMatrixᵀ *ᵥ t = 0 ↔ _
      rw [he, funext_iff, Sum.forall, Prod.forall, Prod.forall]
      simp only [Pi.zero_apply, vanish_mixed, neg_eq_zero, vanish_pair]
    ext u
    constructor
    · intro hu
      have h := (ker_iff ω u).mp hu
      let t (i : Fin 4) := b.repr u (.inr i)
      have hexp : b.repr u (.inl 0) • x + b.repr u (.inl 1) • y +
          b.repr u (.inl 2) • z + combine w t = u := by
        simpa only [Fintype.sum_sum_type, Fin.sum_univ_three, combine, x, y, z, w, t, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk] using b.sum_repr u
      have hz (r s : V) (h0 : ∀ i, ev ω r s (w i) = 0) :
          ev ω r s (combine w t) = 0 := by simp [ev_combine,h0]
      have hx := congrArg (ev ω y z) hexp
      have hy := congrArg (ev ω z x) hexp
      have hu' := congrArg (ev ω x y) hexp
      have ht' := (cycle ω x y z).trans ht
      have ht'' := (cycle ω y z x).trans ht'
      simp [hz y z (fun i => (ho i).1), ht', h] at hx
      simp [hz z x (fun i => (ho i).2.1), ht'', h] at hy
      simp [hz x y (fun i => (ho i).2.2), ht, h] at hu'
      simp only [hx,hy,hu',zero_smul,zero_add] at hexp
      refine ⟨t, (heq t).mpr ?_, hexp⟩
      rw [hexp]
      exact ⟨fun _ _ => h _ _, fun _ _ => h _ _⟩
    · rintro ⟨t,ht',rfl⟩
      obtain ⟨hm,hw⟩ := (heq t).mp ht'
      have hm' (i : Fin 3) (k : Fin 4) : ev ω (b (.inl i)) (w k) (combine w t) = 0 := by
        fin_cases i
        · exact hm 0 k
        · exact hm 1 k
        · exact hm 2 k
      have h₁ (k) := (ho k).1
      have h₂ (k) := (ho k).2.1
      have h₃ (k) := (ho k).2.2
      apply on_basis ω b
      rintro (i|i) (j|j)
      · have hu (i j : Fin 3) (k : Fin 4) : ev ω (b (.inl i)) (b (.inl j)) (w k) = 0 := by
          specialize h₁ k
          specialize h₂ k
          specialize h₃ k
          dsimp only [x,y,z] at h₁ h₂ h₃
          fin_cases i <;> fin_cases j <;>
            first | exact rep'' ω _ _ | assumption | (rw [flip]; simp [h₁,h₂,h₃])
        simp [ev_combine, hu]
      · exact hm' i j
      · rw [flip, show ev ω (b (.inl j)) (b (.inr i)) (combine w t) = 0 from hm' j i, neg_zero]
      · exact hw i j
  have hr := ω.curryLeft.finrank_range_add_finrank_ker
  rw [hd, hk, ← (Submodule.equivMapOfInjective (combine w) (combine_injective b) N).finrank_eq] at hr
  have ht' := a.tailMatrixᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi, Fintype.card_fin] at ht'
  change a.tailMatrixᵀ.rank + finrank K N = 4 at ht'
  rw [rank_transpose] at ht'
  unfold Coords.supportDim
  omega

end

end FormalChemResearch.CoupledCluster.Trivectors.Trivector
