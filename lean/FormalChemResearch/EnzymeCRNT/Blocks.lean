module

public import FormalChemResearch.EnzymeCRNT.Linearization

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Triple
open Matrix
open scoped Fin.CommRing

variable {m r n : ℕ} [NeZero m] {σ : Assignment m r} (d : Triple σ)

def pool (z : Concentration m r) (j : Fin 3) :=
  ∑ i, if d.slot i = j then z (.inl i) + z (.inr (.inl i)) else 0

def slow (z : Concentration m r) : Vec 5 :=
  let c := fun j => z (.inr (.inl (d.site j)))
  ![d.pool z 0-c 0,d.pool z 1-c 1,c 0,c 1,c 2]

def fastX (z : Concentration m r) (i : Fin m) :=
  if d.site (d.slot i) = i then (0 : ℝ) else z (.inl i)

def fastC (z : Concentration m r) (i : Fin m) :=
  if d.site (d.slot i) = i then (0 : ℝ) else z (.inr (.inl i))

theorem slow_add (v w : Concentration m r) : d.slow (v+w) = d.slow v + d.slow w := by
  have hp (j) : d.pool (v+w) j = d.pool v j + d.pool w j := by
    unfold pool
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply]
    split <;> ring
  funext j
  fin_cases j <;> simp [slow,hp] <;> ring

theorem slow_scale (v : Concentration m r) (t : ℝ) : d.slow (t • v) = t • d.slow v := by
  have hp (j) : d.pool (t • v) j = t * d.pool v j := by
    unfold pool
    simp [Finset.mul_sum,mul_ite,mul_add]
  funext j
  fin_cases j <;> simp [slow,hp] <;> ring

def slowMap : Concentration m r →ₗ[ℝ] Vec 5 where
  toFun := d.slow
  map_add' := d.slow_add
  map_smul' := fun t v => d.slow_scale v t

def xMap : Concentration m r →ₗ[ℝ] Vec m where
  toFun := d.fastX
  map_add' := by intros; funext i; simp [fastX]; split <;> simp
  map_smul' := by intros; funext i; simp [fastX,mul_ite]

def cMap : Concentration m r →ₗ[ℝ] Vec m where
  toFun := d.fastC
  map_add' := by intros; funext i; simp [fastC]; split <;> simp
  map_smul' := by intros; funext i; simp [fastC,mul_ite]

theorem sum_sites (f : Fin m → ℝ) (h : ∀ i, d.site (d.slot i) ≠ i → f i = 0) :
    ∑ i, f i = ∑ j, f (d.site j) := by
  have hinj : Function.Injective d.site := Function.LeftInverse.injective d.retract
  rw [← Finset.sum_image hinj.injOn]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  exact fun i _ hi => h i (fun e => hi (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,e⟩))

theorem pool_change (z : Concentration m r) (g : Fin m → ℝ)
    (hz : ∀ i, z (.inl i) + z (.inr (.inl i)) = g (i-1) - g i) (j : Fin 3) :
    d.pool z j = g (d.site (j-1)) - g (d.site j) := by
  unfold pool
  have split (p : Prop) [Decidable p] (a b : ℝ) : (if p then a-b else 0) =
      (if p then a else 0) - (if p then b else 0) := by split <;> simp
  simp_rw [hz,split]
  rw [Finset.sum_sub_distrib,← Equiv.sum_comp (Equiv.addRight (1 : Fin m))
    (fun i => if d.slot i = j then g (i-1) else 0)]
  simp only [Equiv.coe_addRight,add_sub_cancel_right,← Finset.sum_sub_distrib]
  rw [d.sum_sites _ (by intro i hi; simp [d.advance,hi])]
  simp_rw [d.advance,d.retract,ite_true,← eq_sub_iff_add_eq]
  simp [Finset.sum_sub_distrib]

theorem pool_slow {z : Concentration m r} (hx : d.fastX z = 0) (hc : d.fastC z = 0) (j : Fin 3) :
    d.pool z j = z (.inl (d.site j)) + z (.inr (.inl (d.site j))) := by
  unfold pool
  rw [d.sum_sites]
  · simp [d.retract]
  · intro i hi
    have h₁ := congrFun hx i
    have h₂ := congrFun hc i
    simp [fastX,fastC,hi] at h₁ h₂
    simp [h₁,h₂]

theorem offsite {z : Concentration m r} (hx : d.fastX z = 0) (hc : d.fastC z = 0)
    (i) (hi : d.site (d.slot i) ≠ i) : z (.inl i) = 0 ∧ z (.inr (.inl i)) = 0 := by
  exact ⟨by simpa [fastX,hi] using congrFun hx i,by simpa [fastC,hi] using congrFun hc i⟩

theorem slow_values {z : Concentration m r} (hz : z ∈ (cycleNetwork σ).stoichSubspace)
    (hx : d.fastX z = 0) (hc : d.fastC z = 0) :
    z (.inl (d.site 0)) = d.slow z 0 ∧ z (.inl (d.site 1)) = d.slow z 1 ∧
    z (.inl (d.site 2)) = -d.slow z 0-d.slow z 1-d.slow z 2-d.slow z 3-d.slow z 4 ∧
    z (.inr (.inr d.label)) = -d.slow z 2-d.slow z 3 := by
  have hm : z-0 ∈ (cycleNetwork σ).stoichSubspace := by simpa
  have ht := substrate_total hm
  rw [d.sum_sites _ (fun i hi => (d.offsite hx hc i hi).1),
      d.sum_sites _ (fun i hi => (d.offsite hx hc i hi).2)] at ht
  have he := enzyme_total hm d.label
  unfold enzymeLoad at he
  rw [d.sum_sites _ (by intro i hi; simp [(d.offsite hx hc i hi).2])] at he
  simp [Fin.sum_univ_three,d.first,d.second,d.third] at ht he
  simp [slow,d.pool_slow hx hc]
  constructor <;> linarith

theorem slow_injective {z : Concentration m r} (hz : z ∈ (cycleNetwork σ).stoichSubspace)
    (hx : d.fastX z = 0) (hc : d.fastC z = 0) (hs : d.slow z = 0) : z = 0 := by
  have h := d.slow_values hz hx hc
  rw [hs] at h
  simp at h
  have hC (i) : z (.inr (.inl i)) = 0 := by
    by_cases hi : d.site (d.slot i) = i
    · rw [← hi]
      generalize d.slot i = j
      fin_cases j
      · exact congrFun hs 2
      · exact congrFun hs 3
      · exact congrFun hs 4
    · exact (d.offsite hx hc i hi).2
  funext s
  rcases s with i | i | a
  · by_cases hi : d.site (d.slot i) = i
    · rw [← hi]
      generalize d.slot i = j
      fin_cases j
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
    · exact (d.offsite hx hc i hi).1
  · exact hC _
  · have hm : z-0 ∈ (cycleNetwork σ).stoichSubspace := by simpa
    simpa [enzymeLoad,hC] using enzyme_total hm a

theorem seed :
    ∃ z ∈ (cycleNetwork σ).stoichSubspace, d.fastX z = 0 ∧ d.fastC z = 0 ∧
      d.slow z = ![1,0,0,0,0] := by
  let z : Concentration m r := Sum.elim
    (fun i => (if d.site 0 = i then 1 else 0) - (if d.site 2 = i then 1 else 0)) 0
  have hx : d.fastX z = 0 := by
    funext i
    by_cases h : d.site (d.slot i) = i
    · simp [fastX,h]
    have hn (j) : d.site j ≠ i := by rintro rfl; exact h (by rw [d.retract])
    simp [fastX,z,h,hn]
  have hc : d.fastC z = 0 := by ext; simp [fastC,z]
  refine ⟨z,?_,hx,hc,?_⟩
  · rw [← sub_zero z]
    apply stoich_of_totals
    · simp [total,z,Finset.sum_sub_distrib]
    · funext a
      simp [inventory,enzymeLoad,z]
  · have inj : Function.Injective d.site := Function.LeftInverse.injective d.retract
    simp only [slow,d.pool_slow hx hc]
    norm_num [z,inj.eq_iff]
