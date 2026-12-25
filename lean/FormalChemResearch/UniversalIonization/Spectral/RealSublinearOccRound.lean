module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearSlaterInt
public import FormalChemResearch.UniversalIonization.Hamiltonian.Sector

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Slater
open MeasureTheory OAI.CoulombAtom RealHamiltonian
noncomputable section
set_option maxHeartbeats 1300000

variable {ι : Type} [Fintype ι]

def fractionalEnergy (a : ι → ℝ) (b : ι → ι → ℝ) (w : ι → ℝ) :=
  (∑ i, w i * a i) + (∑ i, ∑ j, w i * w j * b i j) / 2

private theorem concave_line (a : ι → ℝ) (b : ι → ι → ℝ)
    (hb : ∀ i j, 0 ≤ b i j) (hz : ∀ i, b i i = 0)
    (w d : ι → ℝ) (hd : ∀ i j, i ≠ j → d i * d j ≤ 0)
    (l r : ℝ) (hl : l < 0) (hr : 0 < r) :
    fractionalEnergy a b (fun i => w i + l*d i) ≤ fractionalEnergy a b w ∨
    fractionalEnergy a b (fun i => w i + r*d i) ≤ fractionalEnergy a b w := by
  let H := (∑ i, d i * a i) + (∑ i, ∑ j, (w i * d j + d i * w j) * b i j) / 2
  let C := -(∑ i, ∑ j, d i * d j * b i j) / 2
  have hc : 0 ≤ C := by
    refine div_nonneg (neg_nonneg.mpr (Finset.sum_nonpos fun i _ =>
      Finset.sum_nonpos fun j _ => ?_)) (by norm_num)
    by_cases h : i = j
    · simp [h,hz]
    exact mul_nonpos_of_nonpos_of_nonneg (hd i j h) (hb i j)
  have he (t : ℝ) : fractionalEnergy a b (fun i => w i + t*d i) =
      fractionalEnergy a b w + H*t - C*t^2 := by
    have e (i j : ι) : (w i + t*d i)*(w j + t*d j)*b i j =
        w i*w j*b i j + (w i*d j + d i*w j)*b i j*t + d i*d j*b i j*t^2 := by ring
    have f (i : ι) : (w i + t*d i)*a i = w i*a i + d i*a i*t := by ring
    simp only [fractionalEnergy,H,C,e,f,Finset.sum_add_distrib,← Finset.sum_mul]
    ring
  rw [he,he]
  exact endpoint hl hr hc

/-- Indices removed one at a time by moving to an endpoint of a feasible segment. -/
def fractions (w : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i => 0 < w i ∧ w i < 1

private theorem fewer {w v : ι → ℝ} (hs : ∀ i, i ∉ fractions w → v i = w i)
    {i : ι} (hi : i ∈ fractions w) (he : v i = 0 ∨ v i = 1) :
    (fractions v).card < (fractions w).card := by
  refine Finset.card_lt_card ⟨?_,fun h => ?_⟩
  · intro k hk
    by_contra hn
    simp only [fractions,Finset.mem_filter,Finset.mem_univ,true_and,hs k hn] at hk
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)
  have hk := (Finset.mem_filter.mp (h hi)).2
  rcases he with he | he <;> simp [he] at hk

theorem round_occupations (a : ι → ℝ) (b : ι → ι → ℝ)
    (hb : ∀ i j, 0 ≤ b i j) (hz : ∀ i, b i i = 0) (N : ℕ) (C : ℝ)
    (hC : ∀ v : ι → ℝ, (∀ i, v i = 0 ∨ v i = 1) → (∑ i, v i) ≤ N →
      C ≤ fractionalEnergy a b v)
    (w : ι → ℝ) (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) (hn : (∑ i, w i) ≤ N) :
    C ≤ fractionalEnergy a b w := by
  classical
  induction hk : (fractions w).card using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    have he (i : ι) (hi : i ∉ fractions w) : w i = 0 ∨ w i = 1 := by
      have h := hw i
      simp only [fractions,Finset.mem_filter,Finset.mem_univ,true_and] at hi
      rcases h with ⟨h₁,h₂⟩
      by_cases h' : w i = 0
      · exact Or.inl h'
      exact Or.inr (le_antisymm h₂ (not_lt.mp fun ht => hi ⟨lt_of_le_of_ne h₁ (Ne.symm h'),ht⟩))
    by_cases hall : ∀ i, i ∉ fractions w
    · exact hC w (fun i => he i (hall i)) hn
    push Not at hall
    obtain ⟨i,hi⟩ := hall
    obtain ⟨hi₀,hi₁⟩ := (Finset.mem_filter.mp hi).2
    by_cases hp : ∃ j, j ∈ fractions w ∧ j ≠ i
    · obtain ⟨j,hj,hji⟩ := hp
      obtain ⟨hj₀,hj₁⟩ := (Finset.mem_filter.mp hj).2
      let d (x : ι) : ℝ := (if i = x then 1 else 0) - (if j = x then 1 else 0)
      let l := max (-w i) (w j - 1)
      let r := min (1 - w i) (w j)
      have hl : l < 0 := max_lt (by linarith) (by linarith)
      have hr : 0 < r := lt_min (by linarith) hj₀
      have hd (x y : ι) (h : x ≠ y) : d x * d y ≤ 0 := by
        unfold d
        split_ifs <;> first | norm_num1; done | grind
      let v := fun t x => w x + t*d x
      have vi (t) : v t i = w i + t := by simp [v,d,hji]
      have vj (t) : v t j = w j - t := by simp [v,d,hji.symm,sub_eq_add_neg]
      have ve (t) (x) (hx : i ≠ x) (hy : j ≠ x) : v t x = w x := by simp [v,d,hx,hy]
      have go (t : ℝ) (ht : l ≤ t) (ht' : t ≤ r)
          (hend : (v t i = 0 ∨ v t i = 1) ∨ (v t j = 0 ∨ v t j = 1))
          (hle : fractionalEnergy a b (v t) ≤ fractionalEnergy a b w) :
          C ≤ fractionalEnergy a b w := by
        have hs (x) (hx : x ∉ fractions w) : v t x = w x :=
          ve _ _ (fun e => hx (e ▸ hi)) (fun e => hx (e ▸ hj))
        have hf : (fractions (v t)).card < k := by
          rw [← hk]
          exact hend.elim (fewer hs hi) (fewer hs hj)
        refine (ih _ hf (v t) ?_ ?_ rfl).trans hle
        · intro x
          obtain ⟨ha,hb'⟩ := max_le_iff.mp ht
          obtain ⟨hc,hd'⟩ := le_min_iff.mp ht'
          by_cases hx : i = x
          · rw [← hx,vi]; constructor <;> linarith
          by_cases hy : j = x
          · rw [← hy,vj]; constructor <;> linarith
          rw [ve _ _ hx hy]
          exact hw x
        simp only [v,d,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
        simpa using hn
      rcases concave_line a b hb hz w d hd l r hl hr with h | h
      · refine go l le_rfl (hl.le.trans hr.le) ?_ h
        rw [vi,vj]
        unfold l
        rcases le_total (-w i) (w j - 1) with h' | h'
        · rw [max_eq_right h']; right; right; ring
        rw [max_eq_left h']; left; left; ring
      refine go r (hl.le.trans hr.le) le_rfl ?_ h
      rw [vi,vj]
      unfold r
      rcases le_total (1 - w i) (w j) with h' | h'
      · rw [min_eq_left h']; left; right; ring
      rw [min_eq_right h']; right; left; ring
    let d (x : ι) : ℝ := if i = x then 1 else 0
    have hd (x y : ι) (h : x ≠ y) : d x * d y ≤ 0 := by
      unfold d
      split_ifs <;> first | norm_num1; done | grind
    let v := fun t x => w x + t*d x
    have vi (t) : v t i = w i + t := by simp [v,d]
    have go (t : ℝ) (ht : v t i = 0 ∨ v t i = 1)
        (hle : fractionalEnergy a b (v t) ≤ fractionalEnergy a b w) :
        C ≤ fractionalEnergy a b w := by
      have hv (x) : v t x = 0 ∨ v t x = 1 := by
        by_cases hx : x = i
        · exact hx.symm ▸ ht
        simpa [v,d,Ne.symm hx] using he x (fun h => hp ⟨x,h,hx⟩)
      refine (hC _ hv ?_).trans hle
      have e : ∑ x, v t x = ((Finset.univ.filter fun x => v t x = 1).card : ℝ) := by
        rw [← Finset.sum_boole]
        exact Finset.sum_congr rfl fun x _ => by rcases hv x with h|h <;> simp [h]
      have hv' : (∑ x, v t x) < (N:ℝ) + 1 := by
        have ht' : t < 1 := by rw [vi] at ht; rcases ht with h|h <;> linarith
        simp only [v,d,Finset.sum_add_distrib,← Finset.mul_sum]
        simpa using add_lt_add_of_le_of_lt hn ht'
      rw [e] at hv' ⊢
      exact_mod_cast (Nat.le_of_lt_succ (by exact_mod_cast hv' :
        (Finset.univ.filter fun x => v t x = 1).card < N+1))
    rcases concave_line a b hb hz w d hd (-w i) (1-w i) (by linarith) (by linarith) with h|h
    · exact go _ (Or.inl (by rw [vi]; ring)) h
    exact go _ (Or.inr (by rw [vi]; ring)) h

def spinPair (u : ι → Orbital) (σ : ι → Fin 2) (i j : ι) :=
  direct (u i) (u j) - if σ i = σ j then exchange (u i) (u j) else 0

omit [Fintype ι] in
theorem spinPair_self (u : ι → Orbital) (σ : ι → Fin 2) (i : ι) :
    spinPair u σ i i = 0 := by simp [spinPair,direct,exchange]

omit [Fintype ι] in
theorem spinPair_symm (u : ι → Orbital) (σ : ι → Fin 2) (i j : ι) :
    spinPair u σ i j = spinPair u σ j i := by
  unfold spinPair direct exchange
  rw [coulomb_flip, coulomb_flip (fun x => (u i).f x * (u j).f x)]
  simp only [eq_comm (a := σ i) (b := σ j)]

private theorem half_pair {M : ℕ} (b : Fin M → Fin M → ℝ)
    (hs : ∀ i j, b i j = b j i) (hz : ∀ i, b i i = 0) :
    pairSum b = (∑ i, ∑ j, b i j) / 2 := by
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_two]
  unfold pairSum
  conv => lhs; rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h,not_lt.mpr h.le]
  · simp [h,hz]
  simp [h,not_lt.mpr h.le,hs j i]

theorem energy_antitone (Z : ℕ) : Antitone (E Z) := by
  intro m n h
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (real_hvz_mono Z (n+1) (by omega)).trans ih

open scoped Classical in
def spinON (u : ι → Orbital) (σ : ι → Fin 2) :=
  ∀ i j, σ i = σ j → (∫ x, (u i).f x * (u j).f x) = if i = j then 1 else 0

theorem fractional_variational (Z N : ℕ) (u : ι → Orbital) (σ : ι → Fin 2)
    (hu : ∀ i, Regular (u i)) (ho : spinON u σ)
    (w : ι → ℝ) (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) (hn : (∑ i, w i) ≤ N) :
    E Z N ≤ fractionalEnergy (fun i => oneEnergy Z (u i)) (spinPair u σ) w := by
  classical
  have hb (i j) : 0 ≤ spinPair u σ i j := by
    unfold spinPair
    split
    · exact pair_nonneg (hu i) (hu j)
    rw [sub_zero]
    exact integral_nonneg fun _ =>
      div_nonneg (mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (norm_nonneg _)
  refine round_occupations _ _ hb (spinPair_self _ _) _ _ ?_ w hw hn
  intro v hv hm
  let S := Finset.univ.filter fun i => v i = 1
  let e := (Fintype.equivFin ↥S).symm
  let f := fun i => (e i).val
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have sum (g : ι → ℝ) : ∑ i, v i * g i = ∑ i, g (f i) := by
    calc
      _ = ∑ i, if v i = 1 then g i else 0 := Finset.sum_congr rfl fun i _ => by
        rcases hv i with h|h <;> simp [h]
      _ = ∑ i ∈ S, g i := (Finset.sum_filter _ _).symm
      _ = ∑ i : ↥S, g i := Finset.sum_subtype S (fun _ => Iff.rfl) g
      _ = _ := (Equiv.sum_comp e (fun i : ↥S => g i)).symm
  have hcard : Fintype.card ↥S ≤ N := by
    have h := sum (fun _ => 1)
    simp only [mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
    rw [h,Fintype.card_fin] at hm
    exact_mod_cast hm
  have hon : Orthonormal (u ∘ f) (σ ∘ f) := by
    intro i j hij
    simpa only [Function.comp_apply,inj.eq_iff] using ho (f i) (f j) hij
  have H := (energy_antitone Z hcard).trans (variational _ (fun i => hu (f i)) hon Z)
  rw [half_pair (interaction (fun i => u (f i)) (σ ∘ f)) (fun i j => spinPair_symm u σ (f i) (f j))
    (fun i => spinPair_self u σ (f i))] at H
  unfold fractionalEnergy
  rw [sum]
  have hs (i) : ∑ j, v i * v j * spinPair u σ i j =
      v i * ∑ j, spinPair u σ i (f j) := by
    rw [← sum (spinPair u σ i),Finset.mul_sum]
    simp only [mul_assoc]
  simp_rw [hs]
  rw [sum]
  exact H

theorem occupation_rounding {M : ℕ} (Z N : ℕ) (u : Fin M → Orbital) (σ : Spins M)
    (hu : ∀ i, Regular (u i)) (ho : Orthonormal u σ)
    (w : Fin M → ℝ) (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) (hn : (∑ i, w i) ≤ N) :
    E Z N ≤ (∑ i, w i * oneEnergy Z (u i)) +
      pairSum (fun i j => w i * w j * interaction u σ i j) := by
  rw [half_pair _ (fun i j => by
      change w i * w j * spinPair u σ i j = w j * w i * spinPair u σ j i
      rw [mul_comm (w i),spinPair_symm])
    (fun i => by change w i * w i * spinPair u σ i i = 0; rw [spinPair_self,mul_zero])]
  apply fractional_variational Z N u σ hu _ w hw hn
  intro i j h
  rw [ho i j h]
  split_ifs <;> rfl

end
end AtomicIonization.Unconditional.Slater
