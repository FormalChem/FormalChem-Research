module

public import FormalChemResearch.EnzymeCRNT.Class

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Chemlib.Kinetics

variable {m r : ℕ} [NeZero m] (σ : Assignment m r) (k : Rates (Fin (m*3)))
  (x : Species m r → ℝ)

def boundAt (t : ℝ) (i : Fin m) := t / k (channel i 2)

def freeAt (t : ℝ) (a : Fin r) :=
  inventory σ x a - ∑ i, if σ i = some a then boundAt k t i else 0

def demand (t : ℝ) (i : Fin m) :=
  (k (channel i 1) + k (channel i 2)) * boundAt k t i / k (channel i 0)

def available (t : ℝ) (i : Fin m) := (σ i).elim 1 (freeAt σ k x t)

-- Cap a trial concentration strictly above the total substrate. This gives
-- a continuous scalar equation even beyond the first enzyme exhaustion point.
def divisor (t : ℝ) (i : Fin m) :=
  max (available σ k x t i) (demand k t i / (total x + 1))

def trial (t : ℝ) : Species m r → ℝ :=
  Sum.elim (fun i => demand k t i / divisor σ k x t i)
    (Sum.elim (boundAt k t) (freeAt σ k x t))

variable {σ k x}

omit [NeZero m] in
theorem total_positive (hx : IsPos x) [NeZero m] : 0 < total x :=
  Finset.sum_pos (fun _ _ => add_pos (hx _) (hx _)) Finset.univ_nonempty

omit [NeZero m] in
theorem inventory_positive (σ : Assignment m r) (hx : IsPos x) (a : Fin r) :
    0 < inventory σ x a := by
  apply add_pos_of_nonneg_of_pos _ (hx _)
  exact Finset.sum_nonneg fun i _ => by split <;> first | exact (hx _).le | exact le_rfl

omit [NeZero m] in
theorem demand_pos (hk : PosRates k) {t : ℝ} (ht : 0 < t) (i : Fin m) : 0 < demand k t i :=
  div_pos (mul_pos (add_pos (hk _) (hk _)) (div_pos ht (hk _))) (hk _)

theorem divisor_pos (σ : Assignment m r) (hk : PosRates k) (hx : IsPos x)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin m) : 0 < divisor σ k x t i := by
  rcases ht.eq_or_lt with e | e
  · subst t
    apply lt_max_of_lt_left
    unfold available
    cases h : σ i with
    | none => exact zero_lt_one
    | some a => simpa [freeAt,boundAt] using inventory_positive σ hx a
  · exact lt_max_of_lt_right (div_pos (demand_pos hk e i) (add_pos (total_positive hx) zero_lt_one))

theorem trial_continuous (σ : Assignment m r) (hk : PosRates k) (hx : IsPos x) :
    ContinuousOn (fun t => total (trial σ k x t)) (Set.Ici 0) := by
  have hfree (a) : Continuous (fun t => freeAt σ k x t a) := by
    unfold freeAt boundAt
    apply continuous_const.sub
    apply continuous_finsetSum
    intro i _
    by_cases e : σ i = some a <;> simp [e] <;> fun_prop
  have hav (i) : Continuous (fun t => available σ k x t i) := by
    unfold available
    cases σ i
    · exact continuous_const
    · exact hfree _
  have hd (i) : Continuous (fun t => divisor σ k x t i) := by
    unfold divisor
    apply (hav i).max
    unfold demand boundAt
    fun_prop
  unfold total
  apply continuousOn_finsetSum
  intro i _
  change ContinuousOn (fun t => demand k t i / divisor σ k x t i + boundAt k t i) _
  apply ContinuousOn.add
  · apply ContinuousOn.div _ (hd i).continuousOn (fun _ ht => (divisor_pos σ hk hx ht i).ne')
    unfold demand boundAt
    fun_prop
  · unfold boundAt
    fun_prop

theorem trial_nonneg (σ : Assignment m r) (hk : PosRates k) (hx : IsPos x)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin m) :
    0 ≤ trial σ k x t (.inl i) ∧ 0 ≤ trial σ k x t (.inr (.inl i)) := by
  have hb : 0 ≤ boundAt k t i := div_nonneg ht (hk _).le
  exact ⟨div_nonneg (div_nonneg (mul_nonneg (add_pos (hk _) (hk _)).le hb) (hk _).le)
    (divisor_pos σ hk hx ht i).le,hb⟩

theorem exists_throughput (σ : Assignment m r) (hk : PosRates k) (hx : IsPos x) :
    ∃ t : ℝ, 0 < t ∧ total (trial σ k x t) = total x := by
  let b := total x * k (channel 0 2)
  have hb : 0 < b := mul_pos (total_positive hx) (hk _)
  have hz : total (trial σ k x 0) = 0 := by simp [total,trial,demand,boundAt]
  have hu : total x ≤ total (trial σ k x b) := by
    apply le_trans _ (Finset.single_le_sum (f := fun i => trial σ k x b (.inl i) +
      trial σ k x b (.inr (.inl i))) (fun i _ => add_nonneg
        (trial_nonneg σ hk hx hb.le i).1 (trial_nonneg σ hk hx hb.le i).2) (Finset.mem_univ 0))
    have he : trial σ k x b (.inr (.inl 0)) = total x :=
      mul_div_cancel_right₀ _ (hk _).ne'
    rw [he]
    exact le_add_of_nonneg_left (trial_nonneg σ hk hx hb.le 0).1
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hb.le
    ((trial_continuous σ hk hx).mono Set.Icc_subset_Ici_self)
    ⟨hz.trans_le (total_positive hx).le, hu⟩
  refine ⟨t,lt_of_le_of_ne ht.1 ?_,he⟩
  rintro rfl
  exact (total_positive hx).ne (hz.symm.trans he)
