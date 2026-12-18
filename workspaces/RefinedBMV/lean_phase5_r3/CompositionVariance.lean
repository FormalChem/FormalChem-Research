import CompositionMoments

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace RefinedBMV.Phase5R3
open Mirror Finset
noncomputable section
variable {m n : ℕ}

theorem composition_perm_sum {M : Type*} [AddCommMonoid M]
    (n : ℕ) (e : Equiv.Perm (Fin m)) (f : (Fin m → ℕ) → M) :
    ∑ c ∈ compositions n m, f (c ∘ e) = ∑ c ∈ compositions n m, f c := by
  apply Finset.sum_nbij' (fun c => c ∘ e) (fun c => c ∘ e.symm)
  · simp [Function.comp_def, e.sum_comp]
  · simp [Function.comp_def, e.symm.sum_comp]
  · intro c _; funext j; simp
  · intro c _; funext j; simp
  · intros; rfl

theorem composition_sum_cast {c : Fin m → ℕ} (hc : c ∈ compositions n m) :
    ∑ i, (c i : ℝ) = (n : ℝ) := by
  exact_mod_cast mem_compositions.mp hc

theorem composition_first (n : ℕ) (i : Fin m) :
    (m : ℝ) * (∑ c ∈ compositions n m, (c i : ℝ)) = (compositions n m).card * (n : ℝ) := by
  have h (j : Fin m) : ∑ c ∈ compositions n m, (c j : ℝ) =
      ∑ c ∈ compositions n m, (c i : ℝ) := by
    simpa using composition_perm_sum n (Equiv.swap i j) (fun c => (c i : ℝ))
  calc
    _ = ∑ j : Fin m, ∑ c ∈ compositions n m, (c j : ℝ) := by
      simp_rw [h]
      simp
    _ = _ := by
      rw [sum_comm]
      exact (sum_congr rfl fun _ hc => composition_sum_cast hc).trans (by simp)

private def transfer (i j : Fin m) (c : Fin m → ℕ) (a : Fin m) : ℕ :=
  c a - (if a = i then 1 else 0) + (if a = j then 1 else 0)

private theorem transfer_mem {i j : Fin m} {c : Fin m → ℕ}
    (hc : c ∈ (compositions n m).filter (fun c => 0 < c i)) :
    transfer i j c ∈ (compositions n m).filter (fun c => 0 < c j) := by
  obtain ⟨h,hi⟩ := mem_filter.mp hc
  refine mem_filter.mpr ⟨mem_compositions.mpr ?_, by simp [transfer]⟩
  have e : ∀ a, transfer i j c a + (if a = i then 1 else 0) =
      c a + (if a = j then 1 else 0) := by
    intro a
    by_cases hai : a = i
    · subst a; simp only [transfer, ite_true]; omega
    · simp [transfer, hai]
  have h' := congrArg (fun f : Fin m → ℕ => ∑ a, f a) (funext e)
  simpa [sum_add_distrib, mem_compositions.mp h] using h'

private theorem transfer_inv {i j : Fin m} {c : Fin m → ℕ}
    (hc : c ∈ (compositions n m).filter (fun c => 0 < c i)) :
    transfer j i (transfer i j c) = c := by
  have h := (mem_filter.mp hc).2
  funext a
  unfold transfer
  by_cases ha : a = i
  · subst a; split_ifs <;> omega
  · simp [ha]

/-- Transfer one unit from i to j. Both vanishing boundary terms are included. -/
theorem composition_transfer (n : ℕ) (i j : Fin m) (hij : i ≠ j) :
    ∑ c ∈ compositions n m, (c i : ℝ) * (c i - 1) =
      2 * ∑ c ∈ compositions n m, (c i : ℝ) * c j := by
  let f := fun c : Fin m → ℕ => (c i : ℝ) * (c i - 1) * (c j + 1)
  let g := fun c : Fin m → ℕ => ((c i : ℝ) + 1) * c i * c j
  have e : ∑ c ∈ compositions n m, f c = ∑ c ∈ compositions n m, g c := by
    have hi (c : Fin m → ℕ) (_ : c ∈ compositions n m) (h : f c ≠ 0) : 0 < c i :=
      Nat.pos_of_ne_zero fun h0 => h (by simp [f, h0])
    have hj (c : Fin m → ℕ) (_ : c ∈ compositions n m) (h : g c ≠ 0) : 0 < c j :=
      Nat.pos_of_ne_zero fun h0 => h (by simp [g, h0])
    rw [← sum_filter_of_ne hi, ← sum_filter_of_ne hj]
    refine sum_nbij' (transfer i j) (transfer j i) (fun _ => transfer_mem)
      (fun _ => transfer_mem) (fun _ => transfer_inv) (fun _ => transfer_inv) ?_
    intro c hc
    have h := (mem_filter.mp hc).2
    simp [f, g, transfer, hij, hij.symm, Nat.cast_sub (show 1 ≤ c i from h)]
  have he : ∑ c ∈ compositions n m, (f c - g c) = 0 := by rw [sum_sub_distrib, e, sub_self]
  rw [← sub_eq_zero, mul_sum, ← sum_sub_distrib, ← he]
  exact sum_congr rfl fun c _ => by dsimp [f, g]; ring

def crossMoment (n m : ℕ) : ℝ :=
  (compositions n m).card * (n : ℝ) * (n-1) / (m * ((m : ℝ)+1))

theorem composition_cross (n : ℕ) (i j : Fin m) (hij : i ≠ j) :
    (∑ c ∈ compositions n m, (c i : ℝ) * c j) = crossMoment n m := by
  let F := fun a : Fin m => ∑ c ∈ compositions n m, (c i : ℝ) * c a
  let u := ∑ c ∈ compositions n m, (c i : ℝ)
  have h (a : Fin m) : F a = F j + if i = a then F j + u else 0 := by
    by_cases ha : i = a
    · subst a
      rw [ite_eq_left rfl, ← add_assoc, ← two_mul]
      dsimp [F,u]
      rw [← composition_transfer n i j hij, ← sum_add_distrib]
      exact sum_congr rfl fun c _ => by ring
    · rw [ite_eq_right ha, add_zero]
      simpa [F, Equiv.swap_apply_of_ne_of_ne hij ha] using
        composition_perm_sum n (Equiv.swap j a) (fun c => (c i : ℝ) * c j)
  have hs : ∑ a, F a = u * n := by
    unfold F u
    rw [sum_comm, sum_mul]
    exact sum_congr rfl fun c hc => by rw [← mul_sum, composition_sum_cast hc]
  have hf : (∑ a, F a) = (∑ a, (F j + if i = a then F j + u else 0)) :=
    sum_congr rfl fun a _ => h a
  rw [hf] at hs
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fintype.sum_ite_eq] at hs
  have hu : (m : ℝ) * u = (compositions n m).card * (n : ℝ) := composition_first n i
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  change F j = crossMoment n m
  rw [crossMoment, eq_div_iff (by positivity)]
  linear_combination (m : ℝ) * hs + ((n : ℝ) - 1) * hu

def diagExcess (n m : ℕ) : ℝ :=
  crossMoment n m + (compositions n m).card * (n : ℝ) / m

theorem composition_second (n : ℕ) (hm : 2 ≤ m) (i j : Fin m) :
    ∑ c ∈ compositions n m, (c i : ℝ) * c j =
      crossMoment n m + if i = j then diagExcess n m else 0 := by
  by_cases hij : i = j
  · subst j
    obtain ⟨a, ha⟩ : ∃ a : Fin m, i ≠ a := by
      by_cases hi : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by simp [h] at hi⟩
      · exact ⟨⟨0, by omega⟩, fun h => by simp [h] at hi⟩
    have h := composition_transfer n i a ha
    rw [composition_cross n i a ha] at h
    have h' : (∑ c ∈ compositions n m, (c i : ℝ)) =
        (compositions n m).card * (n : ℝ) / m := by
      rw [eq_div_iff (by positivity), mul_comm, composition_first]
    simp only [mul_sub, mul_one, sum_sub_distrib, h'] at h
    rw [ite_eq_left rfl, diagExcess]
    linarith only [h]
  rw [ite_eq_right hij, add_zero, composition_cross n i j hij]

theorem composition_square (n : ℕ) (hm : 2 ≤ m) (x : Fin m → ℝ) :
    ∑ c ∈ compositions n m, (∑ i, (c i : ℝ) * x i)^2 =
      crossMoment n m * (∑ i, x i)^2 + diagExcess n m * ∑ i, x i ^ 2 := by
  simp only [sq, sum_mul_sum]
  rw [sum_comm, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, mul_sum]
  rw [← Fintype.sum_ite_eq i (fun j => diagExcess n m * (x i * x j)), ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = (∑ c ∈ compositions n m, (c i : ℝ) * c j) * (x i * x j) := by
      rw [sum_mul]
      exact sum_congr rfl fun c _ => by ring
    _ = _ := by rw [composition_second n hm]; split <;> ring

def varianceFactor (n m : ℕ) : ℝ :=
  (1 + (m : ℝ)/n) / ((m : ℝ)^2 * (m+1))

theorem composition_variance (hn : 1 ≤ n) (hm : 2 ≤ m) (x : Fin m → ℝ) :
    ((compositions n m).card : ℝ)⁻¹ *
        ∑ c ∈ compositions n m, (∑ i, ((c i : ℝ)/n) * x i)^2 -
      (∑ i, (m : ℝ)⁻¹ * x i)^2 =
      varianceFactor n m * (m * (∑ i, x i^2) - (∑ i, x i)^2) := by
  have hC := compositions_card_ne_zero n m (by omega)
  have hsum (c : Fin m → ℕ) :
      (∑ i, ((c i : ℝ)/n) * x i)^2 = (n : ℝ)⁻¹^2 * (∑ i, (c i : ℝ) * x i)^2 := by
    rw [← mul_pow, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  simp_rw [hsum]
  rw [← mul_sum, composition_square n hm, ← mul_sum]
  unfold varianceFactor diagExcess crossMoment
  field_simp
  ring

end
end RefinedBMV.Phase5R3
