module

public import FormalChemResearch.EnzymeCRNT.Cluster

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Chemlib.Kinetics Chemlib.Dynamics Set Filter Topology
open FormalChem.Dynamics.GlobalAttractor.Persistence
open scoped Fin.CommRing

variable {m r : ℕ} [NeZero m] {σ : Assignment m r} {k : Rates (Fin (m*3))}
  {u : ℝ → Species m r → ℝ} {x y : Species m r → ℝ}

def Independent (σ : Assignment m r) := ∀ a i j, σ i = some a → σ j = some a → i = j

def occupied (σ : Assignment m r) (i : Fin m) : ℝ := (σ i).elim 0 (fun _ => 1)

theorem enzyme_derivative (h : Independent σ)
    (sol : IsGlobalForwardSolution ((cycleNetwork σ).massActionVF k) x u)
    (i : Fin m) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => enzyme σ (u s) i)
      (occupied σ i * (catalytic k (u t) i - binding σ k (u t) i)) t := by
  unfold enzyme occupied
  cases hi : σ i with
  | none => simpa using hasDerivAt_const t (1 : ℝ)
  | some a =>
    have load (z) : enzymeLoad σ z a = z (.inr (.inl i)) := by
      unfold enzymeLoad
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hj
        simp [show σ j ≠ some a from fun e => hj (h a j i e hi)]
      · simp
    have hc := hasDerivAt_pi.mp (sol.2 t ht) (.inr (.inl i))
    rw [complex_velocity] at hc
    have hd := hc.const_sub (inventory σ x a)
    simp only [neg_sub] at hd
    simp only [Option.elim,one_mul]
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ici_mem_nhds ht] with s hs
    have he := enzyme_total (trajectory_mem_stoich sol s hs) a
    rw [load] at he
    unfold inventory
    linarith

def bindingSlope (σ : Assignment m r) (k : Rates (Fin (m*3))) (i : Fin m) (z : Species m r → ℝ) :=
  k (channel i 0) * enzyme σ z i * (catalytic k z (i-1) - binding σ k z i) +
  (k (channel i 1) + occupied σ i * k (channel i 0) * z (.inl i)) *
    (catalytic k z i - binding σ k z i)

def catalyticSlope (σ : Assignment m r) (k : Rates (Fin (m*3))) (i : Fin m) (z : Species m r → ℝ) :=
  k (channel i 2) * (binding σ k z i - catalytic k z i)

theorem binding_derivative (h : Independent σ)
    (sol : IsGlobalForwardSolution ((cycleNetwork σ).massActionVF k) x u)
    (i : Fin m) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => binding σ k (u s) i) (bindingSlope σ k i (u t)) t := by
  have hs := hasDerivAt_pi.mp (sol.2 t ht) (.inl i)
  have hc := hasDerivAt_pi.mp (sol.2 t ht) (.inr (.inl i))
  have e := substrate_velocity σ k (u t) (i-1)
  rw [sub_add_cancel] at e
  rw [e] at hs
  rw [complex_velocity] at hc
  convert ((hs.mul (enzyme_derivative h sol i ht)).const_mul (k (channel i 0))).sub
    (hc.const_mul (k (channel i 1))) using 1
  · rfl
  unfold bindingSlope
  ring

theorem catalytic_derivative
    (sol : IsGlobalForwardSolution ((cycleNetwork σ).massActionVF k) x u)
    (i : Fin m) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => catalytic k (u s) i) (catalyticSlope σ k i (u t)) t := by
  have hc := hasDerivAt_pi.mp (sol.2 t ht) (.inr (.inl i))
  rw [complex_velocity] at hc
  exact hc.const_mul _

theorem propagate_max (hk : PosRates k) (hy : IsPos y)
    {s M : ℝ} (hn : s ≠ 0)
    (hb : ∀ i, s * binding σ k y i ≤ M) (hc : ∀ i, s * catalytic k y i ≤ M)
    (db : ∀ i, s * binding σ k y i = M → 0 ≤ s * bindingSlope σ k i y)
    (dc : ∀ i, s * catalytic k y i = M → 0 ≤ s * catalyticSlope σ k i y)
    (att : ∃ i, s * binding σ k y i = M ∨ s * catalytic k y i = M) :
    (cycleNetwork σ).massActionVF k y = 0 := by
  have toB (i) (e : s * catalytic k y i = M) : s * binding σ k y i = M := by
    have hd := dc i e
    unfold catalyticSlope at hd
    rw [mul_left_comm,mul_sub,e] at hd
    exact le_antisymm (hb i) (sub_nonneg.mp (nonneg_of_mul_nonneg_right hd (hk _)))
  have toC (i) (e : s * binding σ k y i = M) :
      s * catalytic k y (i-1) = M ∧ s * catalytic k y i = M := by
    have hd := db i e
    unfold bindingSlope at hd
    rw [mul_add,mul_left_comm s,mul_left_comm s (_ + _),mul_sub s,mul_sub s,e] at hd
    have h₁ := mul_pos (hk (channel i 0)) (enzyme_pos σ hy i)
    have ho : 0 ≤ occupied σ i := by unfold occupied; cases σ i <;> simp
    have h₂ := add_pos_of_pos_of_nonneg (hk (channel i 1))
      (mul_nonneg (mul_nonneg ho (hk (channel i 0)).le) (hy (.inl i)).le)
    constructor
    · apply le_antisymm (hc _)
      apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_right _ h₁
      linarith [mul_nonpos_of_nonneg_of_nonpos h₂.le (sub_nonpos.mpr (hc i))]
    · apply le_antisymm (hc _)
      apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_right _ h₂
      linarith [mul_nonpos_of_nonneg_of_nonpos h₁.le (sub_nonpos.mpr (hc (i-1)))]
  obtain ⟨j,hj⟩ := att
  have aux (n : ℕ) : s * binding σ k y (j-(n : Fin m)) = M := by
    induction n with
    | zero => simpa using hj.elim id (toB j)
    | succ n ih => rw [Nat.cast_succ,← sub_sub]; exact toB _ (toC _ ih).1
  apply steady_of_common_throughput (t := M/s) hk
  intro i
  have hi : s * binding σ k y i = M := by simpa using aux (j-i).val
  exact ⟨(eq_div_iff hn).mpr ((mul_comm _ _).trans hi),
    (eq_div_iff hn).mpr ((mul_comm _ _).trans (toC i hi).2)⟩
