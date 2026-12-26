module

public import FormalChemResearch.RefinedBMV.Tail.Panel

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Finset Real Filter Topology intervalIntegral
noncomputable section

def synth (xs : List ℝ) (f : ℕ → ℝ) (t : ℝ) :=
  ∑ i ∈ range xs.length, f i * basis xs i t

theorem synth_cont (xs : List ℝ) (f : ℕ → ℝ) : Continuous (synth xs f) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_basis xs i)

theorem synth_cons (x : ℝ) (xs : List ℝ) (f : ℕ → ℝ) (t : ℝ) :
    synth (x::xs) f t = f 0*exp (x*t) + J x (synth xs (fun i => f (i+1))) t := by
  rw [synth,List.length_cons,sum_range_succ',add_comm]
  simp only [basis]
  congr 1
  unfold synth J
  simp only [mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp_rw [mul_left_comm (exp (-x*_)) (f (i+1)),integral_const_mul]
    ring
  · intro i _
    have := continuous_basis xs i
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem synth_zero (xs : List ℝ) (f : ℕ → ℝ) (h : ∀ t : ℝ, 0 < t → synth xs f t = 0) :
    ∀ i < xs.length, f i = 0 := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    have h0 : synth (x::xs) f 0 = 0 := by
      exact tendsto_nhds_unique ((synth_cont (x::xs) f).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))) (tendsto_const_nhds.congr'
          (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (h t ht).symm))
    simp [synth_cons,J] at h0
    let g := synth xs (fun i => f (i+1))
    have hg : Continuous g := synth_cont _ _
    have e (t : ℝ) (ht : 0 < t) : (∫ r in (0:ℝ)..t, exp (-x*r)*g r) = 0 := by
      have v := h t ht
      rw [synth_cons,h0,zero_mul,zero_add,J] at v
      exact (mul_eq_zero.mp v).resolve_left (exp_pos _).ne'
    have eg (t : ℝ) (ht : 0 < t) : g t = 0 := by
      have hc : Continuous fun r => exp (-x*r)*g r := by fun_prop
      have hd := integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
        hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
      have eq : (fun u => ∫ r in (0:ℝ)..u, exp (-x*r)*g r) =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
        filter_upwards [lt_mem_nhds ht] with u hu using e u hu
      exact (mul_eq_zero.mp ((hd.congr_of_eventuallyEq eq.symm).unique (hasDerivAt_const t 0))).resolve_left
        (exp_pos _).ne'
    rintro (_|i) hi
    · exact h0
    · exact ih (fun j => f (j+1)) eg i (by simpa using hi)

theorem synth_unique (xs : List ℝ) (f g : ℕ → ℝ)
    (h : ∀ t : ℝ, 0 < t → synth xs f t = synth xs g t) (i : ℕ) (hi : i < xs.length) :
    f i = g i := by
  apply sub_eq_zero.mp
  refine synth_zero xs (fun j => f j-g j) ?_ i hi
  intro t ht
  simpa only [synth,sub_mul,sum_sub_distrib,sub_eq_zero] using h t ht

theorem synth_extend (xs ys : List ℝ) (f : ℕ → ℝ) (t : ℝ) :
    synth (xs++ys) (fun i => if i < xs.length then f i else 0) t = synth xs f t := by
  unfold synth
  rw [List.length_append,← sum_subset (range_mono (Nat.le_add_right xs.length ys.length))
    (by intro i _ hi; simp [show ¬ i < xs.length from mt mem_range.mpr hi])]
  exact sum_congr rfl fun i hi => by
    simp only [ite_eq_left (mem_range.mp hi),basis_append xs ys i (mem_range.mp hi)]

theorem synth_prefix (xs ys : List ℝ) (f g : ℕ → ℝ)
    (h : ∀ t : ℝ, 0 < t → synth xs f t = synth (xs++ys) g t) (i : ℕ) (hi : i < xs.length) :
    f i = g i := by
  have he := synth_unique (xs++ys) (fun j => if j < xs.length then f j else 0) g
    (fun t ht => (synth_extend xs ys f t).trans (h t ht)) i (by simp; omega)
  simpa only [ite_eq_left hi] using he

theorem plane_prefix (xs ys X Y : List ℝ) (f g : Table)
    (h : ∀ t u : ℝ, 0 < t → 0 < u →
      synth xs (fun i => synth ys (f i) u) t =
        synth (xs++X) (fun i => synth (ys++Y) (g i) u) t)
    (i j : ℕ) (hi : i < xs.length) (hj : j < ys.length) :
    f i j = g i j :=
  synth_prefix ys Y (f i) (g i) (fun u hu =>
    synth_prefix xs X _ _ (fun t ht => h t u ht hu) i hi) j hj

theorem panel_cell {q : Fin 7} {i : Fin 6} {p : Panel} {xs ys : Axis}
    (hm : Matches q i p) (h : supported xs ys p = true) {M : ℝ} (hM : 0 ≤ M)
    (s v w : ℝ) (k l : ℕ) (hk : k < xs.length) (hl : l < ys.length) :
    sample p (adjusted M xs ys k l) s v w =
      cell (source q i).support (amplitude (source q i) s v w M)
        (value M ∘ rateX) (value M ∘ rateY)
        ((complete xs (source q i) rateX).map (value M))
        ((complete ys (source q i) rateY).map (value M)) k l := by
  let X := ((source q i).support.toList.map rateX).filter fun r => r ∉ xs
  let Y := ((source q i).support.toList.map rateY).filter fun r => r ∉ ys
  refine plane_prefix (xs.map (value M)) (ys.map (value M)) (X.map (value M)) (Y.map (value M))
    (fun k l => sample p (adjusted M xs ys k l) s v w) _ ?_ k l (by simpa) (by simpa)
  intro t u ht hu
  have hx : 1 < exp (5*t) := one_lt_exp_iff.mpr (by positivity)
  have hy : 1 < exp (5*u) := one_lt_exp_iff.mpr (by positivity)
  let G : Gaps := ⟨51+M,exp (5*t),exp (5*u),exp ((51+M)*u),by positivity,hx,hy,exp_pos _⟩
  have he := sample_sum M t u s v w xs ys p h
  have e := hm G (Clearing.cleared (51+M) (exp (5*t)) (exp (5*u)) (exp ((51+M)*t))
    (exp ((51+M)*u))) s v w
  have he' := (he.trans e.symm).trans (source_expansion q i s v w M t u)
  have hh := he'.trans (two_axes (a := value M ∘ rateX) (b := value M ∘ rateY)
    (amplitude (source q i) s v w M) (covered xs _ _ M) (covered ys _ _ M) t u)
  simp only [plane,integrate,synth,sum_mul,complete,← List.map_append,List.length_map] at hh ⊢
  refine hh.trans ?_
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

def Inside (xs ys : Axis) (p : Panel) (qs : List Allocation) :=
  ∀ k < xs.length, 4 ≤ k → ∀ l < ys.length, 4 ≤ l → Interior xs ys p qs k l

theorem with_boundary {q : Fin 7} {i : Fin 6} {p : Panel} {xs ys : Axis}
    (hm : Matches q i p) (h : supported xs ys p = true)
    (hc : Inside xs ys p (tailMoves (moves q i))) :
    ∀ k < xs.length, ∀ l < ys.length, Interior xs ys p (tailMoves (moves q i)) k l := by
  intro k hk l hl
  by_cases he : k < 4 ∨ l < 4
  · intro M s v w hM _ _ _
    rw [panel_cell hm h hM s v w k l hk hl,boundary_change q i _ k l he,
      boundary_cell q i M s v w _ _ k l he]
  exact hc k hk (by omega) l hl (by omega)

end
end FormalChemResearch.RefinedBMV.Sweep
