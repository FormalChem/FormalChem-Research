module

public import FormalChemResearch.LowerEndotacticPersistence.Levels

@[expose] public section
noncomputable section
namespace LowerEndotacticPersistence
open Set Filter MeasureTheory LowerEndotacticPersistence.Affine
variable {ι : Type*} {T : ℝ} {A : Finset ι}

theorem ac_minimum (hne : A.Nonempty) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ A, AbsolutelyContinuousOnInterval (g i) 0 T) :
    AbsolutelyContinuousOnInterval (fun t => A.inf' hne fun i => g i t) 0 T := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hg i (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    let v (t : ℝ) := s.inf' hs fun j => g j t
    have hv : AbsolutelyContinuousOnInterval v 0 T :=
      ih fun j hj => hg j (Finset.mem_cons_of_mem hj)
    have hu := hg i (Finset.mem_cons_self ..)
    have ab := (lipschitzWith_one_norm (E := ℝ)).comp_absolutelyContinuousOnInterval (hu.sub hv)
    apply (((hu.add hv).sub ab).const_mul (1/2)).congr
    intro t _
    simp only [Finset.inf'_cons hs]
    change 1/2 * (g i t + v t - ‖g i t - v t‖) = min (g i t) (v t)
    rw [Real.norm_eq_abs,min_def]
    split
    · rw [abs_of_nonpos (by linarith)]
      ring
    · rw [abs_of_pos (by linarith)]
      ring

theorem caratheodory_finset_inf'_monotoneOn (hT : 0 ≤ T) (hne : A.Nonempty)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ A, AbsolutelyContinuousOnInterval (g i) 0 T)
    (hd : ∀ᵐ t : ℝ, 0 < t → t ≤ T → ∀ i ∈ A, (∀ j ∈ A, g i t ≤ g j t) →
      ∃ v : ℝ, HasDerivAt (g i) v t ∧ 0 ≤ v) :
    MonotoneOn (fun t => A.inf' hne fun i => g i t) (Icc 0 T) := by
  let f (t : ℝ) := A.inf' hne fun i => g i t
  have ac := ac_minimum hne g hg
  intro a ha b hb hab
  have sub : uIcc a b ⊆ uIcc 0 T := by
    rw [uIcc_of_le hab,uIcc_of_le hT]
    exact Icc_subset_Icc ha.1 hb.2
  apply sub_nonneg.mp
  rw [← (ac.mono sub).integral_deriv_eq_sub]
  apply intervalIntegral.integral_nonneg_of_ae_restrict hab
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [ac.ae_differentiableAt,hd,(show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff])] with t ht hv hn h
  obtain ⟨i,hi,hm⟩ := A.exists_min_image (fun j => g j t) hne
  obtain ⟨v,hdv,hv0⟩ := hv ((ha.1.trans h.1).lt_of_ne (Ne.symm hn)) (h.2.trans hb.2) i hi hm
  have loc : IsLocalMin (fun s => g i s - f s) t := by
    have eq : f t = g i t := (A.inf'_le _ hi).antisymm (Finset.le_inf' hne _ hm)
    filter_upwards with s
    rw [eq,sub_self]
    exact sub_nonneg.mpr (A.inf'_le _ hi)
  have eq := loc.hasDerivAt_eq_zero (hdv.sub (ht (sub (by rwa [uIcc_of_le hab]))).hasDerivAt)
  exact (sub_eq_zero.mp eq) ▸ hv0

variable {n : ℕ}

def score (M h : ℝ) (L : Plane n) (x : Vec n) := L.r ⬝ᵥ x + M * L.c h

theorem ac_score (M h : ℝ) (L : Plane n) {x : ℝ → Vec n}
    (hx : ∀ i, AbsolutelyContinuousOnInterval (fun t => x t i) 0 T) :
    AbsolutelyContinuousOnInterval (fun t => score M h L (x t)) 0 T := by
  have aux (s : Finset (Fin n)) :
      AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, L.r i * x t i) 0 T := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact contDiffOn_const.absolutelyContinuousOnInterval
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((hx i).const_mul _).add ih
  exact (aux Finset.univ).add (show AbsolutelyContinuousOnInterval (fun _ : ℝ => M * L.c h) 0 T from contDiffOn_const.absolutelyContinuousOnInterval)

theorem deriv_score (M h : ℝ) (L : Plane n) {x : ℝ → Vec n} {v : Vec n} {t : ℝ}
    (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => score M h L (x s)) (L.r ⬝ᵥ v) t := by
  unfold score dotProduct
  exact (HasDerivAt.fun_sum (A := fun i s => L.r i * x s i) (A' := fun i => L.r i * v i)
    (fun i _ => (hasDerivAt_pi.mp hx i).const_mul _)).add_const _

end LowerEndotacticPersistence
