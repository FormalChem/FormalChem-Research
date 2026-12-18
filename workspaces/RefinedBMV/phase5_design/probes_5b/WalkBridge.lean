import Walk
import Interfaces

namespace RefinedBMV.Probe5B
open Matrix Filter
open scoped Topology
noncomputable section
def slots (n : ℕ) (a : V) : W4 :=
  fun i j k l => deltaKernel n 4 ![a i,a j,a k,a l]

private theorem sum_cons {U : Type} [Fintype U] {k : ℕ} (f : (Fin (k+1) → U) → ℝ) :
    ∑ p, f p = ∑ i, ∑ q : Fin k → U, f (Fin.cons i q) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => U)).sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem sum_four {U : Type} [Fintype U] (f : (Fin 4 → U) → ℝ) :
    ∑ p, f p = ∑ i, ∑ j, ∑ k, ∑ l, f ![i,j,k,l] := by
  simp [sum_cons, show (default : Fin 0 → U) = ![] from Subsingleton.elim _ _]

private theorem flat (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    deltaKernel n 4 ![x,x,x,x] = 0 := by
  rw [show (![x,x,x,x] : Fin 4 → ℝ) = fun _ => x by funext i; fin_cases i <;> rfl]
  have hC : ((compositions n 4).card : ℝ) ≠ 0 := by
    rw [card_compositions n 4 (by decide)]; exact_mod_cast Nat.choose_ne_zero (by omega)
  simp only [deltaKernel, kappaKernel, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast_mul hx,
    Finset.sum_congr rfl (fun c (hc : c ∈ compositions n 4) =>
      congrArg (fun k : ℕ => x ^ k) (mem_compositions.mp hc))]
  rw [show ((4:ℕ) : ℝ) * ((n : ℝ) / (4:ℕ)) = n by norm_num; ring, Real.rpow_natCast]
  simp [hC]

theorem paths_eq_quad (n : ℕ) (a : V) (ha : ∀ i, 0 ≤ a i) (B : B3) (hB : B.IsHermitian) :
    (∑ p : Fin 4 → Idx, (pathWeight B p).re * deltaKernel n 4 (a ∘ p)) =
      4 * quad (edgeM (slots n a) B) (crossV (slots n a)) (diagV B)
        (edgeC (slots n a) B) (tri B) := by
  have hw (i j k l : Idx) : pathWeight B ![i,j,k,l] = B i j * B j k * B k l * B l i := by
    rw [pathWeight, Fin.prod_univ_four]; rfl
  have hh (i j k l : Idx) : deltaKernel n 4 (a ∘ ![i,j,k,l]) = slots n a i j k l := by
    unfold slots; congr 1; funext r; fin_cases r <;> rfl
  rw [sum_four]
  simp only [hw, hh]
  apply walk_sum _ _ hB (fun i => flat n _ (ha i))
  · intro i j k l _
    have he : ![a i,a j,a k,a l] ∘ Equiv.swap (0 : Fin 4) 1 = ![a j,a i,a k,a l] := by
      funext r; fin_cases r <;> simp [Equiv.swap_apply_def]
    simpa only [slots, he] using (deltaKernel_perm n 4 ![a i,a j,a k,a l] (Equiv.swap 0 1)).symm
  · intro i j k l _
    have he : ![a i,a j,a k,a l] ∘ Equiv.swap (1 : Fin 4) 2 = ![a i,a k,a j,a l] := by
      funext r; fin_cases r <;> simp [Equiv.swap_apply_def]
    simpa only [slots, he] using (deltaKernel_perm n 4 ![a i,a j,a k,a l] (Equiv.swap 1 2)).symm
  · intro i j k l _
    have he : ![a i,a j,a k,a l] ∘ Equiv.swap (2 : Fin 4) 3 = ![a i,a j,a l,a k] := by
      funext r; fin_cases r <;> simp [Equiv.swap_apply_def]
    simpa only [slots, he] using (deltaKernel_perm n 4 ![a i,a j,a k,a l] (Equiv.swap 2 3)).symm

def StrictAlgebra (n : ℕ) : Prop :=
  ∀ (a : V) (B : B3), (∀ i, 0 < a i) → Function.Injective a →
    B.IsHermitian → (∀ i j, i ≠ j → B i j ≠ 0) →
    let W := slots n a
    (edgeM W B).PosDef ∧ 0 ≤ quintic (edgeM W B) (crossV W) (edgeC W B) (edgeProd B)

theorem paths_of_strict {n : ℕ} (alg : StrictAlgebra n) : Paths4 n := by
  intro a B ha hB
  let u (t : ℝ) (i : Idx) := a i + t*((i.val:ℝ)+1)
  let D (t : ℝ) : B3 := Matrix.of fun i j => B i j + (t:ℂ)
  let F (t : ℝ) := ∑ p : Fin 4 → Idx, (pathWeight (D t) p).re * deltaKernel n 4 (u t ∘ p)
  have hc : Continuous F := by
    unfold F pathWeight deltaKernel kappaKernel D u
    simp only [Matrix.of_apply, Function.comp_apply]
    refine continuous_finsetSum _ fun p _ => Continuous.mul ?_ (Continuous.sub ?_ ?_)
    · fun_prop
    · refine continuous_const.mul (continuous_finsetSum _ fun c _ => ?_)
      exact continuous_finsetProd _ fun j _ => by fun_prop
    · apply (Real.continuous_rpow_const (by positivity)).comp
      exact continuous_finsetProd _ fun j _ => by fun_prop
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hinj : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j, u t i = u t j → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : a i = a j
    · filter_upwards [hpos] with t ht
      intro e
      apply Fin.ext
      simp only [u, h, add_right_inj] at e
      exact_mod_cast add_right_cancel (mul_left_cancel₀ ht.ne' e)
    · have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, u t i ≠ u t j := by
        apply (show Continuous (fun t => u t i - u t j) by unfold u; fun_prop).continuousWithinAt.tendsto.eventually_ne
          (by simpa [u] using sub_ne_zero.mpr h) |>.mono
        exact fun _ e => sub_ne_zero.mp e
      exact hh.mono (fun _ e eq => (e eq).elim)
  have hoff : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → D t i j ≠ 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : B i j = 0
    · filter_upwards [hpos] with t ht
      simp [D, h, ht.ne']
    · have ht : Tendsto (fun t => D t i j) (𝓝[>] 0) (𝓝 (D 0 i j)) :=
        (show Continuous (fun t => D t i j) by simp [D]; fun_prop).continuousWithinAt
      exact (ht.eventually_ne (show D 0 i j ≠ 0 by simpa [D])).mono (fun _ e _ => e)
  have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ F t := by
    filter_upwards [hpos, hinj, hoff] with t ht hi ho
    have hu (i) : 0 < u t i := add_pos_of_nonneg_of_pos (ha _) (by positivity)
    have hd : (D t).IsHermitian := by
      change (D t)ᴴ = D t
      ext i j : 1
      simp only [Matrix.conjTranspose_apply, D, Matrix.of_apply, star_add, hB.apply]
      simp
    obtain ⟨hm,hq⟩ := alg (u t) (D t) hu (fun {i j} => hi i j) hd ho
    have htau := tri_bound (D t) hd
    unfold F
    rw [paths_eq_quad _ _ (fun i => (hu i).le) _ hd]
    exact mul_nonneg (by norm_num) ((schur_iff _ _ _ _ hm ((sq_nonneg _).trans htau)).mp hq _ _ htau)
  have hh0 := ge_of_tendsto (f := F) (x := 𝓝[>] 0) hc.continuousWithinAt hh
  have du : D 0 = B := by ext i j : 1; simp [D]
  have uu : u 0 = a := by funext i; simp [u]
  simpa only [F, du, uu] using hh0

theorem frozen_of_strict {n : ℕ} (h : StrictAlgebra n) :
    E4 n ∧ ConjectureE 3 n 4 ∧ ConjectureL 3 n 4 := by
  have e := hermitian_of_paths (paths_of_strict h)
  exact ⟨e, freezeE e, freezeL e⟩

#print axioms paths_eq_quad
#print axioms frozen_of_strict
end
end RefinedBMV.Probe5B
