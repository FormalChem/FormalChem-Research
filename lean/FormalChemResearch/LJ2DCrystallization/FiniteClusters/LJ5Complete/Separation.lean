module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Attainment

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ
noncomputable section
open Five

def _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Separation_profile (q : ℝ) : ℝ := 2*(q⁻¹^3)^2-3*q⁻¹^3

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Separation_tail (q : ℝ) : -9/8 ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Separation_profile q := by
  unfold _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Separation_profile
  linarith [sq_nonneg (4*q⁻¹^3-3)]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Separation_clip {u v c : ℝ} (hu : 19/10 ≤ u) (hv : 0 ≤ v) (hvu : v ≤ u)
    (hc : -1 ≤ c) (hd : c ≤ 1) :
    -u ≤ 2*v^2-3*v + 2*c*(v^2-v) := by
  rcases le_total v 1 with h|h
  · nlinarith only [hu,sq_nonneg (4*v-5/2),
      mul_nonneg (sub_nonneg.mpr hd) (mul_nonneg hv (sub_nonneg.mpr h))]
  · nlinarith only [hvu,mul_nonneg (show 0 ≤ 1+c by linarith)
      (mul_nonneg hv (sub_nonneg.mpr h))]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Separation_axial (X : Config 2 5) (hf : CollisionFree X)
    (hs : Stationary (ljEnergy 2 5) X) (i j : Fin 5) (hne : i ≠ j)
    (hm : ∀ k, k ≠ i → sqDist X i j ≤ sqDist X i k)
    (hu : 19/10 ≤ (sqDist X i j)⁻¹^3) :
    let u := (sqDist X i j)⁻¹^3;
    -3*u + 2*(u^2-u) ≤ ∑ k ∈ (Finset.univ.erase i).erase j, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Separation_profile (sqDist X i k) := by
  let u := (sqDist X i j)⁻¹^3
  let F (k : Fin 5) := (12*(sqDist X i k)⁻¹^4 - 12*(sqDist X i k)⁻¹^7) *
    coordDot (fun a => X i a - X k a) (fun a => X i a - X j a)
  have bound (k : Fin 5) (hk : k ∈ (Finset.univ.erase i).erase j) :
      -u + F k / 6 ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Separation_profile (sqDist X i k) := by
    have ne := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    let q := sqDist X i k
    let z := coordDot (fun a => X i a - X k a) (fun a => X i a - X j a)
    have pq : 0 < q := hf i k ne.symm
    have m := hm k ne
    have d : -q ≤ z ∧ z ≤ q := by
      simp only [q,z,sqDist,coordDot,Fin.sum_univ_two] at m ⊢
      constructor
      · linarith [sq_nonneg (2*X i 0-X k 0-X j 0),sq_nonneg (2*X i 1-X k 1-X j 1)]
      · linarith [sq_nonneg (X k 0-X j 0),sq_nonneg (X k 1-X j 1)]
    have c := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Separation_clip hu (show 0 ≤ q⁻¹^3 by positivity)
      (pow_le_pow_left₀ (by positivity) (inv_anti₀ (hf i j hne) m) 3)
      (show -1 ≤ z/q by rw [le_div_iff₀ pq]; linarith [d.1])
      (show z/q ≤ 1 by rw [div_le_iff₀ pq]; linarith [d.2])
    have eq : F k/6 = -(2*(z/q)*((q⁻¹^3)^2-q⁻¹^3)) := by
      change (12*q⁻¹^4-12*q⁻¹^7)*z/6 = _
      field_simp
      ring
    rw [eq]
    unfold _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Separation_profile
    change -u + _ ≤ 2*(q⁻¹^3)^2-3*q⁻¹^3
    change -u ≤ _ at c
    linarith
  have b := Finset.sum_le_sum bound
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_div,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i)] at b
  have e : ∑ k ∈ (Finset.univ.erase i).erase j, F k = 12*(u^2-u) := by
    rw [← show 12*((sqDist X i j)⁻¹^7-(sqDist X i j)⁻¹^4)*sqDist X i j =
      ∑ k ∈ (Finset.univ.erase i).erase j, F k from
      lj2d_stationary_axial_force_balance X hf hs i j hne]
    unfold u
    field_simp [(hf i j hne).ne']
  rw [e] at b
  norm_num at b
  dsimp only
  unfold u at b
  linarith

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Separation_closest (X : Config 2 5) (h : GlobalMinimizer (ljEnergy 2 5) X)
    (hm : ∀ i j, i ≠ j → sqDist X 0 1 ≤ sqDist X i j) :
    (2237/2500:ℝ)^2 ≤ sqDist X 0 1 := by
  by_contra! bad
  have hs := lj5_global_minimizer_stationary X h
  have hu : 19/10 ≤ (sqDist X 0 1)⁻¹^3 := by
    rw [inv_pow, ← one_div,le_div_iff₀ (pow_pos (h.1 0 1 (by decide)) 3)]
    linarith [pow_le_pow_left₀ (h.1 0 1 (by decide)).le bad.le 3]
  have a := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Separation_axial X h.1 hs 0 1 (by decide) (fun k hk => hm 0 k hk.symm) hu
  have b := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Separation_axial X h.1 hs 1 0 (by decide)
    (fun k hk => by rw [sym X 0 1]; exact hm 1 k hk.symm) (by rw [sym X 0 1]; exact hu)
  rw [sym X 0 1] at b
  rw [show ((Finset.univ.erase (0:Fin 5)).erase 1) = {2,3,4} by decide] at a
  rw [show ((Finset.univ.erase (1:Fin 5)).erase 0) = {2,3,4} by decide] at b
  have e : (∑ p ∈ unorderedPairs 5, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Separation_profile (sqDist X p.1 p.2)) ≤
      -717802375449/100000000000 := by
    refine le_trans (le_of_eq ?_) (lj5_minimum_upper X h)
    unfold ljEnergy
    conv => rhs; rw [← add_zero (∑ p ∈ unorderedPairs 5, ljPair (sqDist X p.1 p.2)),
      ← lj2d_stationary_virial_zero X h.1 hs, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    unfold _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Separation_profile ljPair
    ring
  norm_num [pairs5,-inv_pow] at e a b
  rw [show _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Separation_profile (sqDist X 0 1) = 2*((sqDist X 0 1)⁻¹^3)^2-3*(sqDist X 0 1)⁻¹^3 from rfl] at e
  linarith only [a,b,e,hu,sq_nonneg ((sqDist X 0 1)⁻¹^3-19/10),
    _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Separation_tail (sqDist X 2 3), _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Separation_tail (sqDist X 2 4), _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Separation_tail (sqDist X 3 4)]

theorem lj5_global_minimizer_bounds (X : Config 2 5) (h : GlobalMinimizer (ljEnergy 2 5) X)
    (i j : Fin 5) (hne : i ≠ j) :
    (2237/2500:ℝ)^2 ≤ sqDist X i j ∧ sqDist X i j ≤ (589/256:ℝ)^2 := by
  refine ⟨?_,by linarith [(lj5_sublevel_bounds X h.1 (lj5_minimum_upper X h) i j hne).2]⟩
  let f (σ : Perm) := sqDist X (σ 0) (σ 1)
  obtain ⟨σ,_,hs⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have m (a b : Fin 5) (hab : a ≠ b) : f σ ≤ sqDist X a b := by
    obtain ⟨τ,u,v⟩ := relabel a b hab
    simpa only [f,u,v] using hs τ (Finset.mem_univ τ)
  have hy : GlobalMinimizer (ljEnergy 2 5) (X ∘ σ) :=
    ⟨fun _ _ hab => h.1 _ _ (σ.injective.ne hab), fun Z hz =>
      (invariant X σ ljPair (by norm_num [ljPair])).trans_le (h.2 Z hz)⟩
  exact (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Separation_closest _ hy (fun _ _ hab => m _ _ (σ.injective.ne hab))).trans (m i j hne)

end
end MorseAnd2DLJ
