module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Attainment

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ
noncomputable section
open Seven

def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_profile (q : ℝ) : ℝ := 2*(q⁻¹^3)^2-3*q⁻¹^3

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_background (X : Config 2 7) (hf : CollisionFree X) :
    -9/8*(1435604751/200000000) ≤
      _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_profile (sqDist X 2 3)+
      _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_profile (sqDist X 2 4)+
      _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_profile (sqDist X 2 5)+
      _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_profile (sqDist X 2 6)+
      _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_profile (sqDist X 3 4)+
      _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_profile (sqDist X 3 5)+
      _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_profile (sqDist X 3 6)+
      _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_profile (sqDist X 4 5)+
      _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_profile (sqDist X 4 6)+
      _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_profile (sqDist X 5 6) := by
  obtain ⟨r,hr,eq⟩ := intermediate_value_Icc (by norm_num : (1/2:ℝ) ≤ 2)
    (show ContinuousOn (fun x : ℝ => x^6) _ by fun_prop)
    (show (3/4:ℝ) ∈ Set.Icc ((1/2:ℝ)^6) (2^6) by constructor <;> norm_num)
  have hp : 0 < r := by linarith [hr.1]
  change r^6 = 3/4 at eq
  let Y : Config 2 7 := fun i k => r * X i k
  have e (i j : Fin 7) : sqDist Y i j = r^2 * sqDist X i j := by
    simp only [Y,sqDist,Fin.sum_univ_two]
    ring
  have f (i j : Fin 7) (hij : i ≠ j) :
      9/8*ljPair (sqDist Y i j) = _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_profile (sqDist X i j) := by
    have t : (sqDist Y i j)⁻¹^3 = 4/3 * (sqDist X i j)⁻¹^3 := by
      rw [inv_pow,e,mul_pow,← pow_mul,eq,inv_pow,mul_inv]
      norm_num
    unfold ljPair _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_profile
    rw [pow_mul _ 3 2,t]
    ring
  have z := tail5 Y (fun i j hij => by rw [e]; exact mul_pos (by positivity) (hf i j hij))
  linarith only [z,f 2 3 (by decide),f 2 4 (by decide),f 2 5 (by decide),f 2 6 (by decide),f 3 4 (by decide),f 3 5 (by decide),f 3 6 (by decide),f 4 5 (by decide),f 4 6 (by decide),f 5 6 (by decide)]

def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_modified (v c : ℝ) := 2*v^2-3*v + 2*c*(v^2-v)

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_clip {u v c : ℝ} (hu : 194/100 ≤ u) (hv : 0 ≤ v) (hvu : v ≤ u)
    (hc : -1 ≤ c) (hd : c ≤ 1/2) :
    -u ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_modified v c ∧ (-1/2 ≤ c → -4/3 ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_modified v c) ∧
    (v ≤ 1/8 → -73/100 ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_modified v c) := by
  unfold _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_modified
  rcases le_total v 1 with h|h
  · have t := mul_nonneg (sub_nonneg.mpr hd) (mul_nonneg hv (sub_nonneg.mpr h))
    have l := sq_nonneg (3*v-2)
    refine ⟨by linarith,fun _ => by linarith,fun z => ?_⟩
    linarith [sq_nonneg v]
  · have t := mul_nonneg hv (sub_nonneg.mpr h)
    refine ⟨?_,fun z => ?_,fun z => by linarith⟩
    · linarith [mul_nonneg (show 0 ≤ 1+c by linarith) t]
    · linarith [mul_nonneg (sub_nonneg.mpr z) t,sq_nonneg (v-1)]

def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_force (X : Config 2 7) (i j k : Fin 7) :=
  (12*(sqDist X i k)⁻¹^4 - 12*(sqDist X i k)⁻¹^7) *
    coordDot (fun a => X i a - X k a) (fun a => X i a - X j a)

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_single (X : Config 2 7) (hf : CollisionFree X)
    (i j k : Fin 7) (ne : i ≠ k)
    (hm : sqDist X i j ≤ sqDist X i k) (hn : sqDist X i j ≤ sqDist X j k)
    (hu : 194/100 ≤ (sqDist X i j)⁻¹^3) (hp : 7/10 ≤ sqDist X i j) :
    let q := sqDist X i k;
    let v := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_profile q - _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_force X i j k / 6;
    -((sqDist X i j)⁻¹^3) ≤ v ∧
      (sqDist X j k ≤ 21/10 → -4/3 ≤ v) ∧ (21/10 ≤ q → -73/100 ≤ v) := by
  let q := sqDist X i k
  let z := coordDot (fun a => X i a - X k a) (fun a => X i a - X j a)
  have pq : 0 < q := hf i k ne
  have m : 2*z = q + sqDist X i j - sqDist X j k := by
    simp only [q,z,sqDist,coordDot,Fin.sum_univ_two]
    ring
  have l : -q ≤ z := by
    simp only [q,z,sqDist,coordDot,Fin.sum_univ_two] at hm ⊢
    linarith [sq_nonneg (2*X i 0-X k 0-X j 0),sq_nonneg (2*X i 1-X k 1-X j 1)]
  have t := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_clip hu (show 0 ≤ q⁻¹^3 by positivity)
    (pow_le_pow_left₀ (by positivity) (inv_anti₀ (show 0 < sqDist X i j by linarith) hm) 3)
    (show -1 ≤ z/q by rw [le_div_iff₀ pq]; linarith)
    (show z/q ≤ 1/2 by rw [div_le_iff₀ pq]; linarith)
  have eq : _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_profile q - _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_force X i j k / 6 = _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_modified (q⁻¹^3) (z/q) := by
    change 2*(q⁻¹^3)^2-3*q⁻¹^3 - (12*q⁻¹^4-12*q⁻¹^7)*z/6 = _
    unfold _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_modified
    field_simp
    ring
  dsimp only
  rw [show _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_profile (sqDist X i k) - _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_force X i j k / 6 = _ from eq]
  refine ⟨t.1,fun a => t.2.1 ?_,fun a => t.2.2 ?_⟩
  · rw [le_div_iff₀ pq]
    change sqDist X i j ≤ q at hm
    linarith
  · rw [inv_pow, ← one_div,div_le_iff₀ (pow_pos pq 3)]
    exact (show 1 ≤ 1/8*((21/10:ℝ)^3) by norm_num).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) a 3) (by norm_num))

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_axial (X : Config 2 7) (hf : CollisionFree X)
    (hs : Stationary (ljEnergy 2 7) X) (i j : Fin 7) (hne : i ≠ j) :
    let u := (sqDist X i j)⁻¹^3
    ∑ k ∈ (Finset.univ.erase i).erase j, _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_force X i j k = 12*(u^2-u) := by
  rw [← show 12*((sqDist X i j)⁻¹^7-(sqDist X i j)⁻¹^4)*sqDist X i j =
      ∑ k ∈ (Finset.univ.erase i).erase j, _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_force X i j k from
      lj2d_stationary_axial_force_balance X hf hs i j hne]
  dsimp only
  field_simp [(hf i j hne).ne']

set_option maxHeartbeats 4000000 in
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_closest (X : Config 2 7) (h : GlobalMinimizer (ljEnergy 2 7) X)
    (hm : ∀ i j, i ≠ j → sqDist X 0 1 ≤ sqDist X i j) :
    (2237/2500:ℝ)^2 ≤ sqDist X 0 1 := by
  by_contra! bad
  have hs := lj7_global_minimizer_stationary X h
  have hu : 194/100 ≤ (sqDist X 0 1)⁻¹^3 := by
    rw [inv_pow, ← one_div,le_div_iff₀ (pow_pos (h.1 0 1 (by decide)) 3)]
    linarith [pow_le_pow_left₀ (h.1 0 1 (by decide)).le bad.le 3]
  have a := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_axial X h.1 hs 0 1 (by decide)
  have b := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_axial X h.1 hs 1 0 (by decide)
  have hp : 7/10 ≤ sqDist X 0 1 := by
    linarith [(lj7_sublevel_bounds X h.1 (lj7_minimum_upper X h) 0 1 (by decide)).1]
  have t (k : Fin 7) (hk : 0 ≠ k) (hl : 1 ≠ k) :
      -((sqDist X 0 1)⁻¹^3)-73/100 ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_profile (sqDist X 0 k) - _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_force X 0 1 k/6 +
        (_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_profile (sqDist X 1 k) - _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_force X 1 0 k/6) := by
    have l := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_single X h.1 0 1 k hk (hm 0 k hk) (hm 1 k hl) hu hp
    have r := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_single X h.1 1 0 k hl (by rw [sym X 0 1]; exact hm 1 k hl)
      (by rw [sym X 0 1]; exact hm 0 k hk) (by rw [sym X 0 1]; exact hu)
      (by rw [sym X 0 1]; exact hp)
    rw [sym X 0 1] at r
    rcases le_total (21/10) (sqDist X 0 k) with p|p
    · linarith only [l.2.2 p,r.1]
    rcases le_total (21/10) (sqDist X 1 k) with q|q
    · linarith only [r.2.2 q,l.1]
    linarith only [hu,l.2.1 q,r.2.1 p]
  rw [sym X 0 1] at b
  rw [show ((Finset.univ.erase (0:Fin 7)).erase 1) = {2,3,4,5,6} by decide] at a
  rw [show ((Finset.univ.erase (1:Fin 7)).erase 0) = {2,3,4,5,6} by decide] at b
  have e : (∑ p ∈ unorderedPairs 7, _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_profile (sqDist X p.1 p.2)) ≤
      U7 := by
    refine le_trans (le_of_eq ?_) (lj7_minimum_upper X h)
    unfold ljEnergy
    conv => rhs; rw [← add_zero (∑ p ∈ unorderedPairs 7, ljPair (sqDist X p.1 p.2)),
      ← lj2d_stationary_virial_zero X h.1 hs, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    unfold _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_profile ljPair
    ring
  norm_num [pairs7,-inv_pow] at e a b
  rw [show _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_profile (sqDist X 0 1) = 2*((sqDist X 0 1)⁻¹^3)^2-3*(sqDist X 0 1)⁻¹^3 from rfl] at e
  linarith only [a,b,e,hu,sq_nonneg ((sqDist X 0 1)⁻¹^3-194/100),
    t 2 (by decide) (by decide),t 3 (by decide) (by decide),
    t 4 (by decide) (by decide),t 5 (by decide) (by decide),
    t 6 (by decide) (by decide),_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_background X h.1]

theorem lj7_global_minimizer_bounds (X : Config 2 7) (h : GlobalMinimizer (ljEnergy 2 7) X)
    (i j : Fin 7) (hne : i ≠ j) :
    (2237/2500:ℝ)^2 ≤ sqDist X i j ∧ sqDist X i j ≤ 9 := by
  refine ⟨?_,by linarith [(lj7_sublevel_bounds X h.1 (lj7_minimum_upper X h) i j hne).2]⟩
  let f (σ : Perm) := sqDist X (σ 0) (σ 1)
  obtain ⟨σ,_,hs⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have m (a b : Fin 7) (hab : a ≠ b) : f σ ≤ sqDist X a b := by
    obtain ⟨τ,u,v⟩ := relabel a b hab
    simpa only [f,u,v] using hs τ (Finset.mem_univ τ)
  have hy : GlobalMinimizer (ljEnergy 2 7) (X ∘ σ) :=
    ⟨fun _ _ hab => h.1 _ _ (σ.injective.ne hab), fun Z hz =>
      (invariant X σ ljPair (by norm_num [ljPair])).trans_le (h.2 Z hz)⟩
  exact (_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Separation_closest _ hy (fun _ _ hab => m _ _ (σ.injective.ne hab))).trans (m i j hne)

end
end MorseAnd2DLJ
