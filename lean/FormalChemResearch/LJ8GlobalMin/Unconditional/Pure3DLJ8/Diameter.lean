module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.UnconditionalSubclusters

@[expose] public section
set_option warningAsError false

/-! A two-centre lower bound and the diameter of the entire LJ8 sublevel set.
Only the six-point lower bound is needed for this exclusion. -/

open LJ8SoundnessKernel LJ8UpperAndSeparation Pure3DSubclusters
namespace Pure3DLJ8
noncomputable section

abbrev U8 : ℝ := -1982148919215 / 100000000000
abbrev D8 : ℝ := 24827 / 10000

theorem relabel (a b : Fin 8) (hij : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 8), σ 0 = a ∧ σ 1 = b := by
  let τ := Equiv.swap (0 : Fin 8) a
  refine ⟨(Equiv.swap 1 (τ b)).trans τ, ?_, ?_⟩
  · have hn : 0 ≠ τ b := by
      intro ht
      have := congrArg τ ht
      simp [τ] at this
      exact hij this
    simp [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 8) ≠ 1) hn, τ]
  · simp [τ]

def pairSum {n : ℕ} (f : ℝ → ℝ) (X : Config n) :=
  ∑ p ∈ unorderedPairs n, f (sqDist X p.1 p.2)

theorem pairSum_succ {n : ℕ} (f : ℝ → ℝ) (X : Config (n+1)) :
    pairSum f X = (∑ i : Fin n, f (sqDist X 0 i.succ)) + pairSum f (X ∘ Fin.succ) := by
  simp only [pairSum, unorderedPairs, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp
  · apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_succ]
    simp only [Fin.not_lt_zero, ↓reduceIte, zero_add, Fin.succ_lt_succ_iff]
    rfl

theorem pairSum_eight (f : ℝ → ℝ) (X : Config 8) :
    pairSum f X = f (sqDist X 0 1) +
      (∑ k : Fin 6, (f (sqDist X 0 k.succ.succ) + f (sqDist X 1 k.succ.succ))) +
      pairSum f (fun k : Fin 6 => X k.succ.succ) := by
  rw [pairSum_succ, pairSum_succ, Fin.sum_univ_succ, Finset.sum_add_distrib]
  simp only [add_assoc]
  rfl

def radial (x : ℚ) : ℚ := (x^2)⁻¹ ^ 6 - 2 * (x^2)⁻¹ ^ 3

def checkField (a : ℚ) : List ℚ → Bool
  | [] => decide (1 ≤ a ∧ -118348/100000 ≤ radial a + radial a)
  | b :: bs =>
    decide (1 ≤ a ∧ 1 ≤ 24827/10000-b ∧
      -118348/100000 ≤ radial a + radial (24827/10000-b)) && checkField b bs

theorem radial_le {a : ℚ} {x : ℝ} (ha : 1 ≤ a) (h : (a : ℝ) ≤ x) :
    (radial a : ℝ) ≤ ljPair (x^2) := by
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (1:ℝ) ≤ (a:ℝ)^2 := one_le_pow₀ h1
  have h3 := pow_le_pow_left₀ (zero_le_one.trans h1) h 2
  unfold radial
  push_cast
  exact ljPair_strictMonoOn.monotoneOn h2 (h2.trans h3) h3

theorem checkField_sound (bs : List ℚ) (a : ℚ) (h : checkField a bs = true)
    (x y : ℝ) (ha : (a:ℝ) ≤ x) (hxy : x ≤ y) (hd : D8 ≤ x+y) :
    -118348/100000 ≤ ljPair (x^2) + ljPair (y^2) := by
  induction bs generalizing a with
  | nil =>
    simp only [checkField, decide_eq_true_eq] at h
    refine le_trans ?_ (add_le_add (radial_le h.1 ha) (radial_le h.1 (ha.trans hxy)))
    exact_mod_cast h.2
  | cons b bs ih =>
    simp only [checkField, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases le_total (b:ℝ) x with hb|hb
    · exact ih b h.2 hb
    have hy : ((24827/10000-b : ℚ):ℝ) ≤ y := by
      push_cast
      unfold D8 at hd
      linarith
    refine le_trans ?_ (add_le_add (radial_le h.1.1 ha) (radial_le h.1.2.1 hy))
    exact_mod_cast h.1.2.2

-- Endpoints in millionths. At the last endpoint both radii are bounded below.
def grid : List ℚ :=
  ([1005865,1007539,1008593,1009377,1010019,1010581,1011098,1011596,
    1012093,1012608,1013160,1013773,1014477,1015317,1016361,1017721,
    1019590,1022329,1026665,1034205,1048812,1079998,1146284,1241350] : List ℚ).map
    (· / 1000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem grid_ok : checkField 1 grid = true := by decide +kernel

theorem two_center_bound (x y : ℝ) (hd : D8 ≤ x+y) :
    -118348/100000 ≤ ljPair (x^2) + ljPair (y^2) := by
  wlog hxy : x ≤ y generalizing x y
  · rw [add_comm]; exact this y x (by linarith) (by linarith)
  have ht : ljPair ((max 1 x)^2) ≤ ljPair (x^2) := by
    rcases le_total 1 x with h|h
    · rw [max_eq_right h]
    rw [max_eq_left h]
    rw [show ljPair ((1:ℝ)^2) = -1 by norm_num [ljPair]]
    exact ljPair_ge_neg_one _
  apply le_trans _ (add_le_add_left ht _)
  apply checkField_sound grid 1 grid_ok
  · simp
  · exact max_le (by unfold D8 at hd; linarith) hxy
  · exact hd.trans (add_le_add_left (le_max_right _ _) _)

theorem dist_sq {n : ℕ} (X : Config n) (i j : Fin n) :
    dist (point X i) (point X j) ^ 2 = sqDist X i j := by
  have hh : dist (point X i) (point X j) = Real.sqrt (sqDist X i j) := by
    simp only [point,EuclideanSpace.dist_eq,Real.dist_eq,sq_abs]; rfl
  rw [hh, Real.sq_sqrt (by unfold sqDist; positivity)]

theorem diameter01 (X : Config 8) (hf : CollisionFree X) (he : ljEnergy X ≤ U8) :
    sqDist X 0 1 < D8^2 := by
  by_contra! h
  have hd : D8 ≤ dist (point X 0) (point X 1) := by
    rw [← dist_sq] at h
    exact le_of_sq_le_sq h dist_nonneg
  have hs (i : Fin 8) : -118348/100000 ≤ ljPair (sqDist X 0 i) + ljPair (sqDist X 1 i) := by
    rw [← dist_sq, ← dist_sq X 1]
    exact two_center_bound _ _ (hd.trans (dist_triangle_right _ _ _))
  have hs6 := Finset.sum_le_sum (s := Finset.univ)
    (fun k (_ : k ∈ (Finset.univ : Finset (Fin 6))) => hs k.succ.succ)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs6
  have hv := UnconditionalSubclusters.lj3d_n6_energy_lower_bound (fun k => X k.succ.succ)
    (fun i j ne => hf _ _ ((Fin.succ_injective _).ne ((Fin.succ_injective _).ne ne)))
  have h1 : 1 ≤ D8^2 := by norm_num [D8]
  have hm := ljPair_strictMonoOn.monotoneOn h1 (h1.trans h) h
  have hu : -(854:ℝ)/100000 ≤ ljPair (D8^2) := by norm_num [D8,ljPair]
  change pairSum ljPair X ≤ U8 at he
  rw [pairSum_eight] at he
  change -3267/257 ≤ pairSum ljPair (fun k : Fin 6 => X k.succ.succ) at hv
  norm_num [U8] at hs6 he
  have ht := (add_le_add (add_le_add (hu.trans hm) hs6) hv).trans he
  norm_num at ht

theorem lj8_sublevel_diameter_bound (X : Config 8) (hf : CollisionFree X)
    (he : ljEnergy X ≤ U8) (i j : Fin 8) : sqDist X i j < (24827/10000 : ℝ)^2 := by
  by_cases hij : i = j
  · norm_num [sqDist,hij]
  obtain ⟨σ,ha,hb⟩ := relabel i j hij
  have h := diameter01 (X ∘ σ) (fun _ _ ne => hf _ _ (σ.injective.ne ne))
    ((Pure3DLJ6.energy_perm X σ).le.trans he)
  change sqDist X (σ 0) (σ 1) < D8^2 at h
  rwa [ha,hb] at h

end
end Pure3DLJ8
