module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Core

@[expose] public section
set_option warningAsError false

/-! A rational checker for axial-force rows of the shifted LJ potential.
The sign change of the virial at one selects the applicable projection bound.
The quadratic test uses its two endpoints and, for a convex row, its vertex. -/

open LJ8SoundnessKernel
namespace Pure3DLJ8
noncomputable section

def quadCheck (A B l h g : ℚ) : Bool :=
  decide (g ≤ A*l^2-B*l ∧ g ≤ A*h^2-B*h ∧
    (A ≤ 0 ∨ B ≤ 2*A*l ∨ 2*A*h ≤ B ∨ 4*A*g ≤ -B^2))

theorem quad_real {A B l h g u : ℝ} (hl : l ≤ u) (hh : u ≤ h)
    (ok : g ≤ A*l^2-B*l ∧ g ≤ A*h^2-B*h ∧
    (A ≤ 0 ∨ B ≤ 2*A*l ∨ 2*A*h ≤ B ∨ 4*A*g ≤ -B^2)) : g ≤ A*u^2-B*u := by
  obtain ⟨a,b,c⟩ := ok
  by_cases hs : A ≤ 0
  · rcases le_total B (A*(l+u)) with h1|h1
    · linarith only [a,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h1)]
    have h2 : A*(h+u) ≤ B :=
      (mul_le_mul_of_nonpos_left (add_le_add_left (hl.trans hh) u) hs).trans h1
    linarith only [b,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr h2)]
  have hA := lt_of_not_ge hs
  rcases c with c|c|c|c
  · contradiction
  · have h1 : B ≤ A*(l+u) := by linarith only [c,mul_le_mul_of_nonneg_left hl hA.le]
    linarith only [a,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h1)]
  · have h1 : A*(h+u) ≤ B := by linarith only [c,mul_le_mul_of_nonneg_left hh hA.le]
    linarith only [b,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr h1)]
  · apply le_of_mul_le_mul_left _ (show 0 < 4*A by positivity)
    linarith only [c,sq_nonneg (2*A*u-B)]

theorem quadCheck_sound {A B l h g : ℚ} {u : ℝ} (hl : (l:ℝ) ≤ u) (hh : u ≤ h)
    (ok : quadCheck A B l h g = true) : (g:ℝ) ≤ (A:ℝ)*u^2-(B:ℝ)*u := by
  rw [quadCheck, decide_eq_true_eq] at ok
  apply quad_real hl hh
  exact_mod_cast ok

def rowCheck (l h p w g : ℚ) : Bool :=
  decide (0 < l ∧ 0 ≤ w ∧ (h ≤ 1 ∨ (1 ≤ l ∧ p = 1/2))) &&
    quadCheck (3+w*p) (4+w*p) (h⁻¹^3) (l⁻¹^3) g

theorem inv_cube {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : b⁻¹^3 ≤ a⁻¹^3 :=
  pow_le_pow_left₀ (by have := ha.trans_le hab; positivity) (inv_anti₀ ha hab) 3

theorem rowCheck_sound {l h p w g : ℚ} {a d b : ℝ} (lo : (l:ℝ) ≤ a) (hi : a ≤ h)
    (pr : (p:ℝ)*a ≤ proj d a b ∨ 1 ≤ (l:ℝ)) (db : d ≤ b)
    (ok : rowCheck l h p w g = true) : (g:ℝ) ≤ bond 2 w d a b := by
  simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hl,hw,hc⟩,test⟩ := ok
  have lp : (0:ℝ) < l := by exact_mod_cast hl
  have ap := lp.trans_le lo
  have t := quadCheck_sound (u := a⁻¹^3)
    (by push_cast; exact inv_cube ap hi) (by push_cast; exact inv_cube lp lo) test
  push_cast at t
  have wp : (0:ℝ) ≤ w := by exact_mod_cast hw
  have hp : 0 ≤ (proj d a b/a - (p:ℝ))*vir a := by
    rcases le_total 1 a with ha|ha
    · have hu : a⁻¹^3 ≤ 1 := by simpa using inv_cube zero_lt_one ha
      have hv : vir a ≤ 0 := by
        unfold vir
        linarith only [mul_nonneg (show 0 ≤ a⁻¹^3 by positivity) (sub_nonneg.mpr hu)]
      rcases hc with hc|hc
      · have he : a = 1 := le_antisymm (hi.trans (by exact_mod_cast hc)) ha
        simp [he,vir]
      · apply mul_nonneg_of_nonpos_of_nonpos _ hv
        apply sub_nonpos.mpr
        rw [div_le_iff₀ ap,hc.2]
        push_cast
        unfold proj
        linarith
    · have hu : 1 ≤ a⁻¹^3 := by simpa using inv_cube ap ha
      have hv : 0 ≤ vir a := by
        unfold vir
        linarith only [mul_nonneg (show 0 ≤ a⁻¹^3 by positivity) (sub_nonneg.mpr hu)]
      rcases pr with pr|pr
      · exact mul_nonneg (sub_nonneg.mpr ((le_div_iff₀ ap).mpr pr)) hv
      have he : a = 1 := le_antisymm ha (pr.trans lo)
      simp [he,vir]
  have hmul := mul_nonneg wp hp
  unfold bond shift force
  unfold vir at hmul ⊢
  linarith only [t,hmul]

structure Triangle (d a b : ℝ) : Prop where
  pos : 0 < d
  da : d ≤ a
  db : d ≤ b
  ab : b ≤ 2*a+2*d
  ba : a ≤ 2*b+2*d
  capA : a ≤ 7
  capB : b ≤ 7

theorem Triangle.swap {d a b : ℝ} (t : Triangle d a b) : Triangle d b a :=
  ⟨t.pos,t.db,t.da,t.ba,t.ab,t.capB,t.capA⟩

theorem Triangle.projection {d a b : ℝ} (t : Triangle d a b) :
    -a ≤ proj d a b ∧ proj d a b ≤ a/2 := by
  unfold proj
  constructor <;> linarith [t.ab,t.da,t.db]

theorem Triangle.of_axis (X : Config 8) (hf : CollisionFree X) (he : ljEnergy X ≤ U8)
    (hm : ∀ i j, i ≠ j → axis X ≤ sqDist X i j) (k : Fin 6) :
    Triangle (axis X) (leftQ X k) (rightQ X k) := by
  have cap (i j) : sqDist X i j ≤ 7 := (lj8_sublevel_diameter_bound X hf he i j).le.trans
    (by norm_num)
  have q (i j k : Fin 8) : sqDist X j k ≤ 2*sqDist X i k + 2*sqDist X i j := by
    simp only [sqDist,Fin.sum_univ_three]
    linarith only [sq_nonneg (2*X i 0-X j 0-X k 0),sq_nonneg (2*X i 1-X j 1-X k 1),
      sq_nonneg (2*X i 2-X j 2-X k 2)]
  refine ⟨hf _ _ (by decide),hm 0 (other k) (by decide +revert),hm 1 (other k) (by decide +revert),
    q 0 1 (other k), ?_, cap _ _,cap _ _⟩
  simpa only [axis,leftQ,rightQ,Pure3DSubclusters.sq_symm X 1 0] using q 1 0 (other k)

end
end Pure3DLJ8
