module

public import FormalChemResearch.EnzymeCRNT.Lifting

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Chemlib.Dynamics.LaSalle Matrix Set Filter Topology

variable {n : ℕ}

-- On the unit sphere the slow form need only be positive on the kernel of the
-- fast form. Compactness controls all other directions for large fast rates.
theorem positive_on_sphere {A B : (Fin n → ℝ) → ℝ}
    (ca : Continuous A) (cb : Continuous B)
    (hb : ∀ x, 0 ≤ B x) (ha : ∀ x, x ≠ 0 → B x = 0 → 0 < A x) :
    ∀ᶠ t : ℝ in atTop, ∀ x ∈ Metric.sphere (0 : Fin n → ℝ) 1, 0 < A x + t * B x := by
  let S := Metric.sphere (0 : Fin n → ℝ) 1
  let D := S ∩ {x | A x ≤ 0}
  have hd : IsCompact D := (isCompact_sphere _ _).inter_right
    (isClosed_le ca continuous_const)
  have hn (x) (hx : x ∈ S) : x ≠ 0 := by rintro rfl; simp [S] at hx
  have hpos (x) (hx : x ∈ D) : 0 < B x :=
    lt_of_le_of_ne (hb x) fun h => (ha x (hn x hx.1) h.symm).not_ge hx.2
  have hd' : ∀ᶠ t : ℝ in atTop, ∀ x ∈ D, 0 < A x + t * B x := by
    by_cases he : D.Nonempty
    · obtain ⟨z,_,hm⟩ := hd.exists_isMaxOn he
        (ca.neg.continuousOn.div cb.continuousOn
          (fun x hx => (hpos x hx).ne'))
      filter_upwards [eventually_gt_atTop (-A z / B z)] with t ht
      intro x hx
      have h := (div_lt_iff₀ (hpos x hx)).mp ((hm hx).trans_lt ht)
      change -A x < t * B x at h
      linarith
    · exact Eventually.of_forall fun _ x hx => (he ⟨x,hx⟩).elim
  filter_upwards [hd',eventually_ge_atTop 0] with t ht ht'
  intro y hy
  rcases le_or_gt (A y) 0 with e | e
  · exact ht y ⟨hy,e⟩
  · exact add_pos_of_pos_of_nonneg e (mul_nonneg ht' (hb y))

theorem eventually_positive_pencil (A B : Square n)
    (hb : ∀ x, 0 ≤ quadratic B x)
    (ha : ∀ x, x ≠ 0 → quadratic B x = 0 → 0 < quadratic A x) :
    ∀ᶠ t : ℝ in atTop, ∀ x, x ≠ 0 → 0 < quadratic A x + t * quadratic B x := by
  filter_upwards [positive_on_sphere (quadratic_continuous A) (quadratic_continuous B) hb ha]
    with t ht
  intro x hx
  let y := ‖x‖⁻¹ • x
  have h := ht y (by simp [y,norm_smul,hx])
  unfold y at h
  rw [quadratic_scale,quadratic_scale,mul_left_comm t,← mul_add] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

def symPart (A P : Square n) := Aᵀ * P + P * A

theorem singular_lifting (A B P : Square n) (hs : Pᵀ = P)
    (hv : ∃ v, 0 < quadratic P v)
    (hb : ∀ x, 0 ≤ quadratic (symPart B P) x)
    (ha : ∀ x, x ≠ 0 → quadratic (symPart B P) x = 0 → 0 < quadratic (symPart A P) x) :
    ∀ᶠ t : ℝ in atTop, Witness (A + t • B) P := by
  filter_upwards [eventually_positive_pencil _ _ hb ha] with t ht
  refine ⟨hs,quadratic_bound _ ?_,hv⟩
  intro x hx
  have he : symPart (A + t • B) P = symPart A P + t • symPart B P := by
    simp only [symPart, transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_add]
    abel
  change 0 < quadratic (symPart _ _) _
  rw [he]
  simpa only [quadratic, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    using ht x hx
