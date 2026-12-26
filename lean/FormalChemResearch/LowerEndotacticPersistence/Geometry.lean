module

public import FormalChemResearch.LowerEndotacticPersistence.Comparison

@[expose] public section
noncomputable section
namespace LowerEndotacticPersistence
open Set Filter Topology LowerEndotacticPersistence.Affine
variable {n : ℕ} {R : Type*} [Fintype R]

theorem isOrdinaryEndotactic_iff_witness (N : Network (Fin n) R) :
    N.IsOrdinaryEndotactic ↔ ∀ r e, r ⬝ᵥ N.change e < 0 →
      ∃ j, 0 < r ⬝ᵥ N.change j ∧ r ⬝ᵥ N.src j < r ⬝ᵥ N.src e := by
  simp only [Network.IsOrdinaryEndotactic,Network.isDirEndotactic_iff_witness]

theorem directional_signs (N P : Network (Fin n) R) (r s : Vec n)
    (hn : ∀ e, r ⬝ᵥ N.change e < 0 ↔ s ⬝ᵥ P.change e < 0)
    (hp : ∀ e, 0 < r ⬝ᵥ N.change e ↔ 0 < s ⬝ᵥ P.change e)
    (hs : ∀ e j, r ⬝ᵥ N.src e < r ⬝ᵥ N.src j ↔ s ⬝ᵥ P.src e < s ⬝ᵥ P.src j) :
    N.directional r ↔ P.directional s := by
  simp only [Network.isDirEndotactic_iff_witness,hn,hp,hs]

theorem directional_shift_scale (N : Network (Fin n) R) (r v : Vec n) {c : ℝ} (hc : 0 < c) :
    N.directional r ↔
      (Network.mk (fun e => N.src e + v) (fun e => N.dst e + v)).directional (c • r) := by
  apply directional_signs
  · intro e
    simp [Network.change,smul_dotProduct,mul_lt_mul_iff_right₀ hc]
  · intro e
    simp [Network.change,smul_dotProduct,mul_lt_mul_iff_right₀ hc]
  · intro e j
    simp [smul_dotProduct,dotProduct_add,mul_lt_mul_iff_right₀ hc]

theorem exists_one_sided_certificate (E : Vec n → ℝ) (he : ∀ r, 0 < E r) :
    ∃ A : Finset (Plane n), A.Nonempty ∧ (∀ L ∈ A, ∀ i, L.r i ∈ Icc 0 1) ∧
      ∃ h₀ > (0:ℝ), ∀ h ∈ Ioo 0 h₀, ∀ p : Vec n, (∀ i, p i ∈ Icc 0 1) → Good E A h p := by
  obtain ⟨F⟩ := exists_family n E he 0 le_rfl zero_le_one
  obtain ⟨Z,hz,_⟩ := F.zero
  obtain ⟨h₀,hp,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp F.valid
  exact ⟨F.A,⟨Z,hz⟩,F.bounds,h₀,hp,fun _ hh p h =>
    (hs hh).2.2 p fun i => ⟨F.lt.trans_le (h i).1,(h i).2⟩⟩

theorem initial_active {A : Finset (Plane n)} {h H : ℝ} (hh : 0 < h) (h1 : h < 1)
    (x : Vec n) (hx : ∀ i, x i ∈ Ioc (h^H) (1/2)) (L : Plane n)
    (act : Active A h (fun i => Real.logb h (x i)) L)
    (gap : ∀ K ∈ A, ∀ i, K.r i ≠ 0 → H ≤ |K.r i|/2)
    (control : ∀ K ∈ A, Active A h (fun i => Real.logb h (x i)) K →
      ∀ i, K.r i ≠ 0 → |K.r i|/2 < |Real.logb h (x i)|) (hl : L ∈ A) :
    (∀ i, Real.logb h (x i) ∈ Ioo 0 H) ∧ L.r = 0 := by
  have coord (i) : Real.logb h (x i) ∈ Ioo 0 H := by
    have hp := (Real.rpow_pos_of_pos hh H).trans (hx i).1
    exact ⟨Real.logb_pos_of_base_lt_one hh h1 hp ((hx i).2.trans_lt (by norm_num)),
      (Real.logb_lt_iff_lt_rpow_of_base_lt_one hh h1 hp).mpr (hx i).1⟩
  refine ⟨coord,?_⟩
  ext i
  by_contra ne
  have cmp := (gap L hl i ne).trans_lt (control L hl act i ne)
  rw [abs_of_pos (coord i).1] at cmp
  exact (coord i).2.not_ge cmp.le

theorem boundary_inactive {A : Finset (Plane n)} {h : ℝ} {E : Vec n → ℝ}
    {p : Vec n} {i} (hp : |p i| = 1) (good : Good E A h p) (he : E 0 ≤ 1/2)
    {L} (hl : L ∈ A) (hz : L.r = 0) : ¬ Active A h p L := by
  intro ha
  have cmp := good L hl ha i
  rw [hz,Pi.zero_apply,sub_zero,hp] at cmp
  linarith

end LowerEndotacticPersistence
