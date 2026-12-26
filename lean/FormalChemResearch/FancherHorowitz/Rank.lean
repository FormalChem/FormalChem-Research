module

public import FormalChemResearch.FancherHorowitz.Sparse
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Matrix Chemlib.Foundations.MatrixTree
open scoped Classical

variable {V E : Type} (G : Graph V E) [Fintype E]

private def extend {α : Type} (s : Finset α) (x : s → ℝ) (i : α) :=
  if h : i ∈ s then x ⟨i,h⟩ else 0

private theorem centered_extend (A : Finset V) (a : V) (b : V → ℝ)
    (i : V) (hi : i ∈ A) :
    extend (A.erase a) (fun j => b j.val - b a) i = b i - b a := by
  by_cases h : i = a
  · simp [extend, h]
  simp [extend, h, hi]

/-- Both constraint systems lose one coordinate. The second omission uses
the first system tested at v, rather than a separate rank assumption. -/
theorem local_support {v : V → ℝ} {q : E → ℝ} (hi : Independent G v q)
    (s : Finset E) (hs : s ⊆ support q) (A B : Finset V) (ha : A.Nonempty)
    (hb : B.Nonempty) (hc : ∀ e ∈ s, G.tail e ∈ A ∧ G.head e ∈ A ∧ G.tail e ∈ B) :
    s.card + 2 ≤ A.card + B.card := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  let X := (A.erase a → ℝ) × (B.erase b → ℝ)
  let f (y : X) (e : E) := dropAcross G (extend (A.erase a) y.1) e +
    dropAcross G v e * extend (B.erase b) y.2 (G.tail e)
  let L : (s → ℝ) →ₗ[ℝ] Module.Dual ℝ X := {
    toFun := fun x => {
      toFun := fun y => extend s x ⬝ᵥ f y
      map_add' := by
        intro y z
        rw [dotProduct, dotProduct, dotProduct, ← sum_add_distrib]
        apply sum_congr rfl
        intro e _
        simp [f, dropAcross, extend, X]
        split_ifs <;> ring
      map_smul' := by
        intro c y
        simp only [dotProduct, RingHom.id_apply, smul_eq_mul, mul_sum]
        apply sum_congr rfl
        intro e _
        simp [f, dropAcross, extend, X]
        split_ifs <;> ring }
    map_add' := by
      intro x y
      apply LinearMap.ext; intro z
      simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, dotProduct,
        ← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      simp [extend]
      split_ifs <;> ring
    map_smul' := by
      intro c x
      apply LinearMap.ext; intro y
      simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, dotProduct,
        RingHom.id_apply, smul_eq_mul, mul_sum]
      apply sum_congr rfl
      intro e _
      simp [extend]
      split_ifs <;> ring }
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    let z := extend s x
    have hz (y : X) : z ⬝ᵥ f y = 0 := DFunLike.congr_fun hx y
    have zero (e : E) (he : e ∉ s) : z e = 0 := by simp [z, extend, he]
    have div (u : V → ℝ) : z ⬝ᵥ dropAcross G u = 0 := by
      refine Eq.trans ?_ (hz (fun i => u i.val - u a, 0))
      apply sum_congr rfl
      intro e _
      by_cases he : e ∈ s
      · obtain ⟨h1, h2, _⟩ := hc e he
        simp only [f, dropAcross, centered_extend A a u _ h1, centered_extend A a u _ h2]
        simp [extend]
      simp [zero e he]
    have ob (u : V → ℝ) : obs G v z u = 0 := by
      have h := hz (0, fun i => u i.val - u b)
      calc
        _ = z ⬝ᵥ f (0, fun i => u i.val - u b) + u b * (z ⬝ᵥ dropAcross G v) := by
          simp only [obs, dotProduct, mul_sum, ← sum_add_distrib]
          apply sum_congr rfl
          intro e _
          by_cases he : e ∈ s
          · simp only [f, centered_extend B b u _ (hc e he).2.2]
            simp [dropAcross, extend]
            ring
          simp [zero e he]
        _ = 0 := by rw [h, div, mul_zero, add_zero]
    have he := hi z (fun e hn => zero e (fun h => hn (hs h))) ⟨div, ob⟩
    funext i
    simpa [z, extend, i.property] using congrFun he i.val
  have h := LinearMap.finrank_le_finrank_of_injective inj
  simp [X, Module.finrank_prod, card_erase_of_mem ha,
    card_erase_of_mem hb] at h
  have := card_pos.mpr (show A.Nonempty from ⟨a, ha⟩)
  have := card_pos.mpr (show B.Nonempty from ⟨b, hb⟩)
  omega

theorem sparse_reduction [Fintype V] [Nonempty V] (v : V → ℝ) (d q : E → ℝ)
    (hq : Circulation G q) :
    ∃ p, Circulation G p ∧ support p ⊆ support q ∧ Independent G v p ∧
      (support p).card ≤ 2 * Fintype.card V - 2 ∧
      (∀ b, obs G v p b = obs G v q b) ∧
      ∀ g, p ⬝ᵥ gap G v d g ≤ q ⬝ᵥ gap G v d g := by
  obtain ⟨p, hp, hs, hi, h⟩ := descent G v d q hq
  refine ⟨p, hp, hs, hi, ?_, h⟩
  have h' := local_support G hi (support p) (Subset.refl _) univ univ
    univ_nonempty univ_nonempty (by simp)
  rw [card_univ] at h'
  omega

end FormalChemResearch.FancherHorowitz
