import Conjectures.RefinedBMV.Phase7AsymptoticAndD3M5.Spectral

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase7
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section

abbrev Three := Matrix (Fin 3) (Fin 3) ℂ
variable {B C : Three}

def reTriple (B : Three) : ℝ := (B 0 1 * B 1 2 * B 2 0).re

/-- Fix the diagonal and moduli, allowing the phases to vary. -/
def sameData (B C : Three) : Prop :=
  (∀ i, (C i i).re = (B i i).re) ∧ ∀ i j, ‖C i j‖ = ‖B i j‖

theorem sameData.refl (B : Three) : sameData B B := ⟨fun _ => rfl, fun _ _ => rfl⟩

private def affine (B : Three) (f : Three → ℂ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ C : Three, C.IsHermitian → sameData B C →
    (f C).re = a + b * reTriple C

private theorem affine.congr {f g : Three → ℂ} (h : affine B f) (e : ∀ C, f C = g C) :
    affine B g := funext e ▸ h

private theorem affine.factor {f g : Three → ℂ} (h : affine B f)
    {s : ℝ} (hs : 0 ≤ s) (he : ∀ C : Three, C.IsHermitian → sameData B C → g C = s * f C) :
    affine B g := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  refine ⟨s*a, s*b, mul_nonneg hs ha, mul_nonneg hs hb, fun C hc hd => ?_⟩
  rw [he C hc hd, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    h C hc hd]
  ring

theorem diag_real (hB : B.IsHermitian) (i : Fin 3) : B i i = ((B i i).re : ℂ) := by
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp (hB.apply i i))

private theorem affine.loop {f : Three → ℂ} (h : affine B f) (hB : B.PosSemidef) (i : Fin 3) :
    affine B (fun C => C i i * f C) := by
  apply h.factor (Complex.nonneg_iff.mp (hB.diag_nonneg (i := i))).1
  intro C hc hd
  rw [← hd.1 i, ← diag_real hc]

private theorem affine.pair {f : Three → ℂ} (h : affine B f) (i j : Fin 3) :
    affine B (fun C => C i j * C j i * f C) := by
  apply h.factor (sq_nonneg ‖B i j‖)
  intro C hc hd
  rw [pair_norm C hc, hd.2]

private theorem cycle_two (B : Three) (i j : Fin 3) : affine B (fun C => C i j * C j i) := by
  refine ⟨‖B i j‖ ^ 2, 0, sq_nonneg _, le_rfl, fun C hc hd => ?_⟩
  simp only [pair_norm C hc, hd.2, Complex.ofReal_re, zero_mul, add_zero]

private theorem triangle (hB : B.IsHermitian) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (B i j * B j k * B k i).re = reTriple B := by
  have hrev : (B 0 2 * B 2 1 * B 1 0).re = reTriple B := by
    rw [← hB.apply 0 2, ← hB.apply 2 1, ← hB.apply 1 0, Complex.star_def,
      ← map_mul, ← map_mul, Complex.conj_re, reTriple]
    congr 1
    ring
  have he : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
      (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
      (i = 2 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 2) := by omega
  rcases he with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · rfl
  · unfold reTriple; congr 1; ring
  · unfold reTriple; congr 1; ring
  · exact hrev
  · rw [← hrev]; congr 1; ring
  · rw [← hrev]; congr 1; ring

private theorem cycle_three (hB : B.PosSemidef) (i j k : Fin 3) :
    affine B (fun C => C i j * C j k * C k i) := by
  by_cases hij : i = j
  · subst j; exact ((cycle_two B i k).loop hB i).congr fun _ => by ring
  by_cases hik : i = k
  · subst k; exact ((cycle_two B i j).loop hB i).congr fun _ => by ring
  by_cases hjk : j = k
  · subst k; exact ((cycle_two B i j).loop hB j).congr fun _ => by ring
  refine ⟨0, 1, le_rfl, zero_le_one, fun C hc _ => ?_⟩
  simpa using triangle hc i j k hij hik hjk

private theorem repeat_four (i j k l : Fin 3) :
    i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l := by omega

private theorem cycle_four (hB : B.PosSemidef) (i j k l : Fin 3) :
    affine B (fun C => C i j * C j k * C k l * C l i) := by
  rcases repeat_four i j k l with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ((cycle_three hB i k l).loop hB i).congr fun _ => by ring
  · exact ((cycle_two B i l).pair i j).congr fun _ => by ring
  · exact ((cycle_three hB i j k).loop hB i).congr fun _ => by ring
  · exact ((cycle_three hB i j l).loop hB j).congr fun _ => by ring
  · exact ((cycle_two B i j).pair j k).congr fun _ => by ring
  · exact ((cycle_three hB i j k).loop hB k).congr fun _ => by ring

private theorem cycle_five (hB : B.PosSemidef) (i j k l t : Fin 3) :
    affine B (fun C => C i j * C j k * C k l * C l t * C t i) := by
  rcases repeat_four i j k l with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ((cycle_four hB i k l t).loop hB i).congr fun _ => by ring
  · exact ((cycle_three hB i l t).pair i j).congr fun _ => by ring
  · exact ((cycle_three hB i j k).pair i t).congr fun _ => by ring
  · exact ((cycle_four hB i j l t).loop hB j).congr fun _ => by ring
  · exact ((cycle_three hB i j t).pair j k).congr fun _ => by ring
  · exact ((cycle_four hB i j k t).loop hB k).congr fun _ => by ring

theorem path_five_affine (hB : B.PosSemidef) (p : Fin 5 → Fin 3) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ C : Three, C.IsHermitian → sameData B C →
      (pathWeight C p).re = a + b * reTriple C := by
  apply affine.congr (cycle_five hB (p 0) (p 1) (p 2) (p 3) (p 4))
  intro C
  rw [pathWeight, Fin.prod_univ_five]
  rfl

end
end RefinedBMV.Phase7
