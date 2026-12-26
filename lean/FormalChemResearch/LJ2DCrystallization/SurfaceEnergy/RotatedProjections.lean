module

public import FormalChemResearch.LJ2DCrystallization.SurfaceEnergy.Isoperimetry
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBochnerKernel

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset LJBochnerKernel

namespace LJStage5

/-- Rotation by 120 degrees in the basis of the triangular lattice. -/
def turn : Equiv.Perm Site where
  toFun d := (-d.1 - d.2, d.1)
  invFun d := (d.2, -d.1 - d.2)
  left_inv d := by ext <;> simp
  right_inv d := by ext <;> simp; omega

theorem turn_quad (d : Site) :
    a2QuadForm (turn d).1 (turn d).2 = a2QuadForm d.1 d.2 := by
  simp only [turn, Equiv.coe_fn_mk, a2QuadForm]
  ring

theorem a2Q_pos {d : Site} (hd : d ≠ 0) : 0 < a2QuadForm d.1 d.2 :=
  lt_of_le_of_ne (a2QuadForm_nonneg _ _) fun h => hd
    (Prod.ext ((a2QuadForm_eq_zero_iff _ _).mp h.symm).1
      ((a2QuadForm_eq_zero_iff _ _).mp h.symm).2)

/- A change of coordinates into an integer sublattice. The three steps
   become (0,-Q), (Q,0), (-Q,Q), with Q the norm squared in the unit lattice. -/
def frame (d p : Site) : Site :=
  (d.1 * p.2 - d.2 * p.1, (-d.1 - d.2) * p.2 - d.1 * p.1)

theorem frame_injective {d : Site} (hd : d ≠ 0) :
    Function.Injective (frame d) := by
  have hx (p : Site) : a2QuadForm d.1 d.2 * p.1 =
      (-d.1-d.2) * (frame d p).1 - d.1 * (frame d p).2 := by
    simp only [frame, a2QuadForm]
    ring
  have hy (p : Site) : a2QuadForm d.1 d.2 * p.2 =
      d.1 * (frame d p).1 - d.2 * (frame d p).2 := by
    simp only [frame, a2QuadForm]
    ring
  intro p q h
  apply Prod.ext <;> apply mul_left_cancel₀ (a2Q_pos hd).ne'
  · rw [hx, hx q, h]
  · rw [hy, hy q, h]

def threeExits (T : Finset Site) (d : Site) : ℕ :=
  (exits T d).card + (exits T (turn d)).card + (exits T (turn (turn d))).card

theorem threeExits_sq (T : Finset Site) {d : Site} (hd : d ≠ 0) :
    12 * T.card ≤ threeExits T d ^ 2 + 3 := by
  have hp := a2Q_pos hd
  unfold a2QuadForm at hp
  have h₁ := projection_le_exits T d (Prod.fst ∘ frame d) (fun p => -(frame d p).2)
    (by intro p; simp [frame]; ring)
    (by intro p; simp [frame]; linarith)
  have h₂ := projection_le_exits T (turn d) (Prod.snd ∘ frame d) (fun p => (frame d p).1)
    (by intro p; simp [turn, frame]; ring)
    (by intro p; simp [turn, frame]; linarith)
  have h₃ := projection_le_exits T (turn (turn d)) (diagonal ∘ frame d)
    (fun p => (frame d p).2)
    (by intro p; simp [turn, frame, diagonal]; ring)
    (by intro p; simp [turn, frame]; linarith)
  have h := a2_projection_bound (T.image (frame d))
  rw [card_image_of_injective _ (frame_injective hd), image_image, image_image, image_image] at h
  have hb := Nat.pow_le_pow_left (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃) 2
  refine le_trans ?_ (Nat.add_le_add_right hb 3)
  exact_mod_cast h

/-- Integer rounding up to six sites. The limiting case of this estimate is N = 7. -/
theorem threeExits_pure (T : Finset Site) (hT : 2 ≤ T.card) {d : Site} (hd : d ≠ 0) :
    81 * T.card ≤ 7 * threeExits T d ^ 2 := by
  have h := threeExits_sq T hd
  by_cases hn : 7 ≤ T.card
  · omega
  by_cases hx : 9 ≤ threeExits T d
  · have := Nat.pow_le_pow_left hx 2
    omega
  generalize threeExits T d = k at *
  interval_cases k <;> norm_num at * <;> omega

end LJStage5
