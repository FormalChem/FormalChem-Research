module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.AxialBounds

@[expose] public section
set_option warningAsError false

/-! Project the force at a third particle onto the oriented shortest axis. -/

open LJ8SoundnessKernel LJ8UpperAndSeparation Pure3DSubclusters Finset
namespace Pure3DLJ8
noncomputable section

def height (X : Config 8) (a b k : Fin 8) :=
  proj (sqDist X a b) (sqDist X a k) (sqDist X b k)

theorem difference (X : Config 8) (a b k j : Fin 8) :
    height X a b j - height X a b k =
      coordDot (fun r => X k r - X j r) (fun r => X a r - X b r) := by
  simp only [height,proj,sqDist,coordDot,Fin.sum_univ_three]
  ring

theorem upper_projection (X : Config 8) (a b k j : Fin 8) :
    height X a b j - height X a b k ≤ 2/5*sqDist X k j + 5/8*sqDist X a b := by
  rw [difference]
  simp only [sqDist,coordDot,Fin.sum_univ_three]
  linarith only [sq_nonneg (4*(X k 0-X j 0)-5*(X a 0-X b 0)),
    sq_nonneg (4*(X k 1-X j 1)-5*(X a 1-X b 1)),
    sq_nonneg (4*(X k 2-X j 2)-5*(X a 2-X b 2))]

def along (X : Config 8) (a b k j : Fin 8) :=
  (height X a b j - height X a b k) / sqDist X k j * vir (sqDist X k j)

theorem axial_zero {X : Config 8} (hs : Stationary X) (hf : CollisionFree X)
    (a b k : Fin 8) : ∑ j, along X a b k j = 0 := by
  let u := fun r => X a r - X b r
  let V : Config 8 := fun i => if i = k then u else 0
  have e (t : ℝ) : translateParticle X k u t = X + t • V := by
    ext i r
    by_cases hi : i = k <;> simp [translateParticle,V,hi]
  have hd : HasDerivAt (fun t => ljEnergy (translateParticle X k u t)) 0 0 := by
    simp_rw [e]; exact hs V
  have zero := (ljEnergy_hasDerivAt_translateParticle_zero X hf k u).unique hd
  have term (j : Fin 8) :
      (12 * (sqDist X k j)⁻¹ ^ 4 - 12 * (sqDist X k j)⁻¹ ^ 7) *
        coordDot (fun r => X k r - X j r) u = -12 * along X a b k j := by
    rw [along,difference]
    unfold u vir
    ring
  simp_rw [term, ← mul_sum] at zero
  rw [← sum_erase_add _ _ (mem_univ k), show along X a b k k = 0 by simp [along]]
  linarith only [zero]

theorem along_lower {X : Config 8} (hf : CollisionFree X) (a b : Fin 8)
    (hd : sqDist X a b ≤ (9013/10000)^2) (k : Fin 6)
    (he : ∀ j : Fin 6, height X a b (other k) ≤ height X a b (other j)) :
    -105/100 ≤ ∑ j : Fin 6, along X a b (other k) (other j) := by
  let f := fun j : Fin 6 => along X a b (other k) (other j)
  have ht : ∀ j ∈ univ.erase k, (-21/100:ℝ) ≤ f j := by
    intro j hj
    have hne := (ne_of_mem_erase hj).symm
    exact projected_lower (hf _ _ ((Fin.succ_injective _).ne ((Fin.succ_injective _).ne hne)))
      hd (sub_nonneg.mpr (he j)) (upper_projection X a b (other k) (other j))
  change -105/100 ≤ ∑ j, f j
  rw [← sum_erase_add _ _ (mem_univ k), show f k = 0 by simp [f,along],add_zero]
  have h := sum_le_sum ht
  rw [sum_const,card_erase_of_mem (mem_univ k),card_univ,Fintype.card_fin] at h
  exact le_trans (by norm_num) h

theorem contact_force {X : Config 8} (hs : Stationary X) (hf : CollisionFree X)
    (a b : Fin 8) (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))
    (hd : sqDist X a b ≤ (9013/10000)^2) (k : Fin 6)
    (he : ∀ j : Fin 6, height X a b (other k) ≤ height X a b (other j)) :
    -(force (sqDist X a b) (sqDist X a (other k)) (sqDist X b (other k))) +
      force (sqDist X a b) (sqDist X b (other k)) (sqDist X a (other k)) ≤ 105/100 := by
  have zero := axial_zero hs hf a b (other k)
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at zero
  have hz : along X a b (other k) a + along X a b (other k) b +
      ∑ j : Fin 6, along X a b (other k) (other j) = 0 := by
    rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rw [show (0 : Fin 7).succ = 1 from rfl] at zero <;>
      unfold other at * <;> linarith only [zero]
  have ha : height X a b a = 0 := by rw [height,sq_symm X b a]; simp [proj,sqDist]
  have hb : height X a b b = sqDist X a b := by
    rw [height,proj,show sqDist X b b = 0 by simp [sqDist]]; ring
  have ea : along X a b (other k) a =
      -force (sqDist X a b) (sqDist X a (other k)) (sqDist X b (other k)) := by
    rw [along,ha,sq_symm X (other k) a,height,force]
    ring
  have eb : along X a b (other k) b =
      force (sqDist X a b) (sqDist X b (other k)) (sqDist X a (other k)) := by
    rw [along,hb,sq_symm X (other k) b,height,force]
    unfold proj
    ring
  rw [ea,eb] at hz
  linarith only [hz,along_lower hf a b hd k he]

end
end Pure3DLJ8
