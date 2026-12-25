module

public import FormalChemResearch.CoupledCluster.SD.PolarBound

@[expose] public section


noncomputable section
open Module MvPolynomial

namespace FormalChemResearch.CCSD.Four

abbrev B := Occ 4 2 × Occ 4 2
abbrev Doubles (F : Type) := Exc 4 4 2 → F

def top4 : Exc 4 4 4 := let all : Occ 4 4 := ⟨Finset.univ, by simp⟩; (all, all)
def opp (b : B) : B := rest b top4 ⟨Finset.subset_univ _,Finset.subset_univ _⟩ rfl

theorem opp_opp (b : B) : opp (opp b) = b :=
  Prod.ext (Subtype.ext (Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)))
    (Subtype.ext (Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)))

variable {F : Type} [Field F]

def pairing (F : Type) [Field F] : Doubles F →ₗ[F] Dual F (Doubles F) :=
  LinearMap.mk₂ F (fun x y : Doubles F => wedge rfl x y top4)
    (by
      intro x y z
      simp only [wedge,Pi.add_apply,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      split <;> ring)
    (by
      intro c x y
      simp only [wedge,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      split <;> ring)
    (by
      intro x y z
      simp only [wedge,Pi.add_apply,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      split <;> ring)
    (by
      intro c x y
      simp only [wedge,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      split <;> ring)

theorem pairing_symm (x y : Doubles F) : pairing F x y = pairing F y x :=
  wedge_comm rfl x y top4

theorem pairing_injective : Function.Injective (pairing F) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  funext b
  have h := DFunLike.congr_fun hx (Pi.single (opp b) 1)
  rw [pairing_symm] at h
  change wedge rfl (Pi.single (opp b) 1) x top4 = 0 at h
  rw [wedge, Finset.sum_eq_single (opp b)] at h
  · rw [dite_eq_left (show inside (opp b) top4 from ⟨Finset.subset_univ _, Finset.subset_univ _⟩)]
      at h
    change (-1:F)^crossings (opp b) (opp (opp b)) *
      ((Pi.single (opp b) (1:F) : B → F) (opp b) * x (opp (opp b))) = 0 at h
    simpa [opp_opp] using h
  · intro c _ hc
    split <;> simp [hc]
  · simp

theorem kernel_lower (s : Singles F) :
    20 ≤ finrank F (multiplySingle s).ker := by
  have h := kernel_eq_of_transpose s
  rw [card_exc,card_exc,show Nat.choose 4 3 = 4 by decide,show Nat.choose 4 2 = 6 by decide] at h
  omega

theorem exists_pair (s : Singles F) :
    ∃ z ∈ (multiplySingle s).ker, ∃ w ∈ (multiplySingle s).ker, pairing F z w ≠ 0 := by
  by_contra! hn
  let V := (multiplySingle s).ker
  let l : V →ₗ[F] V.dualAnnihilator :=
    ((pairing F).comp V.subtype).codRestrict V.dualAnnihilator
      (fun x => (Submodule.mem_dualAnnihilator _).mpr (hn x.val x.property))
  have hi : Function.Injective l := fun x y h =>
    Subtype.ext (pairing_injective (congrArg Subtype.val h))
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  rw [finrank_pi,card_exc,show Nat.choose 4 2 = 6 by decide] at he
  have hk : 20 ≤ finrank F V := kernel_lower s
  omega

variable {E : Type} [Field E] [Algebra E F]

def quadratic (A U : Doubles E) : MvPolynomial B E :=
  wedge (p := 2) rfl (fun b => C (U b) - X b) (fun b => C (A b) - (C (U b) - X b)) top4

theorem eval_quadratic (A U : Doubles E) (y : Doubles F) :
    aeval y (quadratic A U) = pairing F (algebraMap E F ∘ U - y)
      (algebraMap E F ∘ A - (algebraMap E F ∘ U - y)) := by
  rw [quadratic, ← AlgHom.coe_toRingHom, map_wedge]
  conv_lhs => simp only [Function.comp_def,AlgHom.coe_toRingHom,map_sub,aeval_C,aeval_X]
  rfl

theorem quad_not_on_kernel [CharZero F] (A U : Doubles E) (s : Singles F) :
    ¬ ∀ z ∈ (multiplySingle s).ker, aeval z (quadratic A U) = 0 := by
  intro h
  obtain ⟨z,hz,w,hw,hn⟩ := exists_pair s
  have h₁ := h (z+w) (Submodule.add_mem _ hz hw)
  have h₂ := h z hz
  have h₃ := h w hw
  have h₄ := h 0 (Submodule.zero_mem _)
  simp only [eval_quadratic, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
    map_zero, LinearMap.zero_apply] at h₁ h₂ h₃ h₄
  apply hn
  apply mul_left_cancel₀ (by norm_num : (2 : F) ≠ 0)
  linear_combination -h₁ + h₂ + h₃ - h₄ + pairing_symm z w

variable {K : Type} [Field K] [CharZero K] [Algebra K F]

theorem quartic_relation {x : Var 4 4 → F}
    (hp : ∀ p ∈ ccsdIdeal K 4 4, aeval x p = 0) :
    let L := IntermediateField.adjoin K (Set.range (x ∘ Sum.inl))
    ∃ A U : Doubles L, aeval (centeredValue (K := K) x) (quadratic A U) = 0 := by
  intro L
  let s : Singles L := fun a => ⟨x (.inl a),
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self a)⟩
  let A : Doubles L := fun b => aeval s (wedge (show 2=1+1 from rfl)
    (fun a => X a : Exc 4 4 1 → MvPolynomial (Exc 4 4 1) K) X b) * algebraMap K L (2:K)⁻¹
  let U : Doubles L := fun b => algebraMap K L (3:K)⁻¹ * A b
  have ha : algebraMap L F ∘ A = fun b => aeval x (dividedSquare K b) := by
    funext b
    simp only [A, Function.comp_apply, dividedSquare, map_mul, aeval_C,
      ← IsScalarTower.algebraMap_apply]
    rw [← AlgHom.coe_toRingHom, map_wedge, map_wedge, ← AlgHom.coe_toRingHom, map_wedge,
      mul_comm]
    simp [Function.comp_def, S, s]
  have hu : algebraMap L F ∘ U - centeredValue (K := K) x = x ∘ Sum.inr := by
    funext b
    simp only [U, centeredValue, Pi.sub_apply, Function.comp_apply, map_mul,
      ← IsScalarTower.algebraMap_apply, centered, map_sub, aeval_C, D, aeval_X]
    rw [show algebraMap L F (A b) = _ from congrFun ha b]
    ring
  have hz (k : ℕ) (hk : k ∈ Finset.Icc 3 (min 4 4)) (z : Exc 4 4 k) :
      aeval x (exterior K 4 4 k z) = 0 := by
    let i : EqIndex 4 4 := ⟨⟨k,hk⟩,z⟩
    have h := hp _ (Ideal.subset_span (Set.mem_range_self i))
    change aeval x (C ((-1:K)^phase z) * exterior K 4 4 k z) = 0 at h
    simpa using h
  have h4 := hz 4 (by decide) top4
  have h3 : aeval (R := K) x ∘ exterior K 4 4 (2+1) = 0 := funext (hz 3 (by decide))
  have h2 : aeval (R := K) x ∘ exterior K 4 4 2 = algebraMap L F ∘ A - x ∘ Sum.inr := by
    rw [ha]
    funext b
    simp [Function.comp_def, exterior_two, D]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  rw [exterior, map_mul, aeval_C, map_sub, map_mul, aeval_C, ← AlgHom.coe_toRingHom, map_wedge,
    map_wedge] at h4
  simp only [AlgHom.coe_toRingHom, h3, h2, wedge_zero_right _ _ (0 : Exc 4 4 3 → F) _ (fun _ => rfl)]
    at h4
  refine ⟨A,U,?_⟩
  rw [eval_quadratic, hu, ha]
  have he : (aeval (R := K) x) ∘ D K = x ∘ Sum.inr := by funext; simp [D]
  rw [he, ha] at h4
  change wedge (show 4=2+2 from rfl) (x ∘ Sum.inr) ((fun b => aeval x (dividedSquare K b)) - x ∘ Sum.inr) top4 = _
  norm_num at h4
  exact h4

end FormalChemResearch.CCSD.Four
