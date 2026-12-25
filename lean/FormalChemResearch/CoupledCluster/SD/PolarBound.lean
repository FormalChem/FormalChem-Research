module

public import FormalChemResearch.CoupledCluster.SD.Polar

@[expose] public section


noncomputable section
open Matrix Module

namespace FormalChemResearch.CCSD.Four

variable {F : Type} [Field F] {M X : I → I → F}

theorem contract (h : Polar M X) (a b : I) (f : (I → F) →ₗ[F] F)
    (ha : f (M a) = 1) (j : I) :
    X b j + M b j * f (X a) = M a j * f (X b) + X a j * f (M b) := by
  have e : X b j • M a + M b j • X a = M a j • X b + X a j • M b := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination h a b i j
  have hf := congrArg f e
  simpa only [map_add, map_smul, ha, smul_eq_mul, mul_one] using hf

theorem contraction_pair (h : Polar M X) (a b : I)
    (f g : (I → F) →ₗ[F] F) (ha : f (M a) = 1) (hb : f (M b) = 0)
    (ga : g (M a) = 0) (gb : g (M b) = 1) :
    g (X b) = - f (X a) := by
  have e : X b + f (X a) • M b = f (X b) • M a := by
    ext j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have hc := contract h a b f ha j
    rw [hb] at hc
    linear_combination hc
  have hg := congrArg g e
  simp only [map_add,map_smul,smul_eq_mul,ga,gb,mul_one,mul_zero] at hg
  exact eq_neg_of_add_eq_zero_left hg

theorem contraction_zero (h : Polar M X) (a b : I)
    (f g : (I → F) →ₗ[F] F) (ha : f (M a) = 1) (hb : f (M b) = 0)
    (gb : g (M b) = 1) (xa : X a = 0) (xb : X b = 0) :
    ∀ c, X c = 0 := by
  intro c
  have e : X c = g (X c) • M b := by
    funext j
    have hc := contract h b c g gb j
    simpa [xb,mul_comm] using hc
  have hf : f (X c) = 0 := by rw [e,map_smul,hb,smul_zero]
  funext j
  simpa [xa,hf] using contract h a c f ha j

theorem contraction_two (h : Polar M X) (a b : I)
    (f g : (I → F) →ₗ[F] F) (ha : f (M a) = 1) (hb : f (M b) = 0)
    (ga : g (M a) = 0) (gb : g (M b) = 1)
    (h₁ : f (X a) = 0) (h₂ : g (X a) = 0) (h₃ : f (X b) = 0) :
    ∀ c, X c = 0 := by
  have h₄ := contraction_pair h a b f g ha hb ga gb
  rw [h₁,neg_zero] at h₄
  apply contraction_zero h a b f g ha hb gb
  · funext j; simpa [h₂,h₄,ga] using contract h b a g gb j
  · funext j; simpa [h₁,h₃,hb] using contract h a b f ha j

theorem contraction_three [CharZero F] (h : Polar M X) (a b c : I)
    (f g u : (I → F) →ₗ[F] F)
    (fa : f (M a) = 1) (fb : f (M b) = 0) (fc : f (M c) = 0)
    (ga : g (M a) = 0) (gb : g (M b) = 1) (gc : g (M c) = 0)
    (ua : u (M a) = 0) (ub : u (M b) = 0) (uc : u (M c) = 1) :
    ∀ j, X j = 0 := by
  have hab := contraction_pair h a b f g fa fb ga gb
  have hac := contraction_pair h a c f u fa fc ua uc
  have hbc := contraction_pair h b c g u gb gc ub uc
  have hz : f (X a) = 0 := by
    apply mul_left_cancel₀ (by norm_num : (2 : F) ≠ 0)
    linear_combination hab + hac - hbc
  have hz' : u (X c) = 0 := by rw [hac,hz,neg_zero]
  have he (j : I) (hj : u (M j) = 0) : X j = u (X j) • M c := by
    funext i
    simpa [hj,hz',mul_comm] using contract h c j u uc i
  apply contraction_two h a b f g fa fb ga gb hz
  · rw [he a ua,map_smul,gc,smul_zero]
  · rw [he b ub,map_smul,fc,smul_zero]

variable (s : Singles F)
abbrev Ann := LinearMap.ker (Matrix.mulVecLin (incMatrix s)ᵀ)

def dualCol (a : I) : Ann s →ₗ[F] (I → F) where
  toFun := fun t => dual t.1 a
  map_add' x y := by ext; simp [dual, mul_add]
  map_smul' c x := by ext; simp [dual]; ring

theorem bound_one (a : I) (f : (I → F) →ₗ[F] F) (ha : f (cols s a) = 1) :
    finrank F (Ann s) ≤ 7 := by
  let J := Finset.univ.erase a
  let l : Ann s →ₗ[F] (↥J → F) := LinearMap.pi fun b => f.comp (dualCol s b.val)
  let m := (dualCol s a).prod l
  have hi : Function.Injective m := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    have h := polar_of_annihilator s t.val t.property
    have xa : dual t.val a = 0 := congrArg Prod.fst ht
    apply Subtype.ext
    apply dual_zero
    intro b
    by_cases he : b = a
    · exact he.symm ▸ xa
    have xb : f (dual t.val b) = 0 :=
      congrFun (congrArg Prod.snd ht) (⟨b,Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩⟩ : ↥J)
    funext i
    simpa [xa,xb] using contract h a b f ha i
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_prod, finrank_pi, finrank_pi, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hr
  exact hr

theorem bound_two (a b : I) (f g : (I → F) →ₗ[F] F)
    (fa : f (cols s a) = 1) (fb : f (cols s b) = 0)
    (ga : g (cols s a) = 0) (gb : g (cols s b) = 1) :
    finrank F (Ann s) ≤ 3 := by
  let m := (f.comp (dualCol s a)).prod ((g.comp (dualCol s a)).prod (f.comp (dualCol s b)))
  have hi : Function.Injective m := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    apply Subtype.ext
    apply dual_zero
    exact contraction_two (polar_of_annihilator s t.val t.property) a b f g fa fb ga gb
      (congrArg Prod.fst ht) (congrArg Prod.fst (congrArg Prod.snd ht))
      (congrArg Prod.snd (congrArg Prod.snd ht))
  simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_injective hi

theorem cols_rank :
    finrank F (Submodule.span F (Set.range (cols s))) = (singleMatrix s).rank := by
  let e : I ≃ Occ 4 1 := Equiv.ofBijective atom ⟨atom_injective,atom_surjective⟩
  rw [← (singleMatrix s).rank_submatrix e e, Matrix.rank_eq_finrank_span_cols]
  rfl

def dualBound (r : ℕ) : ℕ := if r = 0 then 16 else if r = 1 then 7 else if r = 2 then 3 else 0

theorem dual_bound [CharZero F] : finrank F (Ann s) ≤ dualBound (singleMatrix s).rank := by
  classical
  obtain ⟨κ,p,hp,he,hi⟩ := exists_linearIndependent' F (cols s)
  let := Fintype.ofInjective p hp
  have hc : Fintype.card κ = (singleMatrix s).rank := by
    rw [← cols_rank, ← he]
    exact linearIndependent_iff_card_eq_finrank_span.mp hi
  choose f hf using fun i : κ => linear_extend hi (fun j => if j = i then (1:F) else 0)
  simp only [Function.comp_apply] at hf
  rw [← hc, dualBound]
  split
  · have h := Submodule.finrank_le (Ann s)
    rw [finrank_pi,card_exc] at h
    exact h
  · rename_i h0
    split
    · obtain ⟨a⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h0)
      exact bound_one s (p a) (f a) (by simp [hf])
    · rename_i h1
      split
      · obtain ⟨a,b,hab⟩ := (Fintype.one_lt_card_iff_nontrivial.mp
          (show 1 < Fintype.card κ by omega)).exists_pair_ne
        exact bound_two s (p a) (p b) (f a) (f b) (by simp [hf]) (by simp [hf,hab.symm])
          (by simp [hf,hab]) (by simp [hf])
      · rename_i h2
        obtain ⟨a,b,c,_,_,_,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp
          (show 2 < (Finset.univ : Finset κ).card by rw [Finset.card_univ]; omega)
        have h (t : Ann s) : t = 0 := by
          apply Subtype.ext
          apply dual_zero
          apply contraction_three (polar_of_annihilator s t.val t.property)
            (p a) (p b) (p c) (f a) (f b) (f c) <;>
            simp [hf,hab,hac,hbc,hab.symm,hac.symm,hbc.symm]
        have : Subsingleton (Ann s) := ⟨fun x y => (h x).trans (h y).symm⟩
        exact (finrank_eq_zero_of_subsingleton _ _).le

theorem kernel_bound [CharZero F] :
    finrank F (multiplySingle s).ker ≤ 20 + dualBound (singleMatrix s).rank := by
  have h := kernel_eq_of_transpose s
  rw [card_exc,card_exc,show Nat.choose 4 3 = 4 by decide,show Nat.choose 4 2 = 6 by decide] at h
  have hh := dual_bound s
  unfold Ann at hh
  omega

end FormalChemResearch.CCSD.Four
