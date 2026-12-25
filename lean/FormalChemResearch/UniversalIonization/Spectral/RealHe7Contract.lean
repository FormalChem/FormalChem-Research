module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7One

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 750000

open OAI.Coulomb (fiberContract fiberContract_memLp integrable_star_mul tensorPair_memLp)
open HeSpatial

section
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasureSpace A] [BorelSpace A] [(volume : Measure A).IsAddHaarMeasure]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [MeasureSpace B] [BorelSpace B] [(volume : Measure B).IsAddHaarMeasure]

omit [BorelSpace A] [BorelSpace B] in
private theorem fiber_test {u : A × B → ℂ} {f : B → ℂ} {g : A → ℝ}
    (hu : MemLp u 2) (hf : MemLp f 2) (hg : MemLp (fun x => (g x : ℂ)) 2) :
    (∫ x, fiberContract (μ := volume) f u x * (g x : ℂ)) =
    ∫ y, star (f y) * (∫ x, u (x,y) * (g x : ℂ)) := by
  have hi : Integrable (fun p : A × B => star (f p.2) * (u p * (g p.1 : ℂ)))
      (volume.prod volume) := by
    refine (integrable_star_mul (tensorPair_memLp hg hf) hu).congr ?_
    filter_upwards with p
    simp only [Complex.star_def,map_mul,Complex.conj_ofReal]
    ring
  simp_rw [← integral_const_mul]
  rw [← integral_prod_symm _ hi, integral_prod _ hi]
  simp only [fiberContract, ← mul_assoc, integral_mul_const]

theorem fiber_weak {u w : A × B → ℂ} {f : B → ℂ} {v : A}
    (hu : MemLp u 2) (hw : MemLp w 2) (hf : MemLp f 2)
    (hd : IsWeakDerivative (v,0) u w) :
    IsWeakDerivative v (fiberContract (μ := volume) f u) (fiberContract (μ := volume) f w) := by
  intro g hg hc
  rw [fiber_test hu hf (test_deriv_memLp hg hc v), fiber_test hw hf (test_memLp hg hc),
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards [IsWeakDerivative.slice_left hu hw hd] with y hy
  rw [hy g hg hc, mul_neg]

variable {D I J : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [MeasureSpace D] [BorelSpace D] [IsLocallyFiniteMeasure (volume : Measure D)]
    [FiniteDimensional ℝ D] [Fintype I] [Fintype J]

omit [Fintype I] in
theorem contract_block {d : I → D} (a : J → A) (e : (A × B) ≃L[ℝ] D)
    (he : MeasurePreserving e) (k : J → I) (hk : ∀ j, e (a j,0) = d (k j))
    (u : weakGraph d) {f : B → ℂ} (hf : MemLp f 2) :
    ∃ g : weakGraph a, (∀ᵐ x, g.val none x = ∫ y, star (f y) * u.val none (e (x,y))) ∧
      ∀ j, ∀ᵐ x, g.val (some j) x = ∫ y, star (f y) * u.val (some (k j)) (e (x,y)) := by
  have hm i := (Lp.memLp (u.val i)).comp_measurePreserving he
  have hc i := fiberContract_memLp hf (hm i)
  have hd j := fiber_weak (hm none) (hm (some (k j))) hf
    (((mem_weakGraph _ _).mp u.property (k j)).pullback e he (hk j))
  exact ⟨graphOf a (hc none) (fun j => hc (some (k j))) hd,
    (hc none).coeFn_toLp, fun j => (hc (some (k j))).coeFn_toLp⟩

theorem slice_block {d : I → D} (a : J → A) (e : (A × B) ≃L[ℝ] D)
    (he : MeasurePreserving e) (k : J → I) (hk : ∀ j, e (a j,0) = d (k j))
    (u : weakGraph d) :
    ∀ᵐ y, ∃ g : weakGraph a, (∀ᵐ x, g.val none x = u.val none (e (x,y))) ∧
      ∀ j, ∀ᵐ x, g.val (some j) x = u.val (some (k j)) (e (x,y)) := by
  have hm i := (Lp.memLp (u.val i)).comp_measurePreserving he
  have hd j := IsWeakDerivative.slice_left (hm none) (hm (some (k j)))
    (((mem_weakGraph _ _).mp u.property (k j)).pullback e he (hk j))
  filter_upwards [ae_all_iff.mpr hd, ae_all_iff.mpr (fun i => memLp_slice_left (hm i))]
    with y hy hm'
  exact ⟨graphOf a (hm' none) (fun j => hm' (some (k j))) hy,
    (hm' none).coeFn_toLp, fun j => (hm' (some (k j))).coeFn_toLp⟩
end

def pairJoin : (Space × Space) ≃L[ℝ] X := (ContinuousLinearEquiv.finTwoArrow ℝ Space).symm
theorem pairJoin_mp : MeasurePreserving pairJoin := (volume_preserving_finTwoArrow Space).symm

def pairFlip : (Space × Space) ≃L[ℝ] X := (ContinuousLinearEquiv.prodComm ℝ Space Space).trans pairJoin
theorem pairFlip_mp : MeasurePreserving pairFlip := pairJoin_mp.comp Measure.measurePreserving_swap

theorem pairFlip_dir (a : Fin 3) : pairFlip (spaceDirections a,0) = direction 1 a := by
  change pairJoin (0,spaceDirections a) = _
  apply pairJoin.symm.injective
  rw [pairJoin.symm_apply_apply]
  change _ = (direction (N := 2) 1 a 0, direction (N := 2) 1 a 1)
  simp [spaceDirections,direction]

theorem contract_weak (u : H1) (f : Orb) :
    ∃ g : OrbH, ∀ᵐ y, v1 g y = ∫ x, star (f x) * HeSpatial.val u ![x,y] := by
  obtain ⟨g,hg,_⟩ := contract_block spaceDirections pairFlip pairFlip_mp (fun a => (1,a))
    pairFlip_dir u (Lp.memLp f)
  exact ⟨g,hg⟩

def triJoin : (Space × X) ≃L[ℝ] Configuration 3 :=
  (OrbApprox.one.symm.prodCongr (ContinuousLinearEquiv.refl ℝ X)).trans (configurationJoin 1 2)

theorem triJoin_mp : MeasurePreserving triJoin :=
  (configurationJoin_preserving 1 2).comp (OrbApprox.mp'.prod (MeasurePreserving.id _))

theorem triSplit_mp : MeasurePreserving triJoin.symm :=
  MeasurePreserving.symm triJoin.toHomeomorph.toMeasurableEquiv triJoin_mp

theorem triJoin_left (a : Fin 3) : triJoin (spaceDirections a,0) = direction 0 a := by
  change configurationJoin 1 2 (OrbApprox.one.symm (spaceDirections a),0) = _
  rw [← OrbApprox.dir 0, ContinuousLinearEquiv.symm_apply_apply, configurationJoin_direction]
  rfl

theorem triJoin_right (i : Fin 2) (a : Fin 3) :
    triJoin (0,direction i a) = direction i.succ a := by
  change configurationJoin 1 2 (OrbApprox.one.symm 0,direction i a) = _
  rw [map_zero, configurationJoin_direction_right]
  congr 1
  fin_cases i <;> rfl

@[simp] theorem triJoin_zero (x : Space) (p : X) : triJoin (x,p) 0 = x := by
  change configurationJoin 1 2 (OrbApprox.one.symm x,p) (finSumFinEquiv (Sum.inl 0)) = _
  rw [configurationJoin_apply,joinLists_left]
  rfl

@[simp] theorem triJoin_succ (x : Space) (p : X) (i : Fin 2) : triJoin (x,p) i.succ = p i := by
  change configurationJoin 1 2 (OrbApprox.one.symm x,p) i.succ = _
  rw [configurationJoin_apply]
  have he : i.succ = finSumFinEquiv (Sum.inr i : Fin 1 ⊕ Fin 2) := by fin_cases i <;> rfl
  rw [he,joinLists_right]

theorem triSplit_eq (x : Configuration 3) : triJoin.symm x = (x 0, fun i => x i.succ) := by
  apply triJoin.injective
  rw [triJoin.apply_symm_apply]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

def triFlip : (X × Space) ≃L[ℝ] Configuration 3 :=
  (ContinuousLinearEquiv.prodComm ℝ X Space).trans triJoin

theorem triFlip_mp : MeasurePreserving triFlip := triJoin_mp.comp Measure.measurePreserving_swap

theorem contract_tri (u : TriH) (f : PairL) :
    ∃ g : OrbH, (∀ᵐ x, v1 g x = ∫ p, star (f p) * v3 u (triJoin (x,p))) ∧
      ∀ a, ∀ᵐ x, g.val (some a) x = ∫ p, star (f p) * u.val (some (0,a)) (triJoin (x,p)) :=
  contract_block spaceDirections triJoin triJoin_mp (fun a => (0,a)) triJoin_left u (Lp.memLp f)

theorem contract_tri_pair (u : TriH) (f : Orb) :
    ∃ g : H1, (∀ᵐ p, HeSpatial.val g p = ∫ x, star (f x) * v3 u (triJoin (x,p))) ∧
      ∀ i : Fin 2 × Fin 3, ∀ᵐ p, g.val (some i) p =
        ∫ x, star (f x) * u.val (some (i.1.succ,i.2)) (triJoin (x,p)) :=
  contract_block (d := sectorDirections 3) (sectorDirections 2) triFlip triFlip_mp (fun i => (i.1.succ,i.2))
    (fun i => triJoin_right i.1 i.2) u (Lp.memLp f)

end
end AtomicIonization.Unconditional
