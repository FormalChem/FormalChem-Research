module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Remove
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Create
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7SpatialGap

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 900000

attribute [local irreducible] one3 triPerm

/-- Moving the removed orbital to the first position leaves the same
two-electron form on the other two coordinates for all three removals. -/
private theorem pairH_turn (i : Fin 3) (w : TriH) :
    pairH 2 i w = (one3 2 1 (triPerm (flip3 i) w) (triPerm (flip3 i) w)).re +
      (one3 2 2 (triPerm (flip3 i) w) (triPerm (flip3 i) w)).re +
      ‖triPair 1 2 (triPerm (flip3 i) w)‖^2 := by
  have hf : free3 2 (triPerm (flip3 i) w) (triPerm (flip3 i) w) = free3 2 w w := by
    simp only [free3,one3_turn]
    exact Equiv.sum_comp (flip3 i).symm (fun j => one3 2 j w w)
  have he (v : TriH) : (free3 2 v v).re - (one3 2 0 v v).re =
      (one3 2 1 v v).re + (one3 2 2 v v).re := by
    simp only [free3,Fin.sum_univ_three,Complex.add_re]
    ring
  refine congrArg (· + ‖triPair 1 2 (triPerm (flip3 i) w)‖^2) ?_
  simpa only [hf,one3_turn_zero] using he (triPerm (flip3 i) w)

/-- On the last coordinate the orbital is unaffected by exchange of the first
two coordinates, and the other factor is the symmetric spatial core. -/
private theorem last_test_symmetric {u : H1} (hs : exchange u = u) (f : Orb) :
    turn 1 (turn 2 (directL (val u) f)) = turn 2 (directL (val u) f) := by
  have he := exchange_val u
  rw [hs] at he
  have ha : ∀ᵐ p : Space × X, val u p.2 = val u (p.2 ∘ heSpinSwap) :=
    Measure.quasiMeasurePreserving_snd.ae he
  let t := turn 2 (directL (val u) f)
  have ht : ∀ᵐ x, t x = f (x 2) * val u (fun j : Fin 2 => (x ∘ flip3 2) j.succ) := by
    filter_upwards [turn_ae 2 (directL (val u) f),
      (permuteConfiguration_preserving (flip3 2)).quasiMeasurePreserving.ae
        (directL_ae (val u) f)] with x hx hy
    rw [permuteConfiguration_apply] at hy
    rw [hx,hy,triProduct,triSplit_eq]
    rfl
  apply Lp.ext
  filter_upwards [turn_ae 1 t,ht,
    (permuteConfiguration_preserving (flip3 1)).quasiMeasurePreserving.ae ht,
    (permuteConfiguration_preserving (flip3 2)).quasiMeasurePreserving.ae
      (triSplit_mp.quasiMeasurePreserving.ae ha)] with x hx hy hz hw
  rw [permuteConfiguration_apply] at hz hw
  rw [triSplit_eq] at hw
  have hp : (fun j : Fin 2 => ((x ∘ flip3 1) ∘ flip3 2) j.succ) =
      (fun j : Fin 2 => (x ∘ flip3 2) j.succ) ∘ heSpinSwap := by
    funext j
    fin_cases j <;> rfl
  rw [hx,hz,hy,hp]
  exact congrArg (f (x 2) * ·) hw.symm

private theorem remove_test {u : H1} (hs : exchange u = u) {η : TriH}
    (hr : remOrth 2 u η) (i : Fin 3) (f : Orb) :
    ⟪directL (val u) f,v3 (triPerm (flip3 i) (Q₃ 2 i η))⟫_ℂ = 0 := by
  -- Transfer Q to the test orbital before using removal orthogonality.
  have he (w : TriH) : ⟪directL (val u) f,v3 (Q₃ 2 0 w)⟫_ℂ =
      ⟪directL (val u) (Q₀Z 2 f),v3 w⟫_ℂ := by
    rw [Q₃_apply,v3_sub,P₃_val,inner_sub_right,← projL_inner,projL_zero,
      ← putOrb_eq,putOrb_adj,map_smul,putOrb_eq,putOrb_eq,Q₀Z_apply,map_sub,map_smul,
      inner_sub_left,Nat.cast_ofNat]
  have ht : triPerm (flip3 i) (Q₃ 2 i η) = Q₃ 2 0 (triPerm (flip3 i) η) := by
    rw [Q₃_apply,map_sub,turn_P₃,Q₃_apply]
  rw [ht,he,turn_val]
  have ha : turn 1 (v3 η) = -v3 η := (swapTri_alt_iff η).mp hr.1
  have hd : ⟪directL (val u) (Q₀Z 2 f),v3 η⟫_ℂ = 0 :=
    hr.direct (by simpa only [Nat.cast_ofNat] using Q₀Z_perp (by norm_num : (0:ℝ) < 2) f)
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · rw [turn_zero]
    exact hd
  · rw [ha,inner_neg_right,hd,neg_zero]
  · -- Here only alternation is needed, since the test is symmetric in slots 0 and 1.
    rw [← turn_inner]
    have h := (turn 1).inner_map_map (turn 2 (directL (val u) (Q₀Z 2 f))) (v3 η)
    rw [last_test_symmetric hs,ha,inner_neg_right] at h
    exact neg_eq_self.mp h

def sliceMass (v : TriL) (x : Space) : ℝ := ∫ p : X, ‖v (triJoin (x,p))‖^2

private theorem sliceMass_prod (v : TriL) :
    Integrable (fun y : Space × X => ‖v (triJoin y)‖^2) (volume.prod volume) :=
  ((Lp.memLp v).comp_measurePreserving triJoin_mp).norm.integrable_sq

private theorem sliceMass_int (v : TriL) : Integrable (sliceMass v) :=
  (sliceMass_prod v).integral_prod_left

private theorem sliceMass_total (v : TriL) : (∫ x, sliceMass v x) = ‖v‖^2 := by
  rw [lp_norm_sq]
  exact (integral_prod _ (sliceMass_prod v)).symm.trans
    (triJoin_mp.integral_comp triJoin.toHomeomorph.measurableEmbedding (fun y => ‖v y‖^2))

def sliceOne (w : TriH) (i : Fin 2) (x : Space) : ℝ :=
  (∑ a, sliceMass (triGrad i.succ a w) x) / 2 - 2 * sliceMass (triNuc i.succ w) x

private theorem sliceOne_total (w : TriH) (i : Fin 2) :
    Integrable (sliceOne w i) ∧ (∫ x, sliceOne w i x) = (one3 2 i.succ w w).re := by
  have hk : Integrable (fun x => ∑ a, sliceMass (triGrad i.succ a w) x) :=
    integrable_finsetSum Finset.univ fun a _ => sliceMass_int _
  have hv := (sliceMass_int (triNuc i.succ w)).const_mul (2:ℝ)
  refine ⟨(hk.div_const 2).sub hv,?_⟩
  unfold sliceOne
  rw [integral_sub (hk.div_const 2) hv,integral_div,
    integral_finsetSum _ (fun a _ => sliceMass_int (triGrad i.succ a w)),
    integral_const_mul,one3_self,Nat.cast_ofNat]
  simp only [sliceMass_total]

private theorem slice_potential {w : TriH} {d : X → ℝ} (hd : ∀ p, 0 ≤ d p) (v : TriL)
    (hv : ∀ᵐ y : Space × X, v (triJoin y) = v3 w (triJoin y) / (Real.sqrt (d y.2) : ℂ)) :
    ∀ᵐ x : Space, ∀ g : H1, (∀ᵐ p, val g p = v3 w (triJoin (x,p))) →
      sliceMass v x = ∫ p, ‖val g p‖^2 / d p := by
  filter_upwards [Measure.ae_ae_of_ae_prod hv] with x hx
  intro g hg
  apply integral_congr_ae
  filter_upwards [hx,hg] with p hp h
  rw [hp,h,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow,Real.sq_sqrt (hd p)]

private theorem pair_slice_floor {u : H1} (hu : Ground u) (w : TriH)
    (ho : ∀ f, ⟪directL (val u) f,v3 w⟫_ℂ = 0) :
    ∀ᵐ x, -(35/16 : ℝ) * sliceMass (v3 w) x ≤
      sliceOne w 0 x + sliceOne w 1 x + sliceMass (triPair 1 2 w) x := by
  have hz : (directL (val u)).adjoint (v3 w) = 0 := by
    apply ext_inner_left ℂ
    intro f
    rw [ContinuousLinearMap.adjoint_inner_right,ho,inner_zero_right]
  have hc := directL_adj_ae (val u) (v3 w)
  rw [hz] at hc
  have hn (i : Fin 2) := slice_potential (w := w) (d := nuc i)
    (fun p => norm_nonneg (p i)) (triNuc i.succ w) (by
      filter_upwards [triJoin_mp.quasiMeasurePreserving.ae (triNuc_ae i.succ w)] with y hy
      rw [hy,triJoin_succ,nuc])
  have hp := slice_potential (w := w) (d := sep) (fun p => norm_nonneg (p 0 - p 1))
    (triPair 1 2 w) (by
      filter_upwards [triJoin_mp.quasiMeasurePreserving.ae (triPair_ae 1 2 w)] with y hy
      rw [hy,show triJoin y 1 = y.2 0 from triJoin_succ y.1 y.2 0,
        show triJoin y 2 = y.2 1 from triJoin_succ y.1 y.2 1,sep])
  filter_upwards [slice_block (d := sectorDirections 3) (sectorDirections 2) triFlip triFlip_mp
    (fun j => (j.1.succ,j.2)) (fun j => triJoin_right j.1 j.2) w,
    hc,Lp.coeFn_zero ℂ 2 (volume : Measure Space),ae_all_iff.mpr hn,hp] with x hx hcx h0 hnx hpx
  obtain ⟨g,hg,hd⟩ := hx
  have hg' : ∀ᵐ p, val g p = v3 w (triJoin (x,p)) := hg
  have horth : ⟪val u,val g⟫_ℂ = 0 := by
    rw [L2.inner_def,← show (∫ p, star (val u p) * v3 w (triJoin (x,p))) = 0 from
      hcx.symm.trans h0]
    apply integral_congr_ae
    filter_upwards [hg'] with p h
    rw [h]
    exact mul_comm _ _
  have hm : sliceMass (v3 w) x = ‖val g‖^2 := by
    rw [lp_norm_sq]
    exact integral_congr_ae (hg'.mono fun p h => congrArg (fun z : ℂ => ‖z‖^2) h.symm)
  have hs (i : Fin 2) : sliceOne w i x = HeShell.partEnergy i g := by
    rw [sliceOne,HeShell.partEnergy,hnx i g hg']
    have hk (a : Fin 3) : sliceMass (triGrad i.succ a w) x = ‖grad g i a‖^2 := by
      rw [lp_norm_sq]
      exact integral_congr_ae ((hd (i,a)).mono fun p h => congrArg (fun z : ℂ => ‖z‖^2) h.symm)
    simp only [hk,nuc]
  have hw : sliceMass (triPair 1 2 w) x = W2 (val g) := hpx g hg'
  rw [hm,hs,hs,hw,← HeShell.free_form,sub_add_cancel]
  exact hu.sharp_floor g horth

/-- Each projected removal leaves the two-electron state in the orthogonal
complement of the spatial ground state on almost every slice. -/
theorem remove_gap {φ : Wave} {u : H1} (h : CoreBound 2 u φ)
    {η : TriH} (hr : remOrth 2 u η) (i : Fin 3) :
    -(35/16 : ℝ) * ‖v3 (Q₃ 2 i η)‖^2 ≤ pairH 2 i (Q₃ 2 i η) := by
  have hu : Ground u := ⟨h.1,by simpa only [Nat.cast_ofNat] using h.2.2.1⟩
  let w := triPerm (flip3 i) (Q₃ 2 i η)
  obtain ⟨h0,he0⟩ := sliceOne_total w 0
  obtain ⟨h1,he1⟩ := sliceOne_total w 1
  have hp := sliceMass_int (triPair 1 2 w)
  have hi := integral_mono_ae ((sliceMass_int (v3 w)).const_mul (-(35/16 : ℝ)))
    ((h0.add h1).add hp) (pair_slice_floor hu w (remove_test h.2.1 hr i))
  rw [integral_const_mul,integral_add' (h0.add h1) hp,integral_add' h0 h1,
    sliceMass_total,sliceMass_total,he0,he1] at hi
  rw [pairH_turn,← triPerm_norm (flip3 i) (Q₃ 2 i η)]
  exact hi

end
end AtomicIonization.Unconditional
