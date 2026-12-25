module

public import FormalChemResearch.UniversalIonization.Spectral.RealLiAnionIntegrals.Part04

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Set Filter Universal
open scoped InnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 1000000
namespace RealLiAnionIntegrals
open RealLiAnionCert
open SecondPeriod.SlaterTrials (triangular)
open HydrogenAngular (Sphere surface)
open scoped ENNReal Pointwise
private theorem one_and_repulsion :
    sectorBilinear 3 (unexchanged X Y) liAnion spins =
      4 * localEnergy (unexchanged X Y) liAnion spins 0 + repulsionSector := by
  let L := localEnergy (unexchanged X Y) liAnion spins
  have h₁ : L 0 = L 1 := by
    have h : reversePairs.symm = reversePairs := by apply Equiv.ext; intro i; fin_cases i <;> rfl
    exact local_invariant reversePairs (h.symm ▸ T_reverse) (h.symm ▸ Tx_reverse)
  have h₂ : L 0 = L 2 := by
    have h : exchangePairs.symm = exchangePairs := by apply Equiv.ext; intro i; fin_cases i <;> rfl
    exact local_invariant exchangePairs (h.symm ▸ T_exchange) (h.symm ▸ Tx_exchange)
  have h₃ : L 0 = L 3 := by
    let p : Perm := reversePairs * exchangePairs
    have h : p.symm = p := by apply Equiv.ext; intro i; fin_cases i <;> rfl
    exact local_invariant p
      (fun x => by rw [h]; exact (T_exchange (x ∘ reversePairs)).trans (T_reverse x))
      (fun x => by rw [h]; exact (Tx_exchange (x ∘ reversePairs)).trans (Tx_reverse x))
  have he : ∑ i, L i = 4*L 0 := by
    rw [Fin.sum_univ_four,← h₁,← h₂,← h₃]
    ring
  change _ = 4 * L 0 + _
  rw [← he]
  simp only [L,localEnergy,sectorBilinear,repulsionSector,Finset.sum_sub_distrib,
    ← Finset.mul_sum]

def s0 : Spins 1 := ![0]
def s3 : Spins 3 := ![1,0,1]

private theorem slice_int {f : Configuration 4 → ℝ} (h : Integrable f) :
    Integrable (fun y : Configuration 3 => ∫ x : Configuration 1, f (joinLists x y)) ∧
    (∫ z, f z) = ∫ y : Configuration 3, ∫ x : Configuration 1, f (joinLists x y) := by
  have hp := configurationJoin_preserving 1 3
  have hi := (hp.integrable_comp_emb (configurationJoin 1 3).toHomeomorph.measurableEmbedding).mpr h
  rw [← hp.integral_comp (configurationJoin 1 3).toHomeomorph.measurableEmbedding f]
  rw [Measure.volume_eq_prod] at hi ⊢
  have e (p : Configuration 1 × Configuration 3) : configurationJoin 1 3 p =
      joinLists p.1 p.2 := configurationJoin_apply _ _
  simp only [Function.comp_def, e] at hi
  simp_rw [e]
  exact ⟨hi.integral_prod_right,integral_prod_symm _ hi⟩

private theorem local_slices {F G : FormVector 4} (hf : SobolevVector F) (hg : SobolevVector G) :
    Integrable (fun y : Configuration 3 =>
      localEnergy (coreSlice F s3 y) (coreSlice G s3 y) s0 0) ∧
    localEnergy F G spins 0 = ∫ y : Configuration 3,
      localEnergy (coreSlice F s3 y) (coreSlice G s3 y) s0 0 := by
  have hs : joinLists s0 s3 = spins := by funext i; fin_cases i <;> rfl
  have he : finSumFinEquiv (m := 1) (n := 3) (Sum.inl 0) = 0 := rfl
  have hj (x : Configuration 1) (y : Configuration 3) : joinLists x y 0 = x 0 := rfl
  have hkin := fun a => slice_int (grad_int hf hg spins 0 a)
  have hn := slice_int (nuc_int hf hg spins 0)
  simp only [hj] at hn
  simp only [localEnergy,coreSlice,hs,he]
  have hk := integrable_finsetSum Finset.univ (fun a _ => (hkin a).1)
  refine ⟨(hk.const_mul _).sub (hn.1.const_mul _),?_⟩
  rw [integral_sub (hk.const_mul _) (hn.1.const_mul _),integral_const_mul,integral_const_mul,
    integral_finsetSum _ (fun a _ => (hkin a).1), hn.2]
  simp_rw [fun a => (hkin a).2]

private theorem local_sum_right {n : ℕ} {ι : Type} [Fintype ι]
    {F : FormVector n} {G : ι → FormVector n} (hf : SobolevVector F)
    (hg : ∀ k, SobolevVector (G k)) (s : Spins n) (i : Fin n) :
    localEnergy F (sumForm G) s i = ∑ k, localEnergy F (G k) s i := by
  rw [local_flip,local_sum hg hf]
  exact Finset.sum_congr rfl fun k _ => local_flip _ _ _ _

private theorem local_scale_right {n : ℕ} (F G : FormVector n) (c : ℝ)
    (s : Spins n) (i : Fin n) :
    localEnergy F (scaleForm c G) s i = c * localEnergy F G s i := by
  rw [local_flip,local_scale,local_flip G F]

private theorem one_coord (f : Space → ℝ) :
    (∫ x : Configuration 1, f (x 0)) = ∫ x : Space, f x :=
  (volume_preserving_piUnique (fun _ : Fin 1 => Space)).integral_comp' f

def atom (l : Fin 3) (i : Index l) (v : Space) := Slater.single (factorOrbital l i v)

private theorem atom_sobolev (l : Fin 3) (i : Index l) {v : Space} (hv : ‖v‖ = 1) :
    SobolevVector (atom l i v) := (factor_regular l i hv).single_sobolev

private theorem local_atom (l m : Fin 3) (i : Index l) (j : Index m)
    {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    localEnergy (atom l i v) (atom m j w) s0 0 =
      (∫ x, kineticPair l m i j v w x) / 2 -
        3 * (∫ x, factor l i v x * factor m j w x / ‖x‖) := by
  have he (a : Fin 3) (x : Configuration 1) :
      ⟪(atom l i v).gradient s0 0 a x,(atom m j w).gradient s0 0 a x⟫_ℝ =
        (factorOrbital l i v).df a (x 0) * (factorOrbital m j w).df a (x 0) := real_inner_cast _ _
  unfold localEnergy
  rw [← integral_finsetSum _ (fun a _ => grad_int (atom_sobolev l i hv)
    (atom_sobolev m j hw) s0 0 a)]
  simp_rw [he]
  have e (x : Configuration 1) :
      ⟪(atom l i v).value s0 x,(atom m j w).value s0 x⟫_ℝ =
        factor l i v (x 0) * factor m j w (x 0) := by
    rw [← factor_value _ _ hv,← factor_value _ _ hw]
    exact real_inner_cast _ _
  simp_rw [e]
  change 1/2 * (∫ x : Configuration 1, kineticPair l m i j v w (x 0)) - _ = _
  rw [one_coord (kineticPair l m i j v w),one_coord (fun x => factor l i v x * factor m j w x / ‖x‖)]
  ring

private theorem local_atom_ne {l m : Fin 3} (i : Index l) (j : Index m) (h : l ≠ m)
    {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    localEnergy (atom l i v) (atom m j w) s0 0 = 0 := by
  rw [local_atom _ _ _ _ hv hw, kineticPair_integral _ _ _ _ hv hw,
    nuclearPair_integral _ _ _ _ hv hw]
  simp [angularGram,h]

private theorem local_atom_same (l : Fin 3) (i j : Index l)
    {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    localEnergy (atom l i v) (atom l j w) s0 0 =
      4 * Real.pi * (1 / (2*(l.val:ℝ)+1) * legendre l.val ⟪v,w⟫_ℝ) *
        ((entry H l i j : ℝ) / D) := by
  rw [local_atom _ _ _ _ hv hw, one_body_integral _ _ _ hv hw]
  simp only [angularGram,ite_true]

def orbitalSum (A : Blocks) (x : Space) : FormVector 1 :=
  sumForm fun l : Fin 3 => sumForm fun i : Index l => sumForm fun j : Index l =>
    scaleForm (coeff A l i j x) (atom l j (hpsUnit x))

private theorem orbitalSum_sobolev (A : Blocks) {x : Space} (hx : x ≠ 0) :
    SobolevVector (orbitalSum A x) :=
  SobolevVector.sum fun l => SobolevVector.sum fun _ => SobolevVector.sum fun j =>
    (atom_sobolev l j (hpsUnit_norm hx)).scale _

private theorem orbitalSum_value (A : Blocks) {x : Space} (hx : x ≠ 0)
    (u : Configuration 1) : (orbitalSum A x).value s0 u = ↑(pairFn A x (u 0)) := by
  simp only [orbitalSum,sumForm,scaleForm,atom,Slater.single,factor_value _ _ (hpsUnit_norm hx),
    coeff,pairFn,geminal,basisPair_factor,Complex.ofReal_sum,Complex.ofReal_mul,mul_assoc]

def MergeH (A B R : Blocks) : Prop :=
  ∀ (l : Fin 3) (i j : Index l), entry R l i j =
    ∑ k : Index l, ∑ t : Index l, entry A l i k * entry H l k t * entry B l j t

private theorem orbital_atom (B : Blocks) (l : Fin 3) (k : Index l)
    {x z : Space} (hx : x ≠ 0) (hz : z ≠ 0) :
    localEnergy (atom l k (hpsUnit x)) (orbitalSum B z) s0 0 =
      ∑ j : Index l, ∑ t : Index l,
        coeff B l j t z * (4 * Real.pi * (1 / (2*(l.val:ℝ)+1) *
          legendre l.val ⟪hpsUnit x,hpsUnit z⟫_ℝ) * ((entry H l k t : ℝ) / D)) := by
  have hv := hpsUnit_norm hx
  have hw := hpsUnit_norm hz
  have ha := atom_sobolev l k hv
  have hb (m : Fin 3) (j t : Index m) :=
    (atom_sobolev m t hw).scale (coeff B m j t z)
  have hs (m : Fin 3) (j : Index m) := SobolevVector.sum (hb m j)
  have hs' (m : Fin 3) := SobolevVector.sum (hs m)
  rw [orbitalSum,local_sum_right ha hs']
  simp_rw [fun m => local_sum_right ha (hs m) s0 0, fun m j => local_sum_right ha (hb m j) s0 0,
    local_scale_right]
  rw [Finset.sum_eq_single l]
  · simp_rw [fun t => local_atom_same l k t hv hw]
  · intro m _ hne
    simp only [fun t => local_atom_ne k t hne.symm hv hw,mul_zero,Finset.sum_const_zero]
  · simp

theorem orbital_contraction {A B R : Blocks} (h : MergeH A B R) {x z : Space}
    (hx : x ≠ 0) (hz : z ≠ 0) :
    localEnergy (orbitalSum A x) (orbitalSum B z) s0 0 = 4 * Real.pi / D * pairFn R x z := by
  have hg := orbitalSum_sobolev B hz
  have ha (l : Fin 3) (i k : Index l) :=
    (atom_sobolev l k (hpsUnit_norm hx)).scale (coeff A l i k x)
  have hs (l : Fin 3) (i : Index l) := SobolevVector.sum (ha l i)
  have hs' (l : Fin 3) := SobolevVector.sum (hs l)
  rw [orbitalSum,local_sum hs' hg]
  simp_rw [fun l => local_sum (hs l) hg s0 0,fun l i => local_sum (ha l i) hg s0 0,
    local_scale,fun l k => orbital_atom B l k hx hz]
  rw [pairFn_expand R]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold coeff
  rw [h l i j]
  simp only [Int.cast_sum,Int.cast_mul,factor,zonal,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => ?_
  have hw : 0 < 2 * (l.val:ℝ)+1 := by positivity
  have hd := D_pos
  field_simp

def sectorTerm (A B : Blocks) := (term_spatial A B).choose

private theorem sectorTerm_sobolev (A B : Blocks) : SobolevVector (sectorTerm A B) :=
  (term_spatial A B).choose_spec.1

private theorem sectorTerm_value (A B : Blocks) (s : Spins 4) (x : Configuration 4) :
    (sectorTerm A B).value s x = ↑(productTerm A B x) :=
  (term_spatial A B).choose_spec.2 s x

private theorem three_ne :
    ∀ᵐ p : Configuration 3, p 0 ≠ 0 ∧ p 2 ≠ 0 := by
  have h (i : Fin 3) : ∀ᵐ p : Configuration 3, p i ≠ 0 :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin 3 => (volume : Measure Space)) i).ae (Measure.ae_ne volume 0)
  exact (h 0).and (h 2)

private theorem slice_term_value {A B : Blocks} (ha : SymmetricPairs A)
    {p : Configuration 3} (hp : p 0 ≠ 0) (x : Configuration 1) :
    (coreSlice (sectorTerm A B) s3 p).value s0 x =
      (scaleForm (pairFn B (p 1) (p 2)) (orbitalSum A (p 0))).value s0 x := by
  simp only [coreSlice,sectorTerm_value,scaleForm,orbitalSum_value A hp]
  change ((pairFn A (x 0) (p 0) * pairFn B (p 1) (p 2) : ℝ) : ℂ) = _
  rw [pairFn_symm ha, mul_comm, Complex.ofReal_mul]

private theorem slice_swap_value {C E : Blocks} (hc : SymmetricPairs C)
    {p : Configuration 3} (hp : p 2 ≠ 0) (x : Configuration 1) :
    (coreSlice (reindexForm downSwap (sectorTerm C E)) s3 p).value s0 x =
      (scaleForm (pairFn E (p 1) (p 0)) (orbitalSum C (p 2))).value s0 x := by
  simp only [coreSlice,reindexForm,sectorTerm_value,scaleForm,orbitalSum_value C hp]
  change ((pairFn C (x 0) (p 2) * pairFn E (p 1) (p 0) : ℝ) : ℂ) = _
  rw [pairFn_symm hc, mul_comm, Complex.ofReal_mul]

private theorem three_split {f : Configuration 3 → ℝ} (h : Integrable f) :
    (∫ x, f x) = ∫ p : Configuration 2, ∫ z : Space, f ![p 0,z,p 1] := by
  let e : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hp := (configurationReindex_preserving e).comp (configurationJoin_preserving 2 1)
  have hi := (hp.integrable_comp_emb ((configurationReindex e).toHomeomorph.measurableEmbedding.comp
    (configurationJoin 2 1).toHomeomorph.measurableEmbedding)).mpr h
  rw [← hp.integral_comp ((configurationReindex e).toHomeomorph.measurableEmbedding.comp
    (configurationJoin 2 1).toHomeomorph.measurableEmbedding) f]
  rw [Measure.volume_eq_prod] at hi ⊢
  refine (integral_prod _ hi).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [← one_coord (fun z => f ![p 0,z,p 1])]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  exact congrArg f (show configurationReindex e (configurationJoin 2 1 (p,q)) =
    ![p 0,q 0,p 1] by funext i; fin_cases i <;> rfl)

private theorem direct_three {B E R Q : Blocks} (hq : Merge B E Q) :
    (∫ y : Configuration 3, pairFn R (y 0) (y 0) * (pairFn B (y 1) (y 2) * pairFn E (y 1) (y 2))) =
      (4 * Real.pi/D * (traceSum R S : ℝ)) *
      ((4 * Real.pi/D)^2 * (traceSum Q S : ℝ)) := by
  rw [← (configurationJoin_preserving 1 2).integral_comp
    (configurationJoin 1 2).toHomeomorph.measurableEmbedding,Measure.volume_eq_prod]
  have h (p : Configuration 2) : ![p 0,p 1] = p := by funext i; fin_cases i <;> rfl
  change (∫ p : Configuration 1 × Configuration 2, pairFn R (p.1 0) (p.1 0) *
    (geminal B ![p.2 0,p.2 1] * geminal E ![p.2 0,p.2 1]) ∂volume.prod volume) = _
  simp_rw [h]
  rw [integral_prod_mul (fun x : Configuration 1 => pairFn R (x 0) (x 0))
    (fun y => geminal B y * geminal E y),one_coord (fun x => pairFn R x x),diagonal,
    pair_product_integral hq]

private theorem local_direct {A B C E R Q : Blocks}
    (ha : SymmetricPairs A) (hc : SymmetricPairs C)
    (hr : MergeH A C R) (hq : Merge B E Q) :
    localEnergy (sectorTerm A B) (sectorTerm C E) spins 0 =
      (4 * Real.pi/D)^4 * (traceSum R S : ℝ) * (traceSum Q S : ℝ) := by
  have hf := sectorTerm_sobolev A B
  have hg := sectorTerm_sobolev C E
  have e := (local_slices hf hg).2
  rw [e]
  have eq : (∫ y : Configuration 3, localEnergy (coreSlice (sectorTerm A B) s3 y)
      (coreSlice (sectorTerm C E) s3 y) s0 0) = (4*Real.pi/D) *
        ∫ y : Configuration 3, pairFn R (y 0) (y 0) * (pairFn B (y 1) (y 2) * pairFn E (y 1) (y 2)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [three_ne,hf.ae_coreSlice s3,hg.ae_coreSlice s3] with y hy hF hG
    rw [local_congr hF ((orbitalSum_sobolev A hy.1).scale _) (slice_term_value ha hy.1)
      hG ((orbitalSum_sobolev C hy.1).scale _) (slice_term_value hc hy.1) 0,
      local_scale,local_scale_right,orbital_contraction hr hy.1 hy.1]
    ring
  rw [eq,direct_three hq]
  ring

private theorem local_exchange {A B C E R Q P : Blocks}
    (ha : SymmetricPairs A) (hb : SymmetricPairs B) (hc : SymmetricPairs C)
    (he : SymmetricPairs E) (hr : MergeH A C R) (hq : Merge E B Q) (hp : Merge R Q P) :
    localEnergy (sectorTerm A B) (reindexForm downSwap (sectorTerm C E)) spins 0 =
      (4 * Real.pi/D)^4 * (traceSum P S : ℝ) := by
  have hf := sectorTerm_sobolev A B
  have hg := (sectorTerm_sobolev C E).reindex downSwap
  obtain ⟨hi,e⟩ := local_slices hf hg
  have eq : (fun y : Configuration 3 => localEnergy (coreSlice (sectorTerm A B) s3 y)
      (coreSlice (reindexForm downSwap (sectorTerm C E)) s3 y) s0 0) =ᵐ[volume]
      fun y => (4*Real.pi/D) * pairFn R (y 0) (y 2) *
        (pairFn E (y 0) (y 1) * pairFn B (y 2) (y 1)) := by
    filter_upwards [three_ne,hf.ae_coreSlice s3,hg.ae_coreSlice s3] with y hy hF hG
    rw [local_congr hF ((orbitalSum_sobolev A hy.1).scale _) (slice_term_value ha hy.1)
      hG ((orbitalSum_sobolev C hy.2).scale _) (slice_swap_value hc hy.2) 0,
      local_scale,local_scale_right,orbital_contraction hr hy.1 hy.2,
      pairFn_symm hb (y 1) (y 2),pairFn_symm he (y 1) (y 0)]
    ring
  rw [e,integral_congr_ae eq,three_split (hi.congr eq)]
  rw [show (4 * Real.pi / D)^4 = (4 * Real.pi / D)^2 * (4 * Real.pi / D)^2 by ring,
    mul_assoc,← pair_product_integral hp,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_two_ne] with p h
  change (∫ z : Space, 4*Real.pi/D * pairFn R (p 0) (p 1) *
    (pairFn E (p 0) z * pairFn B (p 1) z)) = _
  rw [integral_const_mul,contract_pair hq h.1 h.2]
  unfold pairFn
  rw [show ![p 0,p 1] = p by funext i; fin_cases i <;> rfl]
  ring

def sandH (A C : Blocks) := mm (mm A H) C

def EnergyChecks (A B C E : Blocks) : Prop :=
  MergeH A C (sandH A C) ∧ traceSum (sandH A C) S = tr (sand A C) H ∧
  Merge (sandH A C) (sand E B) (sand (sandH A C) (sand B E)) ∧
  traceSum (sand (sandH A C) (sand B E)) S = tr (sand (sand A E) (sand B C)) H

def singlePiece (A B C E : Blocks) :=
  4 * (localEnergy (sectorTerm A B) (sectorTerm C E) spins 0 -
    localEnergy (sectorTerm A B) (reindexForm downSwap (sectorTerm C E)) spins 0)

private theorem one_piece {A B C E : Blocks} (ha : small A) (hb : small B)
    (hc : small C) (he : small E) (h : EnergyChecks A B C E) :
    singlePiece A B C E = (4*Real.pi/D)^4 * ((piece A B C E).one : ℝ) := by
  rw [singlePiece,local_direct ha.symm hc.symm h.1 (mergeBase B E hb he).1,
    local_exchange ha.symm hb.symm hc.symm he.symm h.1 (mergeBase E B he hb).1 h.2.2.1,
    h.2.1, (mergeBase B E hb he).2,h.2.2.2]
  simp only [piece,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  ring

def plus (F G : FormVector 4) := sumForm ![F,G]

private theorem plus_sobolev {F G : FormVector 4}
    (hf : SobolevVector F) (hg : SobolevVector G) : SobolevVector (plus F G) := by
  apply SobolevVector.sum
  intro i
  fin_cases i
  · exact hf
  · exact hg

private theorem plus_value (F G : FormVector 4) (s : Spins 4) (x : Configuration 4) :
    (plus F G).value s x = F.value s x + G.value s x := by simp [plus,sumForm,Fin.sum_univ_two]

private theorem plus_local {F G H : FormVector 4} (hf : SobolevVector F) (hg : SobolevVector G)
    (hh : SobolevVector H) :
    localEnergy (plus F G) H spins 0 =
      localEnergy F H spins 0 + localEnergy G H spins 0 := by
  have h : ∀ i : Fin 2, SobolevVector (![F,G] i) := by
    intro i; fin_cases i
    · exact hf
    · exact hg
  rw [plus,local_sum h hh,Fin.sum_univ_two]
  rfl

private theorem local_plus {F G H : FormVector 4} (hf : SobolevVector F) (hg : SobolevVector G)
    (hh : SobolevVector H) :
    localEnergy H (plus F G) spins 0 =
      localEnergy H F spins 0 + localEnergy H G spins 0 := by
  rw [local_flip,plus_local hf hg hh,local_flip F H,local_flip G H]

private theorem one_expand :
    4 * localEnergy (unexchanged X Y) liAnion spins 0 =
      singlePiece X Y X Y + singlePiece X Y Y X + singlePiece Y X X Y + singlePiece Y X Y X := by
  let F := sectorTerm X Y
  let G := sectorTerm Y X
  let U := reindexForm downSwap F
  let V := reindexForm downSwap G
  let A := plus F G
  let B := plus A (scaleForm (-1) (plus U V))
  have hf := sectorTerm_sobolev X Y
  have hg := sectorTerm_sobolev Y X
  have hu := hf.reindex downSwap
  have hv := hg.reindex downSwap
  have ha : SobolevVector A := plus_sobolev hf hg
  have hb : SobolevVector B := plus_sobolev ha ((plus_sobolev hu hv).scale _)
  have e (x : Configuration 4) : (unexchanged X Y).value spins x = A.value spins x := by
    simp only [A,plus_value,F,G,sectorTerm_value,unexchanged_value,pairProduct,Complex.ofReal_add]
    rfl
  have e' (x : Configuration 4) : liAnion.value spins x = B.value spins x := by
    simp only [liAnion,trial_value,amplitude,B,plus_value,scaleForm,← e,U,V,
      reindexForm,downSwap,Equiv.symm_swap,F,G,sectorTerm_value,unexchanged_value]
    change ((T x - Tx x : ℝ) : ℂ) = (T x : ℂ) + ((-1:ℝ) : ℂ) *
      ((productTerm X Y (x ∘ downSwap) : ℂ) + (productTerm Y X (x ∘ downSwap) : ℂ))
    have h : Tx x = productTerm X Y (x ∘ downSwap) + productTerm Y X (x ∘ downSwap) := rfl
    rw [h]
    push_cast
    ring
  rw [local_congr (F := unexchanged X Y) (F' := liAnion) spatial_T.choose_spec.1 ha e
    (trial_vector X Y) hb e' 0]
  unfold B
  rw [local_plus ha ((plus_sobolev hu hv).scale _) ha,local_scale_right]
  unfold A
  rw [plus_local hf hg ha,plus_local hf hg (plus_sobolev hu hv),
    local_plus hf hg hf,local_plus hf hg hg,local_plus hu hv hf,local_plus hu hv hg]
  unfold singlePiece
  ring

private theorem one_eval
    (h : EnergyChecks X Y X Y ∧ EnergyChecks X Y Y X ∧ EnergyChecks Y X X Y ∧ EnergyChecks Y X Y X) :
    4 * localEnergy (unexchanged X Y) liAnion spins 0 = (4 * Real.pi/D)^4 * (one : ℝ) := by
  have hx : small X := Or.inl rfl
  have hy : small Y := Or.inr rfl
  rw [one_expand,one_piece hx hy hx hy h.1,one_piece hx hy hy hx h.2.1,
    one_piece hy hx hx hy h.2.2.1,one_piece hy hx hy hx h.2.2.2,one,total_expand]
  simp only [Int.cast_add,mul_add]

theorem numerator_of_checks
    (hp : PieceChecks X Y X Y ∧ PieceChecks X Y Y X ∧ PieceChecks Y X X Y ∧ PieceChecks Y X Y X)
    (he : EnergyChecks X Y X Y ∧ EnergyChecks X Y Y X ∧ EnergyChecks Y X X Y ∧ EnergyChecks Y X Y X) :
    sectorBilinear 3 (unexchanged X Y) liAnion spins =
      (4 * Real.pi)^4 * (numerator : ℝ) / (D : ℝ)^4 := by
  rw [one_and_repulsion,one_eval he,repulsion_eval hp,numerator]
  simp only [Int.cast_add,div_pow]
  ring

/- Each signed contraction is checked in nine angular blocks. The following
   integers are witnesses only. Each equality is computed from the orbitals,
   the angular coefficients and the two radial recurrences in the kernel. -/

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
theorem checkW_X_X : WExact X X := by
  have h00 : evalBlock X X 0 0 =
      10967228891546935175669186960481151663015651002512144227002036851968574182189459530470890468127291583805804885136784949347572157963920192079916087661253623808000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalBlock X X 0 1 =
      -155211757971358706431511323948349697527974477612181999372600882736474282363150126026216617793603876814314540698207562439380559059070659645839029788230394314752000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalBlock X X 0 2 =
      -19706842653285847293077632742489724127670105225678721777434979485296124238549254134339453211150165748637975838353203797806058344232450048174455694764063850496000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalBlock X X 1 0 =
      -155211757971358706431511323948349697527974477612181999372600882736474282363150126026216617793603876814314540698207562439380559059070659645839029788230394314752000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalBlock X X 1 1 =
      21741352520070046860876910877094039043614025011104252647130457344503561200059643466178648816560976576810873473799103995932168328199662764545035706346185424896000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalBlock X X 1 2 =
      2130299784186360456261836524821011253309717847773863631099031881882640339429541820965212875124342310797280381296162278092709601960462826168347236805958959104000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalBlock X X 2 0 =
      -19706842653285847293077632742489724127670105225678721777434979485296124238549254134339453211150165748637975838353203797806058344232450048174455694764063850496000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalBlock X X 2 1 =
      2130299784186360456261836524821011253309717847773863631099031881882640339429541820965212875124342310797280381296162278092709601960462826168347236805958959104000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalBlock X X 2 2 =
      1177373119588081484616413154011968966540051961587811320981476437511054915856191350996254065442610983786493367898079232000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [WExact, evalW_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
theorem checkW_X_XYY : WExact X (sand (sand X Y) Y) := by
  have h00 : evalBlock X (sand (sand X Y) Y) 0 0 =
      282494743207081412966683942749657501482763634320752773241669696952792780594617042642769378101197037652849239979488107312508963202078638469670922126591705533199899324512744457021005241166762607768350860638787053489204147444654043616143583330120881257159676290662400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalBlock X (sand (sand X Y) Y) 0 1 =
      -268431772930537379340492828070671803883819708816008847503719682540986516168511067244928859927177172293274049237126916972757995398905221835056870335900329561507067119983384464235493732499818562832622918448930449730071426897222036586618574317045499694618212606935040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalBlock X (sand (sand X Y) Y) 0 2 =
      -449594950310600930284458891793117240340874214304469311250006850791580186580709890725711288718959469078064596098640722429188668577699622076459955267997641198681227094827155266958299618877838279022338723238414436375186860980935231450685092166713145819136000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalBlock X (sand (sand X Y) Y) 1 0 =
      -3585267548176279250409454972899646005199642685350017004989885768328084929161108976086345126318324774160144390750520828437960126764864158918696827287883210533776193110299489110269346593603054127155681940309203158922226916933817866698121502884293987122255001498419200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalBlock X (sand (sand X Y) Y) 1 1 =
      44987386576822715824328251227061316796779023177457798819202020036570448286894127846236809717414884841633904130155378946326446401379238177514911373185117517013275922518247469661144151446566032143646071314694997216342727069706718127539894107668219315306879317442560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalBlock X (sand (sand X Y) Y) 1 2 =
      56306218429644209143602809089491507994170714696112020159221295682809839774788235125885749345941283466952309595427907020963587055845321628021558311465355899788919972753659603854528895251055317367204415062322156781301029717797648401536387180112237297664000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalBlock X (sand (sand X Y) Y) 2 0 =
      -471041911449609493976289513282983433335303902642581911146184253115883201472668452766796217336998544313197470538203628710435456171884756979918591023550409997606833164674459764558026619278634521881493562315322158949918453192124899571223197509413756167214115428761600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalBlock X (sand (sand X Y) Y) 2 1 =
      4284847565854993415860786801180209978190045951082729430916144730473054574637488520097066654883906328343356104306694016011529488131866877912156741555882268467847350408191891408116091517104113445858771325127629767823844187274923584716711227907163004193569819852800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalBlock X (sand (sand X Y) Y) 2 2 =
      32514268139137733463282353759615387650801242149380879239748279171743759686890303344136709024959504091021856072668681284673857395820626804810323203085650800423568155597627807231371038948149186084626694388908967329792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [WExact, evalW_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
theorem checkW_XY_XY : WExact (sand X Y) (sand X Y) := by
  have h00 : evalBlock (sand X Y) (sand X Y) 0 0 =
      83264472175178813871924795475020126526585712741028892039779713629352188636753356544233460602861351182353594263578144930251302568772480023134112910076583450221596337409870374832536441418681284729139888230657441873298022447112171848513914964052608074583861152972800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalBlock (sand X Y) (sand X Y) 0 1 =
      83654085985146576777657775628594262402692917971071881795936036151744570460083665256444664846398288536021933788986991668090570649826426967445691167905791055660032615891212540979630115809358422757296680696080725936251947988110812147412439801984079071464459190927360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalBlock (sand X Y) (sand X Y) 0 2 =
      -33710141298770698312083933848885709624496727902641336886682712981966423586212808392155248659764239397886793334102679853987502227634365631820648391228331078419540994308384836356068095640217588455319016737054063331208761975698219007381447300617319207439171584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalBlock (sand X Y) (sand X Y) 1 0 =
      83654085985146576777657775628594262402692917971071881795936036151744570460083665256444664846398288536021933788986991668090570649826426967445691167905791055660032615891212540979630115809358422757296680696080725936251947988110812147412439801984079071464459190927360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalBlock (sand X Y) (sand X Y) 1 1 =
      9237361912371104718426800070680958874046628564437652722292742013960104102612584972872866018902174047893437635467791091324177534165098473965640127992175451390069823753583994729410448341702379862872665843023832901170352994386912206659349097120580909182966824960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalBlock (sand X Y) (sand X Y) 1 2 =
      -1129913239507316681109873807787482710432485393817711155910659075810706452008736176222135066598348049271156422883606340459008253702364706941840683625620523608670596587255266899241151967573521690986370697947259429810936657915391109053310184772772562993152000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalBlock (sand X Y) (sand X Y) 2 0 =
      -33710141298770698312083933848885709624496727902641336886682712981966423586212808392155248659764239397886793334102679853987502227634365631820648391228331078419540994308384836356068095640217588455319016737054063331208761975698219007381447300617319207439171584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalBlock (sand X Y) (sand X Y) 2 1 =
      -1129913239507316681109873807787482710432485393817711155910659075810706452008736176222135066598348049271156422883606340459008253702364706941840683625620523608670596587255266899241151967573521690986370697947259429810936657915391109053310184772772562993152000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalBlock (sand X Y) (sand X Y) 2 2 =
      26363100016279340805437888590509287685399436578313981378436637220913060654070926885061058292573024315207250962320146396237734843279311773868527532723901572394869726148739619085486159810420982686550754114425575178240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [WExact, evalW_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
theorem checkJ_XX_YY : JExact (sand X X) (sand Y Y) := by
  have h00 : evalDirectBlock (sand X X) (sand Y Y) 0 0 =
      359097271887263002155995499965802180434897682517635030984504099169886371125962084979122836996121969600302831995531541294349706739788345484917446180694212725075802844664115760560515844276355907199228807278802424352596565087976755671251628507052185647348333181665280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalDirectBlock (sand X X) (sand Y Y) 0 1 =
      44755644421910753950302814663232932126090900497537240879811139605847735458426027996338508089772549083696030964728866505632589730979403883441085455087960747778229642744155211680839779972128359422570784283481652370758821316171208759242453295644586604522454741961146368000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalDirectBlock (sand X X) (sand Y Y) 0 2 =
      822695683761787770524914960242338120406405467412063102145103546409100282008400139946963233058471564286169345408658102136741493216334325695331832833940019606768672058340877177879771720646675111565599787162054362526922204182391531532442535158783431960342560768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalDirectBlock (sand X X) (sand Y Y) 1 0 =
      640361916237774584898888971046742944460731948976070763588573595720575041056673954259560089523335301341572514304205752787182856480530339659740248747876713262832865668976036597558642275842701482801320072828822920829104521926671286043436207405294225223124624372400128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalDirectBlock (sand X X) (sand Y Y) 1 1 =
      79798827120336932815297661935464256504641608931686626993739059107316933530489379394143439202513831758732875276947599334492529525388111490457234444804931695379208276076429112027936059018292664846216610196587240851115949587505605082929726914175294155390342962085888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalDirectBlock (sand X X) (sand Y Y) 1 2 =
      1464430723972682649896517424862659869256224388885813502322431098660000585218611762388221655866991786081148473476355830026618248121332002773367722946685951183322097660519984054885000821169741701983347213080947993256718531664111009232116480349033701826363392000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalDirectBlock (sand X X) (sand Y Y) 2 0 =
      33718145340094448469669577787437849517365809554342736386098942321930345635144844507042696910993238948427296447216767346280507440503374748439542811824758291776408014019571460099460162442654085142492772897159811697912451572362625775214985263133501498426196702003200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalDirectBlock (sand X X) (sand Y Y) 2 1 =
      4201528703446317837739020087715852272626235117554549860670047516426673618530953884937146109600054502609901956050960667392866268390435934188548648501163582901516765462084638890220756836618411358523486252121302718184471500706520163483670985537772859689032640102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalDirectBlock (sand X X) (sand Y Y) 2 2 =
      77029601121804805653355381725695195630840373126346189862670775304414685556461781594498579728353270796199082965850379755263848942517518039851929529861010203997181025485436562871694401713370445592967209326954120478720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [JExact, evalJ_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
theorem checkW_X_Y : WExact X Y := by
  have h00 : evalBlock X Y 0 0 =
      35754789137593563865312231263589962815616113323505177914702900280545751241044220317104269825939611151623162779244285284440190740572745192968469769208463360000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalBlock X Y 0 1 =
      -5085094313339069175310701242389128961756817457619043935080973490981352893626679693575589379867698724167789180045135321238180869425324975289375469745733212569600000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalBlock X Y 0 2 =
      131135006425023130992949057921571007754682514412301953004406286836732027122520531069275782502395133450360096167304084859706477888363009129550230315566366720000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalBlock X Y 1 0 =
      -826054549553175947451827059175967384942081087844304313607231693557149732227458896786179637045856790337175083444411627856644594050570817909483300149373435904000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalBlock X Y 1 1 =
      956173995590236634368977926264506055165868284584386490797395697728341131764529635418444359797510544975799796614963841167979942290624856614592619749730313830400000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalBlock X Y 1 2 =
      -17341847399810924199695793919278427110232816625992094116840892412790551577693038882795168815486925255277420262423558823144913946360329371014282240883425280000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalBlock X Y 2 0 =
      -146182185585649835030139921804718719821451747013739477543000966366439561872763018285000138120652056692270548990546945068518761759432317337349661826788360192000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalBlock X Y 2 1 =
      117721811860642010234288645503755857939282099718305922922007626076702541728756597635370340882077342688497654803238534721431595620139333516804555122273157120000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalBlock X Y 2 2 =
      -10260413077404174993234864924593482414724069246042072796693476811489099049360919438986014535317759218870970229771468800000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [WExact, evalW_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
theorem checkW_X_YYX : WExact X (sand (sand Y Y) X) := by
  have h00 : evalBlock X (sand (sand Y Y) X) 0 0 =
      282494743207081412966683942749657501482763634320752773241669696952792780594617042642769378101197037652849239979488107312508963202078638469670922126591705533199899324512744457021005241166762607768350860638787053489204147444654043616143583330120881257159676290662400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalBlock X (sand (sand Y Y) X) 0 1 =
      -268431772930537379340492828070671803883819708816008847503719682540986516168511067244928859927177172293274049237126916972757995398905221835056870335900329561507067119983384464235493732499818562832622918448930449730071426897222036586618574317045499694618212606935040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalBlock X (sand (sand Y Y) X) 0 2 =
      -449594950310600930284458891793117240340874214304469311250006850791580186580709890725711288718959469078064596098640722429188668577699622076459955267997641198681227094827155266958299618877838279022338723238414436375186860980935231450685092166713145819136000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalBlock X (sand (sand Y Y) X) 1 0 =
      -3585267548176279250409454972899646005199642685350017004989885768328084929161108976086345126318324774160144390750520828437960126764864158918696827287883210533776193110299489110269346593603054127155681940309203158922226916933817866698121502884293987122255001498419200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalBlock X (sand (sand Y Y) X) 1 1 =
      44987386576822715824328251227061316796779023177457798819202020036570448286894127846236809717414884841633904130155378946326446401379238177514911373185117517013275922518247469661144151446566032143646071314694997216342727069706718127539894107668219315306879317442560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalBlock X (sand (sand Y Y) X) 1 2 =
      56306218429644209143602809089491507994170714696112020159221295682809839774788235125885749345941283466952309595427907020963587055845321628021558311465355899788919972753659603854528895251055317367204415062322156781301029717797648401536387180112237297664000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalBlock X (sand (sand Y Y) X) 2 0 =
      -471041911449609493976289513282983433335303902642581911146184253115883201472668452766796217336998544313197470538203628710435456171884756979918591023550409997606833164674459764558026619278634521881493562315322158949918453192124899571223197509413756167214115428761600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalBlock X (sand (sand Y Y) X) 2 1 =
      4284847565854993415860786801180209978190045951082729430916144730473054574637488520097066654883906328343356104306694016011529488131866877912156741555882268467847350408191891408116091517104113445858771325127629767823844187274923584716711227907163004193569819852800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalBlock X (sand (sand Y Y) X) 2 2 =
      32514268139137733463282353759615387650801242149380879239748279171743759686890303344136709024959504091021856072668681284673857395820626804810323203085650800423568155597627807231371038948149186084626694388908967329792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [WExact, evalW_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
theorem checkW_XX_YY : WExact (sand X X) (sand Y Y) := by
  have h00 : evalBlock (sand X X) (sand Y Y) 0 0 =
      252924701244569691017325638291647232121748956194676348667735929501362339384073093830606526906075663334462706147931710182131052899222883167944012867332327549615316165618598652897282989443685309284667238805108092426772017124823014462017812226161751179336482606284800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalBlock (sand X X) (sand Y Y) 0 1 =
      11612394738822270512300360196419968730626800080633903507822901438987351354704077914747601026486878245997244279693379871296020153547222382629220262721725044209071892774991890525707262322561333559632851461941908564677647208272524167562602904424063095615806495396986880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalBlock (sand X X) (sand Y Y) 0 2 =
      166714689888555032196443250258409906230710627182303035779825427633175620714424657882959843634113051165735096165123432029641803233437674722370695414664333223563409729231837330817402308833561132519673660319610086367382621114909530029226705877740570389910650880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalBlock (sand X X) (sand Y Y) 1 0 =
      112848111522504320211264912032146907726564827340060914996012627395869607342872675358820161166850681700007527491752007026095339978783147654255659336761005004411909823961341415095041774163813137570822656065956141475720166083128883329168733957887884202959471881748480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalBlock (sand X X) (sand Y Y) 1 1 =
      38145413851423264726930815998978012075307194685158990210814139833019599461371419015570157116592153900258381367591229710524932285537313729883592626860736356442218751833275106136329537962797911890629197050601205157071235358037316317025030967692203300263894796206080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalBlock (sand X X) (sand Y Y) 1 2 =
      373447261776530903350587876512811718804814712996891650950125986156622844603032843492156269273418954317485174157736777973184825532351420316200521531112531079270752656163633253212859244997900520075178530668821463400090365819284412006348069555725428032798720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalBlock (sand X X) (sand Y Y) 2 0 =
      2848734113702938724347184075654621416786487737230321359939642332466942158310408114027370155206827815674495215293958132176761814571199487404804104848149971696276725381278666169257971416094839283598360204659579096143517130350998920941068513553650816011009523712000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalBlock (sand X X) (sand Y Y) 2 1 =
      622107377312135811274920065445881403731904124057985921260296026042179210358409450345897200855720644928672876470085787109878330924479018220977912786733387661745481794700191113887382793666614058905965485699400958255138289462206242339184077469899244427840323584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalBlock (sand X X) (sand Y Y) 2 2 =
      34372094990026575556430588363122526819697012508593539499890630966305749112299661700246600895585609232267019193381999506330679296997592070257018347030422388426658144855285451739684856232591145778003883863727954460672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [WExact, evalW_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
theorem checkJ_XY_YX : JExact (sand X Y) (sand Y X) := by
  have h00 : evalDirectBlock (sand X Y) (sand Y X) 0 0 =
      35103057146514838252433870713462368402331023062039160208181107982920277305868999463745119661250212129500653238658276077948286047975635130983498351992161989717240766486964686039736442649244615045263014983220284077854959536752466003940307962136925091089434542080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalDirectBlock (sand X Y) (sand Y X) 0 1 =
      974148559599522506404016435481743803669137129952552567519025694492894810980803200636577969596939127317826580686779625609379081492859225990013396827744120224213560646726796739064380868694351647390118219831732888270080659329577703611443730894867605080427196317696000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalDirectBlock (sand X Y) (sand Y X) 0 2 =
      -8510855565104142715999246512847137916999253717466107570059959270480928919894550867835954856700588260293927585262180658463565003189381792919792776010397414177387339899985791740797175657702217581170798709525804949842384338722234920959618556018166169969518182400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalDirectBlock (sand X Y) (sand Y X) 1 0 =
      974148559599522506404016435481743803669137129952552567519025694492894810980803200636577969596939127317826580686779625609379081492859225990013396827744120224213560646726796739064380868694351647390118219831732888270080659329577703611443730894867605080427196317696000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalDirectBlock (sand X Y) (sand Y X) 1 1 =
      27349297763531218280794195369330425583106544697476040143582894789195506507988146395752033416280503219424311742841295250208589375035482506769436294852897182461489942528931933019172480648602452757556993854141575318654206272922827578818076250590071879186251776000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalDirectBlock (sand X Y) (sand Y X) 1 2 =
      -234945301813845063818080855931520147064333046502098213436216667012529847187708805807512978317251871436890807831870954822927923839696985998375918788384893782229497835182775697882774060693604816397575160453481765855018252715768028120349761221695320044339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalDirectBlock (sand X Y) (sand Y X) 2 0 =
      -8510855565104142715999246512847137916999253717466107570059959270480928919894550867835954856700588260293927585262180658463565003189381792919792776010397414177387339899985791740797175657702217581170798709525804949842384338722234920959618556018166169969518182400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalDirectBlock (sand X Y) (sand Y X) 2 1 =
      -234945301813845063818080855931520147064333046502098213436216667012529847187708805807512978317251871436890807831870954822927923839696985998375918788384893782229497835182775697882774060693604816397575160453481765855018252715768028120349761221695320044339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalDirectBlock (sand X Y) (sand Y X) 2 2 =
      2220837524013632251799363762024681538507117291604475820788494521616930275543015821550232336217588124512913497578286621561988297630206920371240151907835735469655191354163713264322634417266943050187511246569634529280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [JExact, evalJ_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
theorem checkW_Y_X : WExact Y X := by
  have h00 : evalBlock Y X 0 0 =
      35754789137593563865312231263589962815616113323505177914702900280545751241044220317104269825939611151623162779244285284440190740572745192968469769208463360000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalBlock Y X 0 1 =
      -826054549553175947451827059175967384942081087844304313607231693557149732227458896786179637045856790337175083444411627856644594050570817909483300149373435904000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalBlock Y X 0 2 =
      -146182185585649835030139921804718719821451747013739477543000966366439561872763018285000138120652056692270548990546945068518761759432317337349661826788360192000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalBlock Y X 1 0 =
      -5085094313339069175310701242389128961756817457619043935080973490981352893626679693575589379867698724167789180045135321238180869425324975289375469745733212569600000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalBlock Y X 1 1 =
      956173995590236634368977926264506055165868284584386490797395697728341131764529635418444359797510544975799796614963841167979942290624856614592619749730313830400000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalBlock Y X 1 2 =
      117721811860642010234288645503755857939282099718305922922007626076702541728756597635370340882077342688497654803238534721431595620139333516804555122273157120000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalBlock Y X 2 0 =
      131135006425023130992949057921571007754682514412301953004406286836732027122520531069275782502395133450360096167304084859706477888363009129550230315566366720000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalBlock Y X 2 1 =
      -17341847399810924199695793919278427110232816625992094116840892412790551577693038882795168815486925255277420262423558823144913946360329371014282240883425280000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalBlock Y X 2 2 =
      -10260413077404174993234864924593482414724069246042072796693476811489099049360919438986014535317759218870970229771468800000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [WExact, evalW_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
theorem checkW_Y_XXY : WExact Y (sand (sand X X) Y) := by
  have h00 : evalBlock Y (sand (sand X X) Y) 0 0 =
      83239756696208935718744795814814188248938169563960990813056724944427470177568121955839411860479501262143051554042001157592088110046224316357070264096944388054652976077152615966340862267622849398234818966156573507260555124523287827334325450063329722419851663769600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalBlock Y (sand (sand X X) Y) 0 1 =
      -3887486964936303774164993167470339277053166544238300552797147994406759742695511046795156696277146008569583898766909750659712725148221654744709096185501846991788459397488141465457821858721811005683662707382993467045449935960110371898612287049223146563306352803840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalBlock Y (sand (sand X X) Y) 0 2 =
      191311402689995877374522161892870806087152436805487858682056470345483873756681919019538677373582674631917015973506886064572590035627533467564108525431407895549039586488851279779988372219730006259256937061039929093632734765246828366835497899880159861800960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalBlock Y (sand (sand X X) Y) 1 0 =
      -7446146017933234753391931583042645160903720938039150928775492577148380543970694964186324053725481140107920783869642708380422885996447440123907405762366537978433929025358115696156464407927735346229352843147697357605735630888158239975513221733058085038137773979074560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalBlock Y (sand (sand X X) Y) 1 1 =
      9436376710432074875216242998502447018800571468573815097188062871580981113892899397098127543075917119464220697566246412565724029341894693953373937547571401296951689248767066552814692616240841975670319558408536329517821076261079485213672344030812719341731598827520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalBlock Y (sand (sand X X) Y) 1 2 =
      -196683456954180804847843283267606029930561963574836205646606501913680398752004481348967365139366942437064108995406297454289477050238170341437554052687616983663399156845933856744576490772474518725294613826807131128749184821181358006913687524208400767385600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalBlock Y (sand (sand X X) Y) 2 0 =
      -8955443783122220192200253945714522191352144683441330087075479744834816300445598087602384202879472844109340394588916501988404445480481802491041856621426828190347873504191719596933566091825893627291347259565523079893573193421933089023428051938440806156109611008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalBlock Y (sand (sand X X) Y) 2 1 =
      -1634231811433140387534869848297589882872110724557820565125675738842666285898638254696906894680929628576866392504774765349512191065783086795072453572376268091072015592684756457266742396142500744464673203205800018406680086253504789253147392690819074237661184000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalBlock Y (sand (sand X X) Y) 2 2 =
      25247463908673432846229278551941427294708227462758762870339920311498256521605227604744967227743993977256878259332284867662325606551960817697551416466645552059306517365740894730636349479858582327367844875344749264896000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [WExact, evalW_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
theorem checkW_YY_XX : WExact (sand Y Y) (sand X X) := by
  have h00 : evalBlock (sand Y Y) (sand X X) 0 0 =
      252924701244569691017325638291647232121748956194676348667735929501362339384073093830606526906075663334462706147931710182131052899222883167944012867332327549615316165618598652897282989443685309284667238805108092426772017124823014462017812226161751179336482606284800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalBlock (sand Y Y) (sand X X) 0 1 =
      112848111522504320211264912032146907726564827340060914996012627395869607342872675358820161166850681700007527491752007026095339978783147654255659336761005004411909823961341415095041774163813137570822656065956141475720166083128883329168733957887884202959471881748480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalBlock (sand Y Y) (sand X X) 0 2 =
      2848734113702938724347184075654621416786487737230321359939642332466942158310408114027370155206827815674495215293958132176761814571199487404804104848149971696276725381278666169257971416094839283598360204659579096143517130350998920941068513553650816011009523712000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalBlock (sand Y Y) (sand X X) 1 0 =
      11612394738822270512300360196419968730626800080633903507822901438987351354704077914747601026486878245997244279693379871296020153547222382629220262721725044209071892774991890525707262322561333559632851461941908564677647208272524167562602904424063095615806495396986880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalBlock (sand Y Y) (sand X X) 1 1 =
      38145413851423264726930815998978012075307194685158990210814139833019599461371419015570157116592153900258381367591229710524932285537313729883592626860736356442218751833275106136329537962797911890629197050601205157071235358037316317025030967692203300263894796206080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalBlock (sand Y Y) (sand X X) 1 2 =
      622107377312135811274920065445881403731904124057985921260296026042179210358409450345897200855720644928672876470085787109878330924479018220977912786733387661745481794700191113887382793666614058905965485699400958255138289462206242339184077469899244427840323584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalBlock (sand Y Y) (sand X X) 2 0 =
      166714689888555032196443250258409906230710627182303035779825427633175620714424657882959843634113051165735096165123432029641803233437674722370695414664333223563409729231837330817402308833561132519673660319610086367382621114909530029226705877740570389910650880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalBlock (sand Y Y) (sand X X) 2 1 =
      373447261776530903350587876512811718804814712996891650950125986156622844603032843492156269273418954317485174157736777973184825532351420316200521531112531079270752656163633253212859244997900520075178530668821463400090365819284412006348069555725428032798720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalBlock (sand Y Y) (sand X X) 2 2 =
      34372094990026575556430588363122526819697012508593539499890630966305749112299661700246600895585609232267019193381999506330679296997592070257018347030422388426658144855285451739684856232591145778003883863727954460672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [WExact, evalW_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
theorem checkJ_YX_XY : JExact (sand Y X) (sand X Y) := by
  have h00 : evalDirectBlock (sand Y X) (sand X Y) 0 0 =
      35103057146514838252433870713462368402331023062039160208181107982920277305868999463745119661250212129500653238658276077948286047975635130983498351992161989717240766486964686039736442649244615045263014983220284077854959536752466003940307962136925091089434542080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalDirectBlock (sand Y X) (sand X Y) 0 1 =
      974148559599522506404016435481743803669137129952552567519025694492894810980803200636577969596939127317826580686779625609379081492859225990013396827744120224213560646726796739064380868694351647390118219831732888270080659329577703611443730894867605080427196317696000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalDirectBlock (sand Y X) (sand X Y) 0 2 =
      -8510855565104142715999246512847137916999253717466107570059959270480928919894550867835954856700588260293927585262180658463565003189381792919792776010397414177387339899985791740797175657702217581170798709525804949842384338722234920959618556018166169969518182400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalDirectBlock (sand Y X) (sand X Y) 1 0 =
      974148559599522506404016435481743803669137129952552567519025694492894810980803200636577969596939127317826580686779625609379081492859225990013396827744120224213560646726796739064380868694351647390118219831732888270080659329577703611443730894867605080427196317696000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalDirectBlock (sand Y X) (sand X Y) 1 1 =
      27349297763531218280794195369330425583106544697476040143582894789195506507988146395752033416280503219424311742841295250208589375035482506769436294852897182461489942528931933019172480648602452757556993854141575318654206272922827578818076250590071879186251776000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalDirectBlock (sand Y X) (sand X Y) 1 2 =
      -234945301813845063818080855931520147064333046502098213436216667012529847187708805807512978317251871436890807831870954822927923839696985998375918788384893782229497835182775697882774060693604816397575160453481765855018252715768028120349761221695320044339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalDirectBlock (sand Y X) (sand X Y) 2 0 =
      -8510855565104142715999246512847137916999253717466107570059959270480928919894550867835954856700588260293927585262180658463565003189381792919792776010397414177387339899985791740797175657702217581170798709525804949842384338722234920959618556018166169969518182400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalDirectBlock (sand Y X) (sand X Y) 2 1 =
      -234945301813845063818080855931520147064333046502098213436216667012529847187708805807512978317251871436890807831870954822927923839696985998375918788384893782229497835182775697882774060693604816397575160453481765855018252715768028120349761221695320044339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalDirectBlock (sand Y X) (sand X Y) 2 2 =
      2220837524013632251799363762024681538507117291604475820788494521616930275543015821550232336217588124512913497578286621561988297630206920371240151907835735469655191354163713264322634417266943050187511246569634529280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [JExact, evalJ_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

end RealLiAnionIntegrals
end
end AtomicIonization.Unconditional
