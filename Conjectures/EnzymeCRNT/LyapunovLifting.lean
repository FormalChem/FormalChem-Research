import Conjectures.EnzymeCRNT.CycleNetwork
import Conjectures.EnzymeCRNT.MatrixLifting

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Conjectures.EnzymeCRNT.LyapunovLifting

open Chemlib.Kinetics CycleNetwork MatrixLifting
open scoped Matrix

noncomputable section

variable {m r : ℕ}

/-- Positive equilibrium data with a coercive Lyapunov derivative and a positive direction. -/
def HasCycleLyapunovWitness (hm : 0 < m) (σ : Fin m → Option (Fin r)) : Prop :=
  ∃ (k : Rates (CycleRxn m)) (xStar : State m r) (P : Matrix (RedIdx m) (RedIdx m) ℝ),
    PosRates k ∧ (cycleNetwork m r hm σ).IsPosEquilibrium k xStar ∧
    IsLyapunovWitness (reducedJacobian hm σ k xStar) P

private structure EquilibriumData (m r : ℕ) where
  x : Fin m → ℝ
  e : Fin r → ℝ
  lam : ℝ
  km : Fin m → ℝ
  kc : Fin m → ℝ
  x_pos : ∀ i, 0 < x i
  e_pos : ∀ a, 0 < e a
  lam_pos : 0 < lam
  km_pos : ∀ i, 0 < km i
  kc_pos : ∀ i, 0 < kc i

private def EquilibriumData.rates (d : EquilibriumData m r) (σ : Fin m → Option (Fin r)) :=
  fromEquilibriumRates σ d.x d.e d.lam d.km d.kc

private def EquilibriumData.state (d : EquilibriumData m r) :=
  fromEquilibriumState d.x d.e d.lam d.kc

private def EquilibriumData.flux (d : EquilibriumData m r) (i : Fin m) :=
  (d.km i + d.kc i) * (d.lam / d.kc i)

private theorem EquilibriumData.rates_pos (d : EquilibriumData m r)
    (σ : Fin m → Option (Fin r)) : PosRates (d.rates σ) :=
  fromEquilibriumRates_pos σ _ _ _ _ _ d.x_pos d.e_pos d.lam_pos d.km_pos d.kc_pos

private theorem EquilibriumData.isEquilibrium (d : EquilibriumData m r)
    (hm : 0 < m) (σ : Fin m → Option (Fin r)) :
    (cycleNetwork m r hm σ).IsPosEquilibrium (d.rates σ) d.state :=
  fromEquilibriumRates_isPosEquilibrium hm σ _ _ _ _ _ d.x_pos d.e_pos d.lam_pos d.kc_pos

private theorem witness_of_data {hm : 0 < m} {σ : Fin m → Option (Fin r)}
    (d : EquilibriumData m r) {P : Matrix (RedIdx m) (RedIdx m) ℝ}
    (h : IsLyapunovWitness (reducedJacobian hm σ (d.rates σ) d.state) P) :
    HasCycleLyapunovWitness hm σ :=
  ⟨d.rates σ, d.state, P, d.rates_pos σ, d.isEquilibrium hm σ, h⟩

private theorem data_of_witness {hm : 0 < m} {σ : Fin m → Option (Fin r)}
    (h : HasCycleLyapunovWitness hm σ) :
    ∃ (d : EquilibriumData m r) (P : Matrix (RedIdx m) (RedIdx m) ℝ),
      IsLyapunovWitness (reducedJacobian hm σ (d.rates σ) d.state) P := by
  obtain ⟨k, u, P, hk, hu, hP⟩ := h
  let q (i : Fin m) := k (.cat i) * u (.cmp i)
  have hcmp (i : Fin m) : complexFlux σ k u i = 0 := by
    rw [← massActionVF_cmp hm]
    exact congrFun hu.2 (.cmp i)
  have hnext (i : Fin m) : q (nextIdx hm i) = q i := by
    have hs := congrFun hu.2 (.sub (nextIdx hm i))
    rw [massActionVF_sub, prevIdx_nextIdx] at hs
    have hc := hcmp (nextIdx hm i)
    rw [complexFlux, add_mul] at hc
    change _ = (0 : ℝ) at hs
    dsimp [q]
    linarith
  have hconstant (n : ℕ) (hn : n < m) : q ⟨n, hn⟩ = q (firstIdx hm) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have he := hnext ⟨n, by omega⟩
      rw [show nextIdx hm ⟨n, by omega⟩ = ⟨n + 1, hn⟩ from
        Fin.ext (Nat.mod_eq_of_lt hn)] at he
      exact he.trans (ih (by omega))
  let d : EquilibriumData m r :=
    ⟨fun i => u (.sub i), fun a => u (.enz a), q (firstIdx hm),
      fun i => k (.unbind i), fun i => k (.cat i),
      fun _ => hu.1 _, fun _ => hu.1 _, mul_pos (hk _) (hu.1 _),
      fun _ => hk _, fun _ => hk _⟩
  have hstate : d.state = u := by
    funext s
    cases s with
    | sub i => rfl
    | enz a => rfl
    | cmp i =>
      change q (firstIdx hm) / k (.cat i) = u (.cmp i)
      rw [← hconstant i.val i.isLt]
      exact (div_eq_iff (hk (.cat i)).ne').2 (mul_comm _ _)
  have hrates : d.rates σ = k := by
    funext j
    cases j with
    | unbind i => rfl
    | cat i => rfl
    | bind i =>
      have he : 0 < enzymeFactor σ u i := by
        unfold enzymeFactor
        cases σ i
        · exact one_pos
        · exact hu.1 _
      apply (div_eq_iff (mul_pos he (hu.1 (.sub i))).ne').2
      have hs := congrFun hstate (.cmp i)
      change d.lam / d.kc i = u (.cmp i) at hs
      rw [hs, ← mul_assoc, ← bindingFlux, ← sub_eq_zero]
      have hc := hcmp i
      unfold complexFlux at hc
      change (k (.unbind i) + k (.cat i)) * u (.cmp i) - bindingFlux σ k u i = 0
      linarith
  exact ⟨d, P, by rwa [hrates, hstate]⟩

/-- Assemble the reduced derivatives from those of the forward binding flux. -/
private def assemble (hm : 0 < m) (km kc : Fin m → ℝ)
    (B : Fin m → RedIdx m → ℝ) : Matrix (RedIdx m) (RedIdx m) ℝ
  | .inl i, j =>
    let p := prevIdx hm (keptIdx i)
    (-B (keptIdx i) j) + (if j = .inr (keptIdx i) then km (keptIdx i) else 0) +
      (if j = .inr p then kc p else 0)
  | .inr i, j => B i j - (if j = .inr i then km i + kc i else 0)

private def subPart (i : Fin m) (j : RedIdx m) : ℝ :=
  liftPartial (fun _ : Fin m => (none : Option (Fin 0))) (.sub i) j

/-- The contribution of free-enzyme depletion to the binding derivative. -/
private def enzPart (σ : Fin m → Option (Fin r)) (d : EquilibriumData m r)
    (i : Fin m) (j : RedIdx m) : ℝ :=
  match σ i, j with
  | some a, .inr l => if σ l = some a then -(d.flux i / d.e a) else 0
  | _, _ => 0

private def subCoeff (d : EquilibriumData m r) (i : Fin m) :=
  d.flux i / d.x i

private theorem bindingPartial_data (σ : Fin m → Option (Fin r))
    (d : EquilibriumData m r) (i : Fin m) (j : RedIdx m) :
    bindingPartial σ (d.rates σ) d.state i j = subCoeff d i * subPart i j + enzPart σ d i j := by
  have hs : liftPartial σ (.sub i) j = subPart i j := rfl
  have he : enzymeFactor σ d.state i = (σ i).elim 1 d.e := by
    simp only [enzymeFactor, EquilibriumData.state, fromEquilibriumState, mkState_enz]
  rw [bindingPartial, he, hs]
  change (d.flux i / ((σ i).elim 1 d.e * d.x i)) * (σ i).elim 1 d.e * subPart i j +
    (d.flux i / ((σ i).elim 1 d.e * d.x i)) * d.x i *
      (σ i).elim 0 (fun a => liftPartial σ (.enz a) j) = _
  cases h : σ i with
  | none =>
    simp [subCoeff, enzPart, h]
  | some a =>
    have ha := (d.e_pos a).ne'
    have hx := (d.x_pos i).ne'
    cases j with
    | inl j => simp [subCoeff, enzPart, liftPartial, h]; (field_simp [ha, hx]; simp)
    | inr j =>
      by_cases hj : σ j = some a
      · simp [subCoeff, enzPart, liftPartial, h, hj]
        field_simp [ha, hx]
      · simp [subCoeff, enzPart, liftPartial, h, hj]
        field_simp [ha, hx]
        simp

private theorem jacobian_data (hm : 0 < m) (σ : Fin m → Option (Fin r))
    (d : EquilibriumData m r) :
    reducedJacobian hm σ (d.rates σ) d.state =
      assemble hm d.km d.kc (fun i j => subCoeff d i * subPart i j + enzPart σ d i j) := by
  ext i j
  cases i with
  | inl i =>
    simp only [reducedJacobian, bindingPartial_data, assemble]
    simp only [EquilibriumData.rates, fromEquilibriumRates,
      mkRates_cat, mkRates_unbind, liftPartial, mul_ite, mul_one, mul_zero]
  | inr i =>
    simp only [reducedJacobian, bindingPartial_data, assemble]
    simp only [EquilibriumData.rates, fromEquilibriumRates,
      mkRates_cat, mkRates_unbind, liftPartial, mul_ite, mul_one, mul_zero]

/-- The three-step cycle with two consecutive steps sharing one enzyme. -/
def baseAssignment : Fin 3 → Option (Fin 1) :=
  ![some 0, some 0, none]

private def baseData : EquilibriumData 3 1 where
  x := ![1 / 2, 50, 10]
  e := fun _ => 1 / 20
  lam := 50
  km := fun _ => 1 / 2
  kc := ![5 / 2, 100, 5]
  x_pos := by intro i; fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]
  e_pos := by intro i; norm_num
  lam_pos := by norm_num
  km_pos := by intro i; norm_num
  kc_pos := by intro i; fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]

private theorem base_jacobian :
    reducedJacobian (by decide : 0 < 3) baseAssignment (baseData.rates baseAssignment)
      baseData.state = baseJ0 := by
  rw [jacobian_data]
  let entries : Matrix (Fin 5) (Fin 5) ℤ :=
    !![-24000, 0, 240100, 240000, 1000;
       0, -201, 201500, 201100, 0;
       24000, 0, -240600, -240000, 0;
       0, 201, -201000, -221100, 0;
       -1100, -1100, -1100, -1100, -2200]
  have hbase :
      baseJ0 = ((1 / 200 : ℝ) • (Int.castRingHom ℝ).mapMatrix entries).submatrix
        finSumFinEquiv finSumFinEquiv := rfl
  rw [hbase]
  have h0 : prevIdx (by decide : 0 < 3) 0 = 2 := by decide
  have h1 : prevIdx (by decide : 0 < 3) 1 = 0 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [assemble, h0, h1, subCoeff, subPart, enzPart, liftPartial, EquilibriumData.flux,
      baseData, baseAssignment, keptIdx, entries, Matrix.submatrix,
      RingHom.mapMatrix_apply, finSumFinEquiv, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.smul_apply]

theorem hasCycleLyapunovWitness_base :
    HasCycleLyapunovWitness (by decide : 0 < 3) baseAssignment :=
  witness_of_data baseData (by rw [base_jacobian]; exact base_m3_isLyapunovWitness)

theorem hasCycleLyapunovWitness_relabel {r' : ℕ} (hm : 0 < m)
    (σ : Fin m → Option (Fin r)) (e : Fin r ≃ Fin r')
    (h : HasCycleLyapunovWitness hm σ) :
    HasCycleLyapunovWitness hm (Option.map e ∘ σ) := by
  obtain ⟨d, P, hP⟩ := data_of_witness h
  let d' : EquilibriumData m r' :=
    ⟨d.x, d.e ∘ e.symm, d.lam, d.km, d.kc, d.x_pos,
      fun a => d.e_pos (e.symm a), d.lam_pos, d.km_pos, d.kc_pos⟩
  apply witness_of_data d' (P := P)
  rw [jacobian_data] at hP ⊢
  have he (i : Fin m) (j : RedIdx m) :
      enzPart (Option.map e ∘ σ) d' i j = enzPart σ d i j := by
    cases j with
    | inl j => cases hi : σ i <;> simp [enzPart, hi]
    | inr j =>
      cases hi : σ i <;> cases hj : σ j <;>
        simp [enzPart, hi, hj, d', EquilibriumData.flux]
  simpa only [d', subCoeff, EquilibriumData.flux, he] using hP

private def binaryAssignment (σ : Fin m → Option (Fin r)) (a : Fin r) :
    Fin m → Option (Fin 1) :=
  fun i => if σ i = some a then some 0 else none

private def excessData (d : EquilibriumData m 1) (a : Fin r) (M : ℝ) (hM : 0 < M) :
    EquilibriumData m r :=
  ⟨d.x, fun b => if b = a then d.e 0 else M, d.lam, d.km, d.kc, d.x_pos,
    fun b => by split <;> first | exact d.e_pos 0 | exact hM, d.lam_pos, d.km_pos, d.kc_pos⟩

private def excessBinding (σ : Fin m → Option (Fin r)) (a : Fin r)
    (d : EquilibriumData m 1) (i : Fin m) (j : RedIdx m) : ℝ :=
  match σ i, j with
  | some b, .inr l => if b ≠ a ∧ σ l = some b then -d.flux i else 0
  | _, _ => 0

private theorem excess_enzPart (σ : Fin m → Option (Fin r)) (a : Fin r)
    (d : EquilibriumData m 1) (M : ℝ) (hM : 0 < M) (i : Fin m) (j : RedIdx m) :
    enzPart σ (excessData d a M hM) i j =
      enzPart (binaryAssignment σ a) d i j + (1 / M) * excessBinding σ a d i j := by
  cases j with
  | inl j =>
    cases hi : σ i <;> simp [enzPart, excessBinding, binaryAssignment, hi]
  | inr j =>
    cases hi : σ i with
    | none => simp [enzPart, excessBinding, binaryAssignment, hi]
    | some b =>
      by_cases hb : b = a
      · subst b
        by_cases hj : σ j = some a <;>
          simp [enzPart, excessData, excessBinding, binaryAssignment, hi, hj, EquilibriumData.flux]
      · by_cases hj : σ j = some b
        · simp [enzPart, excessData, excessBinding, binaryAssignment, hi, hj, hb, EquilibriumData.flux]
          ring
        · simp [enzPart, excessBinding, binaryAssignment, hi, hj, hb]

private theorem hasCycleLyapunovWitness_excess (hm : 0 < m)
    (σ : Fin m → Option (Fin r)) (a : Fin r)
    (h : HasCycleLyapunovWitness hm (binaryAssignment σ a)) :
    HasCycleLyapunovWitness hm σ := by
  obtain ⟨d, P, hP⟩ := data_of_witness h
  let K := assemble hm 0 0 (excessBinding σ a d)
  obtain ⟨M, hM, hlarge⟩ := isLyapunovWitness_affine_perturbation hP K
  apply witness_of_data (excessData d a M hM) (P := P)
  have hJ : reducedJacobian hm σ ((excessData d a M hM).rates σ) (excessData d a M hM).state =
      reducedJacobian hm (binaryAssignment σ a) (d.rates (binaryAssignment σ a)) d.state +
        (1 / M) • K := by
    rw [jacobian_data, jacobian_data]
    ext i j
    cases i <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, K, assemble, Pi.zero_apply,
        ite_self, add_zero, sub_zero, excess_enzPart] <;>
      simp only [subCoeff, EquilibriumData.flux, excessData] <;> ring
  rw [hJ]
  exact hlarge M le_rfl

/-! ## Rotation of the reduced coordinates -/

private def rotateSpecies (ρ : Equiv.Perm (Fin m)) : CycleSpecies m r → CycleSpecies m r
  | .sub i => .sub (ρ i)
  | .cmp i => .cmp (ρ i)
  | .enz a => .enz a

private def rotateState (ρ : Equiv.Perm (Fin m)) : State m r →L[ℝ] State m r :=
  ContinuousLinearMap.pi fun s => ContinuousLinearMap.proj (rotateSpecies ρ s)

private theorem rotateState_apply (ρ : Equiv.Perm (Fin m)) (u : State m r) (s : CycleSpecies m r) :
    rotateState ρ u s = u (rotateSpecies ρ s) := rfl

private def rotateRates (ρ : Equiv.Perm (Fin m)) (k : Rates (CycleRxn m)) : Rates (CycleRxn m) :=
  mkRates (fun i => k (.bind (ρ i))) (fun i => k (.unbind (ρ i))) (fun i => k (.cat (ρ i)))

private theorem rotateState_inverse (ρ : Equiv.Perm (Fin m)) (v : State m r) :
    rotateState ρ.symm (rotateState ρ v) = v := by
  funext s
  cases s <;> simp [rotateState_apply, rotateSpecies]

private theorem rotateState_substrateTotal (ρ : Equiv.Perm (Fin m)) (v : State m r) :
    substrateTotal (rotateState ρ v) = substrateTotal v := by
  simp only [substrateTotal, rotateState_apply, rotateSpecies]
  exact Equiv.sum_comp ρ (fun i => v (.sub i) + v (.cmp i))

private theorem rotateState_enzymeTotal (ρ : Equiv.Perm (Fin m)) (σ : Fin m → Option (Fin r))
    (v : State m r) (a : Fin r) :
    enzymeTotal (σ ∘ ρ) (rotateState ρ v) a = enzymeTotal σ v a := by
  simp only [enzymeTotal, Finset.sum_filter, Function.comp_apply, rotateState_apply, rotateSpecies]
  rw [Equiv.sum_comp ρ (fun i => if σ i = some a then v (.cmp i) else 0)]

private theorem rotate_bindingFlux (ρ : Equiv.Perm (Fin m)) (σ : Fin m → Option (Fin r))
    (k : Rates (CycleRxn m)) (v : State m r) (i : Fin m) :
    bindingFlux (σ ∘ ρ) (rotateRates ρ k) (rotateState ρ v) i = bindingFlux σ k v (ρ i) := by
  simp [bindingFlux, enzymeFactor, rotateRates, rotateState_apply, rotateSpecies]

private theorem rotate_complexFlux (ρ : Equiv.Perm (Fin m)) (σ : Fin m → Option (Fin r))
    (k : Rates (CycleRxn m)) (v : State m r) (i : Fin m) :
    complexFlux (σ ∘ ρ) (rotateRates ρ k) (rotateState ρ v) i = complexFlux σ k v (ρ i) := by
  simp only [complexFlux, rotate_bindingFlux]
  rfl

private theorem rotate_massActionVF (hm : 0 < m) (ρ : Equiv.Perm (Fin m))
    (hρ : Function.Commute ρ (prevIdx hm)) (σ : Fin m → Option (Fin r))
    (k : Rates (CycleRxn m)) (v : State m r) :
    (cycleNetwork m r hm (σ ∘ ρ)).massActionVF (rotateRates ρ k) (rotateState ρ v) =
      rotateState ρ ((cycleNetwork m r hm σ).massActionVF k v) := by
  funext s
  rw [rotateState_apply]
  cases s with
  | sub i =>
    simp only [rotateSpecies, massActionVF_sub, rotate_bindingFlux, rotateState_apply, hρ i]
    simp only [rotateRates, mkRates_unbind, mkRates_cat, hρ i]
  | cmp i => simp [rotateSpecies, massActionVF_cmp, rotate_complexFlux]
  | enz a =>
    simp only [rotateSpecies, massActionVF_enz, Finset.sum_filter, Function.comp_apply,
      rotate_complexFlux]
    rw [Equiv.sum_comp ρ (fun i => if σ i = some a then complexFlux σ k v i else 0)]

private theorem massActionVF_tangent (hm : 0 < m) (σ : Fin m → Option (Fin r))
    (k : Rates (CycleRxn m)) (v : State m r) :
    (cycleNetwork m r hm σ).massActionVF k v ∈ (cycleNetwork m r hm σ).stoichSubspace := by
  rw [ReactionNetwork.massActionVF_eq_sum]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private theorem rotate_tangent (hm : 0 < m) (σ : Fin m → Option (Fin r))
    (ρ : Equiv.Perm (Fin m)) {v : State m r}
    (hv : v ∈ (cycleNetwork m r hm σ).stoichSubspace) :
    rotateState ρ v ∈ (cycleNetwork m r hm (σ ∘ ρ)).stoichSubspace := by
  simpa only [mem_stoichSubspace_iff, rotateState_substrateTotal, rotateState_enzymeTotal] using hv

private theorem liftState_zero_totals (hm : 0 < m) (σ : Fin m → Option (Fin r))
    (u : ReducedState m) : liftState hm σ 0 (fun _ => 0) u = liftLinear hm σ u := by
  change liftLinear hm σ u + mkState (fun i => if i = lastIdx hm then 0 else 0) 0 0 = _
  have hz : (mkState (fun i => if i = lastIdx hm then 0 else 0) 0 0 : State m r) = 0 := by
    funext s
    cases s <;> simp
  rw [hz, add_zero]

private theorem liftLinear_tangent (hm : 0 < m) (σ : Fin m → Option (Fin r))
    (u : ReducedState m) :
    liftLinear hm σ u ∈ (cycleNetwork m r hm σ).stoichSubspace := by
  rw [← liftState_zero_totals, mem_stoichSubspace_iff, substrateTotal_liftState]
  exact ⟨rfl, enzymeTotal_liftState hm σ _ _ u⟩

private theorem projState_liftLinear (hm : 0 < m) (σ : Fin m → Option (Fin r))
    (u : ReducedState m) : projState hm (liftLinear hm σ u) = u := by
  rw [← liftState_zero_totals, projState_liftState]

private def rotateTangentMap (hm : 0 < m) (σ : Fin m → Option (Fin r))
    (ρ : Equiv.Perm (Fin m)) : ReducedState m →L[ℝ] ReducedState m :=
  (projState hm).comp ((rotateState ρ).comp (liftLinear hm σ))

private theorem rotateTangentMap_inverse (hm : 0 < m) (σ : Fin m → Option (Fin r))
    (ρ : Equiv.Perm (Fin m)) (u : ReducedState m) :
    rotateTangentMap hm (σ ∘ ρ) ρ.symm (rotateTangentMap hm σ ρ u) = u := by
  simp only [rotateTangentMap, ContinuousLinearMap.comp_apply]
  rw [liftLinear_projState_of_mem_stoich hm (σ ∘ ρ)
    (rotate_tangent hm σ ρ (liftLinear_tangent hm σ u))]
  rw [rotateState_inverse, projState_liftLinear]

private def rotateCoordinates (hm : 0 < m) (σ : Fin m → Option (Fin r))
    (ρ : Equiv.Perm (Fin m)) (S : ℝ) (T : Fin r → ℝ) (u : ReducedState m) : ReducedState m :=
  projState hm (rotateState ρ (liftState hm σ S T u))

private theorem lift_rotateCoordinates (hm : 0 < m) (σ : Fin m → Option (Fin r))
    (ρ : Equiv.Perm (Fin m)) (S : ℝ) (T : Fin r → ℝ) (u : ReducedState m) :
    liftState hm (σ ∘ ρ) S T (rotateCoordinates hm σ ρ S T u) =
      rotateState ρ (liftState hm σ S T u) := by
  let v := rotateState ρ (liftState hm σ S T u)
  change liftState hm (σ ∘ ρ) S T (projState hm v) = v
  have hS : substrateTotal v = S := by simp [v, rotateState_substrateTotal]
  have hT : enzymeTotal (σ ∘ ρ) v = T := by
    funext a
    simp [v, rotateState_enzymeTotal]
  rw [← hS, ← hT, liftState_projState]

private theorem hasFDerivAt_rotateCoordinates (hm : 0 < m) (σ : Fin m → Option (Fin r))
    (ρ : Equiv.Perm (Fin m)) (S : ℝ) (T : Fin r → ℝ) (u : ReducedState m) :
    HasFDerivAt (rotateCoordinates hm σ ρ S T) (rotateTangentMap hm σ ρ) u :=
  ((projState hm).hasFDerivAt.comp u
    ((rotateState ρ).hasFDerivAt.comp u ((liftLinear hm σ).hasFDerivAt.add_const _)))

private theorem rotate_reducedVF (hm : 0 < m) (ρ : Equiv.Perm (Fin m))
    (hρ : Function.Commute ρ (prevIdx hm)) (σ : Fin m → Option (Fin r))
    (k : Rates (CycleRxn m)) (S : ℝ) (T : Fin r → ℝ) (u : ReducedState m) :
    reducedVF hm (σ ∘ ρ) (rotateRates ρ k) S T (rotateCoordinates hm σ ρ S T u) =
      rotateTangentMap hm σ ρ (reducedVF hm σ k S T u) := by
  simp only [reducedVF, Function.comp_apply, lift_rotateCoordinates, rotate_massActionVF hm ρ hρ,
    rotateTangentMap, ContinuousLinearMap.comp_apply]
  rw [liftLinear_projState_of_mem_stoich hm σ (massActionVF_tangent hm σ k _)]

set_option maxHeartbeats 800000 in
private theorem rotate_jacobian (hm : 0 < m) (ρ : Equiv.Perm (Fin m))
    (hρ : Function.Commute ρ (prevIdx hm)) (σ : Fin m → Option (Fin r))
    (k : Rates (CycleRxn m)) (v : State m r) :
    let U := (Matrix.toEuclideanCLM (n := RedIdx m) (𝕜 := ℝ)).symm (rotateTangentMap hm σ ρ)
    let V := (Matrix.toEuclideanCLM (n := RedIdx m) (𝕜 := ℝ)).symm (rotateTangentMap hm (σ ∘ ρ) ρ.symm)
    U * V = 1 ∧ V * U = 1 ∧
      U * reducedJacobian hm σ k v * V =
        reducedJacobian hm (σ ∘ ρ) (rotateRates ρ k) (rotateState ρ v) := by
  dsimp only
  let M := Matrix.toEuclideanCLM (n := RedIdx m) (𝕜 := ℝ)
  let U := rotateTangentMap hm σ ρ
  let V := rotateTangentMap hm (σ ∘ ρ) ρ.symm
  have hVU : V * U = 1 := by
    ext1 u
    exact rotateTangentMap_inverse hm σ ρ u
  have hs : (σ ∘ ρ) ∘ ρ.symm = σ := by ext i; simp
  have hUV : U * V = 1 := by
    ext1 u
    have h := rotateTangentMap_inverse hm (σ ∘ ρ) ρ.symm u
    rw [hs, Equiv.symm_symm] at h
    exact h
  have hS := rotateState_substrateTotal ρ v
  have hT : enzymeTotal (σ ∘ ρ) (rotateState ρ v) = enzymeTotal σ v :=
    funext (rotateState_enzymeTotal ρ σ v)
  let S := substrateTotal v
  let T := enzymeTotal σ v
  let w := projState hm v
  have hW : rotateCoordinates hm σ ρ S T w = projState hm (rotateState ρ v) := by
    simp [rotateCoordinates, S, T, w, liftState_projState]
  have hOld := hasFDerivAt_reducedVF hm σ k v
  have hNew := hasFDerivAt_reducedVF hm (σ ∘ ρ) (rotateRates ρ k) (rotateState ρ v)
  rw [hS, hT, ← hW] at hNew
  have hLeft := hNew.comp w (hasFDerivAt_rotateCoordinates hm σ ρ S T w)
  have hRight := U.hasFDerivAt.comp w hOld
  have heq : reducedVF hm (σ ∘ ρ) (rotateRates ρ k) S T ∘ rotateCoordinates hm σ ρ S T =
      U ∘ reducedVF hm σ k S T := funext (rotate_reducedVF hm ρ hρ σ k S T)
  rw [show _ ∘ _ = U ∘ reducedVF hm σ k S T from heq] at hLeft
  have hJ :
      M (reducedJacobian hm (σ ∘ ρ) (rotateRates ρ k) (rotateState ρ v)) * U =
        U * M (reducedJacobian hm σ k v) := hLeft.unique hRight
  refine ⟨M.injective ?_, M.injective ?_, M.injective ?_⟩
  · change M (M.symm U * M.symm V) = M 1
    simpa only [map_mul, map_one, StarAlgEquiv.apply_symm_apply] using hUV
  · change M (M.symm V * M.symm U) = M 1
    simpa only [map_mul, map_one, StarAlgEquiv.apply_symm_apply] using hVU
  · change M (M.symm U * _ * M.symm V) = M _
    rw [map_mul, map_mul, M.apply_symm_apply, M.apply_symm_apply, ← hJ, mul_assoc, hUV, mul_one]

private theorem hasCycleLyapunovWitness_of_rotate (hm : 0 < m) (σ : Fin m → Option (Fin r))
    (ρ : Equiv.Perm (Fin m)) (hρ : Function.Commute ρ (prevIdx hm))
    (h : HasCycleLyapunovWitness hm σ) : HasCycleLyapunovWitness hm (σ ∘ ρ) := by
  obtain ⟨k, v, P, hk, hv, hP⟩ := h
  obtain ⟨hU, hV, hJ⟩ := rotate_jacobian hm ρ hρ σ k v
  have hP' := isLyapunovWitness_conj hU hV hP
  rw [hJ] at hP'
  refine ⟨rotateRates ρ k, rotateState ρ v, _, ?_, ⟨?_, ?_⟩, hP'⟩
  · intro j
    cases j <;> exact hk _
  · intro s
    exact hv.1 (rotateSpecies ρ s)
  · rw [rotate_massActionVF hm ρ hρ, hv.2, map_zero]

theorem hasCycleLyapunovWitness_rotate (hm : 0 < m) (σ : Fin m → Option (Fin r))
    (h : HasCycleLyapunovWitness hm σ) :
    HasCycleLyapunovWitness hm (fun i => σ (nextIdx hm i)) := by
  simp only [nextIdx_eq_finRotate]
  apply hasCycleLyapunovWitness_of_rotate hm σ (finRotate m) _ h
  intro i
  exact ((finRotate m).apply_symm_apply i).trans ((finRotate m).symm_apply_apply i).symm

/-! ## Insertion of a fast reaction at index zero -/

private def slowIndex {n : ℕ} : RedIdx (n + 1) → RedIdx (n + 2)
  | .inl i => .inl i.succ
  | .inr i => .inr i.succ

private def fastIndex (n : ℕ) : Fin 2 → RedIdx (n + 2) :=
  ![.inl (0 : Fin (n + 1)), .inr 0]

private theorem slowIndex_inl {n : ℕ} (i : Fin n) :
    slowIndex (.inl i) = (Sum.inl i.succ : RedIdx (n + 2)) := rfl

private theorem slowIndex_inr {n : ℕ} (i : Fin (n + 1)) :
    slowIndex (.inr i) = (Sum.inr i.succ : RedIdx (n + 2)) := rfl

private theorem fastIndex_zero (n : ℕ) :
    fastIndex n 0 = .inl (0 : Fin (n + 1)) := rfl

private theorem fastIndex_one (n : ℕ) :
    fastIndex n 1 = .inr 0 := rfl

private def insertIndex (n : ℕ) : (RedIdx (n + 1) ⊕ Fin 2) ≃ RedIdx (n + 2) where
  toFun := Sum.elim slowIndex (fastIndex n)
  invFun := Sum.elim
    (Fin.cases (.inr 0) (fun i => .inl (.inl i)))
    (Fin.cases (.inr 1) (fun i => .inl (.inr i)))
  left_inv := by
    rintro (i | i)
    · cases i <;> rfl
    · fin_cases i <;> rfl
  right_inv := by
    rintro (i | i)
    · refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
    · refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

private def insertData {n : ℕ} (d : EquilibriumData (n + 1) r) (ε : ℝ) (hε : 0 < ε) :
    EquilibriumData (n + 2) r :=
  ⟨Fin.cases ε d.x, d.e, d.lam, Fin.cases ε⁻¹ d.km, Fin.cases ε⁻¹ d.kc,
    Fin.cases hε d.x_pos, d.e_pos, d.lam_pos,
    Fin.cases (inv_pos.mpr hε) d.km_pos, Fin.cases (inv_pos.mpr hε) d.kc_pos⟩

private theorem insert_km_zero {n : ℕ} (d : EquilibriumData (n + 1) r)
    (ε : ℝ) (hε : 0 < ε) : (insertData d ε hε).km 0 = ε⁻¹ := rfl

private theorem insert_kc_zero {n : ℕ} (d : EquilibriumData (n + 1) r)
    (ε : ℝ) (hε : 0 < ε) : (insertData d ε hε).kc 0 = ε⁻¹ := rfl

private theorem insert_km_succ {n : ℕ} (d : EquilibriumData (n + 1) r)
    (ε : ℝ) (hε : 0 < ε) (i : Fin (n + 1)) : (insertData d ε hε).km i.succ = d.km i := rfl

private theorem insert_kc_succ {n : ℕ} (d : EquilibriumData (n + 1) r)
    (ε : ℝ) (hε : 0 < ε) (i : Fin (n + 1)) : (insertData d ε hε).kc i.succ = d.kc i := rfl

private theorem insert_flux_zero {n : ℕ} (d : EquilibriumData (n + 1) r)
    (ε : ℝ) (hε : 0 < ε) : (insertData d ε hε).flux 0 = 2 * d.lam := by
  change (ε⁻¹ + ε⁻¹) * (d.lam / ε⁻¹) = _
  rw [div_inv_eq_mul]
  field_simp [hε.ne']
  ring

private theorem prev_succ {n : ℕ} (i : Fin n) :
    prevIdx (Nat.zero_lt_succ n) i.succ = i.castSucc := by
  apply (finRotate (n + 1)).injective
  simp only [← nextIdx_eq_finRotate (Nat.zero_lt_succ n), nextIdx_prevIdx]
  exact Fin.ext (Nat.mod_eq_of_lt i.succ.isLt).symm

private theorem prev_zero (n : ℕ) : prevIdx (Nat.zero_lt_succ n) 0 = Fin.last n := by
  apply (finRotate (n + 1)).injective
  simp only [← nextIdx_eq_finRotate (Nat.zero_lt_succ n), nextIdx_prevIdx]
  apply Fin.ext
  exact (Nat.mod_self (n + 1)).symm

private theorem prev_insert_kept {n : ℕ} (i : Fin n) :
    prevIdx (by omega : 0 < n + 2) (keptIdx (m := n + 1) i).succ =
      if keptIdx (m := n + 1) i = (0 : Fin (n + 1)) then 0
      else (prevIdx (by omega : 0 < n + 1) (keptIdx (m := n + 1) i)).succ := by
  change prevIdx (by omega : 0 < n + 2) (keptIdx (m := n + 1) i).succ = _
  rw [prev_succ]
  generalize keptIdx (m := n + 1) i = a
  induction a using Fin.cases with
  | zero => simp
  | succ a =>
    rw [ite_eq_right (Fin.succ_ne_zero _), prev_succ]
    rfl

private theorem subPart_slow {n : ℕ} (i : Fin (n + 1)) (j : RedIdx (n + 1)) :
    subPart i.succ (slowIndex j) = subPart i j := by
  have he : (i.succ).val < (n + 2) - 1 ↔ i.val < (n + 1) - 1 := by
    simp only [Fin.val_succ]
    omega
  change (if h : i.succ.val < (n + 2) - 1 then
      if slowIndex j = .inl ⟨i.succ.val, h⟩ then 1 else 0 else -1) =
    (if h : i.val < (n + 1) - 1 then if j = .inl ⟨i.val, h⟩ then 1 else 0 else -1)
  by_cases hi : i.val < (n + 1) - 1
  · rw [dite_eq_left (he.mpr hi), dite_eq_left hi]
    cases j <;> simp [slowIndex, Fin.ext_iff]
  · rw [dite_eq_right (he.not.mpr hi), dite_eq_right hi]

private def bindingForm {n : ℕ} (σ : Fin n → Option (Fin r)) (d : EquilibriumData n r)
    (i : Fin n) (j : RedIdx n) : ℝ :=
  subCoeff d i * subPart i j + enzPart σ d i j

private theorem bindingForm_insert_slow {n : ℕ} (σ : Fin (n + 1) → Option (Fin r))
    (b : Option (Fin r)) (d : EquilibriumData (n + 1) r) (ε : ℝ) (hε : 0 < ε)
    (i : Fin (n + 1)) (j : RedIdx (n + 1)) :
    bindingForm (Fin.cases b σ) (insertData d ε hε) i.succ (slowIndex j) =
      bindingForm σ d i j := by
  rw [bindingForm, subPart_slow]
  change subCoeff d i * subPart i j + _ = _
  congr 1
  cases j <;> cases hi : σ i <;> simp [enzPart, slowIndex, hi, insertData, EquilibriumData.flux]
  rfl

private theorem bindingForm_insert_succ {n : ℕ} (σ : Fin (n + 1) → Option (Fin r))
    (b : Option (Fin r)) (d : EquilibriumData (n + 1) r) (ε : ℝ) (hε : 0 < ε)
    (i : Fin (n + 1)) (j : RedIdx (n + 2)) :
    bindingForm (Fin.cases b σ) (insertData d ε hε) i.succ j =
      bindingForm (Fin.cases b σ) (insertData d 1 one_pos) i.succ j := by
  rfl

private theorem bindingForm_insert_zero {n : ℕ} (σ : Fin (n + 1) → Option (Fin r))
    (b : Option (Fin r)) (d : EquilibriumData (n + 1) r) (ε : ℝ) (hε : 0 < ε)
    (j : RedIdx (n + 2)) :
    bindingForm (Fin.cases b σ) (insertData d ε hε) 0 j =
      (if j = .inl (0 : Fin (n + 1)) then ε⁻¹ * (2 * d.lam) else 0) +
        enzPart (Fin.cases b σ) (insertData d 1 one_pos) 0 j := by
  have hs : subPart (0 : Fin (n + 2)) j = if j = .inl (0 : Fin (n + 1)) then 1 else 0 := by
    simp [subPart, liftPartial, show 0 < n + 1 by omega]
    rfl
  have he : enzPart (Fin.cases b σ) (insertData d ε hε) 0 j =
      enzPart (Fin.cases b σ) (insertData d 1 one_pos) 0 j := by
    cases b with
    | none => cases j <;> rfl
    | some a =>
      cases j with
      | inl j => rfl
      | inr j =>
        simp only [enzPart, Fin.cases_zero, insert_flux_zero]
        rfl
  rw [bindingForm, hs, he, subCoeff, insert_flux_zero]
  change 2 * d.lam / ε * _ + _ = _
  rw [mul_ite, mul_zero, mul_one, div_eq_mul_inv, mul_comm (2 * d.lam) ε⁻¹]

private theorem oldIndex_inr {n : ℕ} (j : RedIdx (n + 1)) (i : Fin (n + 1)) :
    slowIndex j = .inr i.succ ↔ j = .inr i := by
  cases j <;> simp [slowIndex]

private theorem oldIndex_ne_fast_complex {n : ℕ} (j : RedIdx (n + 1)) :
    slowIndex j ≠ .inr 0 := by
  cases j <;> simp [slowIndex]

private theorem oldIndex_ne_fast_substrate {n : ℕ} (j : RedIdx (n + 1)) :
    slowIndex j ≠ .inl (0 : Fin (n + 1)) := by
  cases j <;> simp [slowIndex]

/-- Conjugation by the coordinate permutation with one nonzero entry per row. -/
private theorem witness_of_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) {J : Matrix ι ι ℝ} {P : Matrix κ κ ℝ}
    (h : IsLyapunovWitness (J.submatrix e e) P) :
    ∃ P' : Matrix ι ι ℝ, IsLyapunovWitness J P' := by
  let U : Matrix ι κ ℝ := (1 : Matrix ι ι ℝ).submatrix id e
  let V : Matrix κ ι ℝ := (1 : Matrix ι ι ℝ).submatrix e id
  have hUV : U * V = 1 := by
    simp [U, V, Matrix.submatrix_mul_equiv]
  have hVU : V * U = 1 := by
    change (1 : Matrix ι ι ℝ).submatrix e (Equiv.refl ι) *
      (1 : Matrix ι ι ℝ).submatrix (Equiv.refl ι) e = 1
    rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one_equiv]
  have hJ : U * J.submatrix e e * V = J := by
    simp [U, V, Matrix.submatrix_mul_equiv]
  exact ⟨V.transpose * P * V, hJ ▸ isLyapunovWitness_conj hUV hVU h⟩

set_option maxHeartbeats 1200000 in
private theorem hasCycleLyapunovWitness_insert {n : ℕ} (hn : 0 < n)
    (σ : Fin (n + 1) → Option (Fin r)) (b : Option (Fin r))
    (h : HasCycleLyapunovWitness (by omega) σ) :
    HasCycleLyapunovWitness (by omega) (Fin.cases b σ) := by
  obtain ⟨d, P, hP⟩ := data_of_witness h
  let hm : 0 < n + 1 := by omega
  let hm' : 0 < n + 2 := by omega
  let B := bindingForm σ d
  let J := assemble hm d.km d.kc B
  let dε (ε : ℝ) (hε : 0 < ε) := insertData d ε hε
  let σ' : Fin (n + 2) → Option (Fin r) := Fin.cases b σ
  let Jε (ε : ℝ) (hε : 0 < ε) :=
    assemble hm' (dε ε hε).km (dε ε hε).kc (bindingForm σ' (dε ε hε))
  let J₁ := Jε 1 one_pos
  let z : Fin n := ⟨0, hn⟩
  let incoming (j : RedIdx (n + 1)) : ℝ :=
    if j = .inr (Fin.last n) then d.kc (Fin.last n) else 0
  let A : Matrix (RedIdx (n + 1)) (RedIdx (n + 1)) ℝ := fun i j =>
    J i j - if i = .inl z then incoming j else 0
  let B_m1 : Matrix (RedIdx (n + 1)) (Fin 2) ℝ := fun i f =>
    if i = .inl z ∧ f = 1 then 1 else 0
  -- The constant blocks are obtained at ε = 1 by subtracting the singular terms.
  let B_0 := J₁.submatrix slowIndex (fastIndex n) - B_m1
  let C := J₁.submatrix (fastIndex n) slowIndex
  let D_0 := J₁.submatrix (fastIndex n) (fastIndex n) - fastBlockF d.lam
  have hz (i : Fin n) : keptIdx (m := n + 1) i = (0 : Fin (n + 1)) ↔ i = z := by
    simp [Fin.ext_iff, keptIdx, z]
  have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
  have hkept (i : Fin n) :
      keptIdx (m := n + 2) i.succ = (keptIdx (m := n + 1) i).succ := rfl
  have hkept₀ : keptIdx (m := n + 2) (0 : Fin (n + 1)) = 0 := rfl
  have hprev₀ : prevIdx hm' 0 = (Fin.last n).succ := by rw [prev_zero, hlast]
  have hnot (i : Fin (n + 1)) : (0 : Fin (n + 2)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  have hA (ε : ℝ) (hε : 0 < ε) (i j : RedIdx (n + 1)) :
      Jε ε hε (slowIndex i) (slowIndex j) = A i j := by
    cases i with
    | inr i =>
      simp only [Jε, J, A, B, dε, σ', slowIndex_inr, assemble, bindingForm_insert_slow,
        oldIndex_inr, insert_km_succ, insert_kc_succ, reduceCtorEq, ite_false, sub_zero]
    | inl i =>
      simp only [Jε, J, A, B, dε, σ', slowIndex_inl, assemble, hkept, bindingForm_insert_slow,
        prev_insert_kept, hz, oldIndex_inr, insert_km_succ, Sum.inl.injEq]
      by_cases hzero : i = z
      · have hp : prevIdx hm (keptIdx (m := n + 1) i) = Fin.last n := by
          rw [(hz i).mpr hzero, prev_zero]
        rw [ite_eq_left hzero, hp]
        simp only [oldIndex_ne_fast_complex, ite_false, add_zero, incoming, hzero, ite_true]
        ring
      · simp only [ite_eq_right hzero, oldIndex_inr, insert_kc_succ, sub_zero]
  have hB (ε : ℝ) (hε : 0 < ε) (i : RedIdx (n + 1)) (f : Fin 2) :
      Jε ε hε (slowIndex i) (fastIndex n f) = (ε⁻¹ • B_m1 + B_0) i f := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, B_0, Matrix.sub_apply,
      Matrix.submatrix_apply, J₁]
    cases i with
    | inr i =>
      simp only [Jε, dε, σ', slowIndex_inr, assemble, bindingForm_insert_succ σ b d ε hε,
        insert_km_succ, insert_kc_succ, B_m1, reduceCtorEq, false_and, ite_false,
        mul_zero, sub_zero, zero_add]
    | inl i =>
      simp only [Jε, dε, σ', slowIndex_inl, assemble, hkept,
        bindingForm_insert_succ σ b d ε hε, insert_km_succ, prev_insert_kept, hz, B_m1,
        Sum.inl.injEq]
      by_cases hi : i = z
      · fin_cases f <;> simp [fastIndex_zero, fastIndex_one, hi, insert_kc_zero, hnot]
        ring
      · simp [hi, insert_kc_succ]
  have finTwo (f : Fin 2) : f = 0 ∨ f = 1 := by
    fin_cases f <;> decide
  have hC (ε : ℝ) (hε : 0 < ε) (f : Fin 2) (j : RedIdx (n + 1)) :
      Jε ε hε (fastIndex n f) (slowIndex j) = C f j := by
    rcases finTwo f with rfl | rfl <;>
      simp only [C, Matrix.submatrix_apply, J₁, Jε, dε, σ', fastIndex_zero, fastIndex_one,
        assemble, hkept₀, bindingForm_insert_zero σ b d, oldIndex_ne_fast_substrate,
        oldIndex_ne_fast_complex, ite_false, zero_add, add_zero, sub_zero,
        hprev₀, insert_kc_succ]
  have hF₀₀ : fastBlockF d.lam 0 0 = -2 * d.lam := rfl
  have hF₀₁ : fastBlockF d.lam 0 1 = 1 := rfl
  have hF₁₀ : fastBlockF d.lam 1 0 = 2 * d.lam := rfl
  have hF₁₁ : fastBlockF d.lam 1 1 = -2 := rfl
  have hD (ε : ℝ) (hε : 0 < ε) (f g : Fin 2) :
      Jε ε hε (fastIndex n f) (fastIndex n g) = (ε⁻¹ • fastBlockF d.lam + D_0) f g := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, D_0, Matrix.sub_apply,
      Matrix.submatrix_apply, J₁]
    rcases finTwo f with rfl | rfl <;> rcases finTwo g with rfl | rfl <;>
      simp only [Jε, dε, σ', fastIndex_zero, fastIndex_one, assemble, hkept₀,
        bindingForm_insert_zero σ b d, insert_kc_zero, insert_km_zero, hprev₀,
        reduceCtorEq, Sum.inr.injEq, hnot, ite_false, ite_true, inv_one,
        hF₀₀, hF₀₁, hF₁₀, hF₁₁] <;> ring
  have hsum (j : RedIdx (n + 1)) : C 0 j + C 1 j = incoming j := by
    simp only [C, Matrix.submatrix_apply, J₁, Jε, dε, σ', fastIndex_zero, fastIndex_one,
      assemble, hkept₀, oldIndex_ne_fast_complex, ite_false, add_zero, sub_zero,
      hprev₀, insert_kc_succ, oldIndex_inr, incoming]
    ring
  have hschur : A - B_m1 * fastBlockFInv d.lam * C = J := by
    have hl := d.lam_pos.ne'
    have hproduct (i : RedIdx (n + 1)) (f : Fin 2) :
        (B_m1 * fastBlockFInv d.lam) i f = if i = .inl z then -1 else 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      by_cases hi : i = .inl z <;> fin_cases f <;>
        norm_num [B_m1, hi, fastBlockFInv, Matrix.smul_apply,
          Matrix.cons_val_zero, Matrix.cons_val_succ] <;> field_simp [hl]
    ext i j
    simp only [Matrix.sub_apply]
    rw [Matrix.mul_apply, Fin.sum_univ_two, hproduct, hproduct]
    by_cases hi : i = .inl z <;> simp [A, hi, ← hsum j]
    ring
  have hJP : IsLyapunovWitness J P := by
    rw [jacobian_data] at hP
    exact hP
  have hSmall : IsLyapunovWitness (A - B_m1 * fastBlockFInv d.lam * C) P := by
    rwa [hschur]
  obtain ⟨ε, hε, hεP⟩ := isLyapunovWitness_block_shear d.lam_pos A B_m1 B_0 C D_0 hSmall
  obtain ⟨Pe, hPe⟩ := hεP ε ⟨hε, le_rfl⟩
  have hblocks :
      (Jε ε hε).submatrix (insertIndex n) (insertIndex n) =
        Matrix.fromBlocks A (ε⁻¹ • B_m1 + B_0) C (ε⁻¹ • fastBlockF d.lam + D_0) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · exact hA ε hε i j
    · exact hB ε hε i j
    · exact hC ε hε i j
    · exact hD ε hε i j
  have hPerm : IsLyapunovWitness ((Jε ε hε).submatrix (insertIndex n) (insertIndex n)) Pe := by
    rwa [hblocks]
  obtain ⟨P', hP'⟩ := witness_of_submatrix (insertIndex n) hPerm
  apply witness_of_data (dε ε hε) (P := P')
  rw [jacobian_data]
  exact hP'

/-! ## Induction on a binary assignment -/

private def countShared (σ : Fin m → Option (Fin 1)) : ℕ :=
  (Finset.univ.filter fun i => σ i = some 0).card

private theorem countShared_comp (σ : Fin m → Option (Fin 1)) (ρ : Equiv.Perm (Fin m)) :
    countShared (σ ∘ ρ) = countShared σ := by
  simp only [countShared, Finset.card_filter, Function.comp_apply]
  exact Equiv.sum_comp ρ (fun i => if σ i = some 0 then (1 : ℕ) else 0)

private theorem countShared_succ {n : ℕ} (σ : Fin (n + 1) → Option (Fin 1)) :
    countShared σ = (if σ 0 = some 0 then 1 else 0) + countShared (fun i => σ i.succ) := by
  simp only [countShared, Finset.card_filter, Fin.sum_univ_succ (n := n)]

private theorem exists_free (σ : Fin m → Option (Fin 1)) (h : countShared σ < m) :
    ∃ i, σ i = none := by
  by_contra! hn
  have he (i : Fin m) : σ i = some 0 := by
    cases hi : σ i with
    | none => exact (hn i hi).elim
    | some a => rw [Subsingleton.elim a (0 : Fin 1)]
  simp [countShared, he] at h

private theorem addRight_prev_commute (hm : 0 < m) [NeZero m] (a : Fin m) :
    Function.Commute (Equiv.addRight a) (prevIdx hm) := by
  have hnext (i : Fin m) : Equiv.addRight a (nextIdx hm i) = nextIdx hm (Equiv.addRight a i) := by
    simp [nextIdx_eq_finRotate, finRotate_apply, Equiv.addRight, add_right_comm]
  intro i
  apply (finRotate m).injective
  change finRotate m (Equiv.addRight a (prevIdx hm i)) =
    finRotate m (prevIdx hm (Equiv.addRight a i))
  rw [← nextIdx_eq_finRotate hm, ← nextIdx_eq_finRotate hm, nextIdx_prevIdx, ← hnext, nextIdx_prevIdx]

private theorem rotated_witness_iff (hm : 0 < m) (σ : Fin m → Option (Fin 1))
    [NeZero m] (a : Fin m) :
    HasCycleLyapunovWitness hm (σ ∘ Equiv.addRight a) ↔ HasCycleLyapunovWitness hm σ := by
  constructor
  · intro h
    have h' := hasCycleLyapunovWitness_of_rotate hm (σ ∘ Equiv.addRight a)
      (Equiv.addRight (-a)) (addRight_prev_commute hm (-a)) h
    have he : (σ ∘ Equiv.addRight a) ∘ Equiv.addRight (-a) = σ := by
      funext i
      simp [Equiv.addRight, add_assoc]
    rwa [he] at h'
  · exact hasCycleLyapunovWitness_of_rotate hm σ (Equiv.addRight a) (addRight_prev_commute hm a)

private theorem hasCycleLyapunovWitness_three (σ : Fin 3 → Option (Fin 1))
    (hl : 2 ≤ countShared σ) (hh : countShared σ < 3) :
    HasCycleLyapunovWitness (by decide : 0 < 3) σ := by
  obtain ⟨i, hi⟩ := exists_free σ hh
  let a := i - 2
  let τ := σ ∘ Equiv.addRight a
  have hτ2 : τ 2 = none := by simpa [τ, a, Equiv.addRight, add_comm] using hi
  have hc : 2 ≤ countShared τ := by rwa [countShared_comp]
  have hsum : countShared τ =
      (if τ 0 = some 0 then 1 else 0) + (if τ 1 = some 0 then 1 else 0) := by
    simp only [countShared, Finset.card_filter, Fin.sum_univ_three, hτ2, reduceCtorEq,
      ite_false, add_zero]
  have hτ0 : τ 0 = some 0 := by
    by_contra h
    rw [hsum, ite_eq_right h, zero_add] at hc
    split at hc <;> omega
  have hτ1 : τ 1 = some 0 := by
    by_contra h
    simp [hsum, hτ0, h] at hc
  have hτ : τ = baseAssignment := by
    funext j
    fin_cases j
    · exact hτ0
    · exact hτ1
    · exact hτ2
  apply (rotated_witness_iff (by decide) σ a).1
  change HasCycleLyapunovWitness (by decide) τ
  rw [hτ]
  exact hasCycleLyapunovWitness_base

private theorem hasCycleLyapunovWitness_binary (m : ℕ) (hm : 0 < m)
    (σ : Fin m → Option (Fin 1)) (hl : 2 ≤ countShared σ) (hh : countShared σ < m) :
    HasCycleLyapunovWitness hm σ := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm₃ : m = 3
    · subst m
      exact hasCycleLyapunovWitness_three σ hl hh
    have hm₄ : 4 ≤ m := by omega
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 2 := ⟨m - 2, by omega⟩
    let b : Option (Fin 1) := if 3 ≤ countShared σ then some 0 else none
    obtain ⟨i, hi⟩ : ∃ i, σ i = b := by
      by_cases h : 3 ≤ countShared σ
      · have hp : 0 < (Finset.univ.filter fun i => σ i = some 0).card := by
          change 0 < countShared σ
          omega
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hp
        exact ⟨i, by simpa [b, h] using (Finset.mem_filter.mp hi).2⟩
      · simpa [b, h] using exists_free σ hh
    let τ := σ ∘ Equiv.addRight i
    let τ' (j : Fin (n + 1)) := τ j.succ
    have hτ₀ : τ 0 = b := by simpa [τ, Equiv.addRight] using hi
    have hcount : countShared σ = (if b = some 0 then 1 else 0) + countShared τ' := by
      rw [← countShared_comp σ (Equiv.addRight i)]
      change countShared τ = _
      rw [countShared_succ, hτ₀]
    have hsmall : 2 ≤ countShared τ' ∧ countShared τ' < n + 1 := by
      by_cases h : 3 ≤ countShared σ
      · simp [b, h] at hcount
        omega
      · simp [b, h] at hcount
        omega
    have hτ : Fin.cases b τ' = τ := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact hτ₀.symm
      · rfl
    apply (rotated_witness_iff hm σ i).1
    change HasCycleLyapunovWitness hm τ
    rw [← hτ]
    exact hasCycleLyapunovWitness_insert (by omega) τ' b
      (ih (n + 1) (by omega) (by omega) τ' hsmall.1 hsmall.2)

/-- An enzyme shared by at least two and fewer than all steps yields a Lyapunov witness. -/
theorem hasCycleLyapunovWitness_of_shared
    (m r : ℕ) (hm : 0 < m) (σ : Fin m → Option (Fin r))
    (hshared : ∃ a : Fin r,
      2 ≤ (Finset.univ.filter fun i => σ i = some a).card ∧
      (Finset.univ.filter fun i => σ i = some a).card < m) :
    HasCycleLyapunovWitness hm σ := by
  obtain ⟨a, hl, hh⟩ := hshared
  apply hasCycleLyapunovWitness_excess hm σ a
  have hf : (Finset.univ.filter fun i => binaryAssignment σ a i = some 0) =
      (Finset.univ.filter fun i => σ i = some a) := by
    ext i
    by_cases h : σ i = some a <;> simp [binaryAssignment, h]
  apply hasCycleLyapunovWitness_binary m hm (binaryAssignment σ a)
  · simpa only [countShared, hf] using hl
  · simpa only [countShared, hf] using hh

end

end Conjectures.EnzymeCRNT.LyapunovLifting
