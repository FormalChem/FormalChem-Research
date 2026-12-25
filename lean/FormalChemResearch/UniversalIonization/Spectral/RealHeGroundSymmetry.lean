module

public import FormalChemResearch.UniversalIonization.Spectral.RealHeBareSeparator

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom RealHamiltonian MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 600000

def IsHeGroundSpatialSinglet (φ : OAI.CoulombAtom.Space → OAI.CoulombAtom.Space → ℂ) : Prop :=
  ∃ Φ : OAI.CoulombAtom.fermionGraph 2,
    ‖OAI.CoulombAtom.fermionGraphValue 2 Φ‖ ^ 2 = 1 ∧
    AtomicIonization.Unconditional.WeakEigen 2 (AtomicIonization.RealHamiltonian.E 2 2) Φ ∧
    (∀ x y, φ x y = φ y x) ∧
    (∀ s : OAI.CoulombAtom.Spins 2, ∀ᵐ X : OAI.CoulombAtom.Configuration 2,
      OAI.CoulombAtom.graphComponent s none Φ X =
        if s 0 = 0 ∧ s 1 = 1 then (1 / Real.sqrt 2 : ℂ) * φ (X 0) (X 1)
        else if s 0 = 1 ∧ s 1 = 0 then -(1 / Real.sqrt 2 : ℂ) * φ (X 0) (X 1)
        else 0)

def heBareGap : ℝ := -(5/2) - E 2 2

theorem heBareGap_pos : 0 < heBareGap := sub_pos.mpr real_he_below_separator

section
attribute [local irreducible] E fermionGraph fermionGraphValue graphFormVector formEnergy
  coulombFormOperator heSpinExchange
variable {Φ : fermionGraph 2}

theorem he_ground_singlet (h : WeakEigen 2 (E 2 2) Φ) : Φ ∈ heSingletSpace := by
  obtain ⟨S,hS,T,hT,eq,ho,hq⟩ := he_spin_decomposition Φ
  have hm : ‖fermionGraphValue 2 Φ‖ ^ 2 =
      ‖fermionGraphValue 2 S‖ ^ 2 + ‖fermionGraphValue 2 T‖ ^ 2 := by
    rw [eq, map_add]
    simp only [sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
      (fermionGraphValue 2 S) (fermionGraphValue 2 T) ho
  have hs := quantum_form_above_sector (Z := 2) (by norm_num) S
  have ev : E 2 2 = OAI.CoulombAtom.energy 2 2 := by simpa only [Nat.cast_ofNat] using E_eq_variational 2 2
  rw [← ev] at hs
  rw [he_weak_energy h, hm] at hq
  have ht : T = 0 := by
    apply fermionGraphValue_injective 2
    rw [map_zero]
    by_contra hn
    have hp := mul_lt_mul_of_pos_right real_he_below_separator
      (sq_pos_of_pos (norm_pos_iff.mpr hn))
    linarith only [hp, hq, hs, real_he_triplet_floor hT]
  rwa [eq, ht, add_zero]

theorem he_ground_overlap_ne (hn : ‖fermionGraphValue 2 Φ‖ ^ 2 = 1)
    (h : WeakEigen 2 (E 2 2) Φ) : ⟪he1s2Singlet, fermionGraphValue 2 Φ⟫_ℂ ≠ 0 := by
  intro hz
  have H := real_he_bare_separator Φ
  rw [he1s2SingletValue, hz, hn, he_weak_energy h, hn, norm_zero] at H
  linarith only [H, real_he_below_separator]

end

namespace HeSpatial

abbrev H1 := weakGraph (sectorDirections 2)
abbrev X := Configuration 2
abbrev L := Lp ℂ 2 (volume : Measure X)
abbrev P := Space × Space
abbrev Wave := Space → Space → ℂ
abbrev val (u : H1) : L := u.val none
abbrev grad (u : H1) (i : Fin 2) (a : Fin 3) : L := u.val (some (i,a))
def amp (φ : Wave) (x : X) := φ (x 0) (x 1)
def Represents (u : H1) (φ : Wave) := (val u : X → ℂ) =ᵐ[volume] amp φ

def exchange : H1 →L[ℂ] H1 :=
  weakGraphChange (sectorDirections 2) (permuteConfiguration heSpinSwap)
    (permuteConfiguration_preserving heSpinSwap)
    (fun k => (heSpinSwap.symm k.1, k.2)) (sectorDirections_permute heSpinSwap)

theorem exchange_val (u : H1) : (val (exchange u) : X → ℂ) =ᵐ[volume]
    fun x => val u (x ∘ heSpinSwap) := by
  have h := Lp.coeFn_compMeasurePreserving (val u) (permuteConfiguration_preserving heSpinSwap)
  simp only [Function.comp_def, permuteConfiguration_apply] at h
  exact h

theorem exchange_twice (u : H1) : exchange (exchange u) = u := by
  apply weakGraphValue_injective (sectorDirections 2)
  apply Lp.ext
  filter_upwards [exchange_val (exchange u),
    (permuteConfiguration_preserving heSpinSwap).quasiMeasurePreserving.ae
      (exchange_val u)] with x hx hy
  rw [permuteConfiguration_apply] at hy
  change val (exchange (exchange u)) x = val u x
  rw [hx, hy]
  simp [Function.comp_def, heSpinSwap]

def c : ℂ := 1 / Real.sqrt 2

theorem c_ne : c ≠ 0 := by
  unfold c
  exact div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))

theorem c_sq : conj c * c = 1/2 := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [c, map_div₀, map_one, Complex.conj_ofReal, ← sq, div_pow, hs, one_pow]

def slot (u : H1) (s : Spins 2) : H1 :=
  if s 0 = 0 ∧ s 1 = 1 then c • u else
  if s 0 = 1 ∧ s 1 = 0 then (-c) • exchange u else 0

@[simp] theorem spin0 (i j : Fin 2) : heSpin i j 0 = i := rfl
@[simp] theorem spin1 (i j : Fin 2) : heSpin i j 1 = j := rfl

theorem slot_swap (u : H1) (s : Spins 2) :
    exchange (slot u (s ∘ heSpinSwap)) = -slot u s := by
  rw [heSpin_cases s, heSpin_swap]
  generalize s 0 = a
  generalize s 1 = b
  fin_cases a <;> fin_cases b <;> simp [slot, exchange_twice]

def pack (f : Spins 2 → H1) (hf : ∀ s, exchange (f (s ∘ heSpinSwap)) = -f s) :
    fermionGraph 2 := by
  let F : SectorGraph 2 := WithLp.toLp 2 f
  refine ⟨F, (mem_fermionSpace_ae (sectorGraphValue 2 F)).mpr ?_⟩
  intro π s
  change ∀ᵐ x, val (f (s ∘ π)) (x ∘ π) = _ * val (f s) x
  rcases he_two_perms π with rfl | rfl
  · simp
  have he := exchange_val (f (s ∘ heSpinSwap))
  rw [hf] at he
  filter_upwards [he, Lp.coeFn_neg (val (f s))] with x hx hy
  rw [← hx]
  change (-val (f s)) x = _
  rw [hy]
  simp [heSpinSwap, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide)]

/-- Opposite spins encode the entire spatial domain without imposing exchange symmetry. -/
def lift : H1 →ₗ[ℂ] fermionGraph 2 where
  toFun u := pack (slot u) (slot_swap u)
  map_add' u v := by
    apply Subtype.ext
    apply PiLp.ext
    intro s
    change slot (u + v) s = slot u s + slot v s
    unfold slot
    split_ifs <;> simp [smul_add]
  map_smul' z u := by
    apply Subtype.ext
    apply PiLp.ext
    intro s
    change slot (z • u) s = z • slot u s
    unfold slot
    split_ifs <;> simp [smul_comm z]

theorem lift_slot (u : H1) (s : Spins 2) : (lift u).val s = slot u s := rfl

theorem lift_injective : Function.Injective lift := by
  intro u v h
  have he := congrArg (fun F : fermionGraph 2 => F.val (heSpin 0 1)) h
  simp only [lift_slot, slot, spin0, spin1, and_self, ↓reduceIte] at he
  exact (smul_right_injective _ c_ne) he


def pot (w : X → ℝ) (u v : H1) : ℂ :=
  ∫ x, ⟪val u x / (Real.sqrt (w x) : ℂ), val v x / (Real.sqrt (w x) : ℂ)⟫_ℂ

def nuc (i : Fin 2) (x : X) := ‖x i‖
def sep (x : X) := ‖x 0 - x 1‖

/-- The unsymmetrized two-electron Coulomb form, conjugate-linear in the first slot. -/
def form (u v : H1) : ℂ :=
  1/2 * (∑ i, ∑ a, ⟪grad u i a, grad v i a⟫_ℂ) -
    2 * (∑ i, pot (nuc i) u v) + pot sep u v

def energyOf (u : H1) : ℝ := (form u u).re

theorem exchange_inner (u v : H1) :
    ⟪val (exchange u), val (exchange v)⟫_ℂ = ⟪val u, val v⟫_ℂ :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (permuteConfiguration_preserving heSpinSwap)).inner_map_map (val u) (val v)

theorem exchange_grad (u v : H1) (i a) :
    ⟪grad (exchange u) i a, grad (exchange v) i a⟫_ℂ =
    ⟪grad u (heSpinSwap.symm i) a, grad v (heSpinSwap.symm i) a⟫_ℂ :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (permuteConfiguration_preserving heSpinSwap)).inner_map_map
    (grad u (heSpinSwap.symm i) a) (grad v (heSpinSwap.symm i) a)

theorem exchange_pot (w t : X → ℝ) (h : ∀ x, t (x ∘ heSpinSwap) = w x) (u v : H1) :
    pot w (exchange u) (exchange v) = pot t u v := by
  unfold pot
  rw [← (permuteConfiguration_preserving heSpinSwap).integral_comp
    (permuteConfiguration heSpinSwap).toHomeomorph.measurableEmbedding
    (fun x => ⟪val u x / (Real.sqrt (t x) : ℂ), val v x / (Real.sqrt (t x) : ℂ)⟫_ℂ)]
  apply integral_congr_ae
  filter_upwards [exchange_val u, exchange_val v] with x hu hv
  rw [hu, hv, permuteConfiguration_apply, h]

theorem exchange_form (u v : H1) : form (exchange u) (exchange v) = form u v := by
  have hn (i) := exchange_pot (nuc i) (nuc (heSpinSwap.symm i))
    (by intro x; simp [nuc]) u v
  have hp := exchange_pot sep sep
    (by intro x; simp [sep, heSpinSwap, norm_sub_rev]) u v
  unfold form
  simp only [exchange_grad, hn, hp, Equiv.sum_comp heSpinSwap.symm (fun i =>
    ∑ a, ⟪grad u i a, grad v i a⟫_ℂ), Equiv.sum_comp heSpinSwap.symm (fun i => pot (nuc i) u v)]

theorem pot_smul (w : X → ℝ) (z : ℂ) (u v : H1) :
    pot w (z • u) (z • v) = conj z * z * pot w u v := by
  unfold pot
  rw [← integral_const_mul]
  apply integral_congr_ae
  change (fun x => ⟪(z • val u) x / _, (z • val v) x / _⟫_ℂ) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul z (val u), Lp.coeFn_smul z (val v)] with x hu hv
  rw [hu, hv]
  simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, RCLike.inner_apply, map_mul]
  ring

theorem form_smul (z : ℂ) (u v : H1) :
    form (z • u) (z • v) = conj z * z * form u v := by
  have hg (i a) : grad (z • u) i a = z • grad u i a := rfl
  have hg' (i a) : grad (z • v) i a = z • grad v i a := rfl
  simp only [form, pot_smul, hg, hg', inner_smul_left, inner_smul_right, ← Finset.mul_sum]
  ring

theorem form_zero : form 0 0 = 0 := by simpa using form_smul 0 0 0

theorem graph_form (F G : fermionGraph 2) :
    ⟪F, coulombFormOperator 2 2 G⟫_ℂ = ∑ s, form (F.val s) (G.val s) := by
  have hn (s i) : ⟪graphNuclear s i F, graphNuclear s i G⟫_ℂ =
      pot (nuc i) (F.val s) (G.val s) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [graphNuclear_ae s i F, graphNuclear_ae s i G] with x hf hg
    rw [hf,hg]
    rfl
  have hp (s) (h : (0 : Fin 2) ≠ 1) :
      ⟪graphPair s 0 1 h F, graphPair s 0 1 h G⟫_ℂ =
        pot sep (F.val s) (G.val s) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [graphPair_ae s 0 1 h F, graphPair_ae s 0 1 h G] with x hf hg
    rw [hf,hg]
    rfl
  unfold coulombFormOperator form
  simp only [add_apply, sub_apply, smul_apply, sum_apply, inner_add_right, inner_sub_right,
    inner_smul_right, inner_sum, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    hn, Complex.ofReal_ofNat, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  simp only [Fin.sum_univ_two, lt_self_iff_false, ↓reduceDIte,
    show (0 : Fin 2) < 1 by decide, show ¬(1 : Fin 2) < 0 by decide,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hp,
    zero_apply, inner_zero_right, add_zero, zero_add]

theorem lift_form (u v : H1) :
    ⟪lift u, coulombFormOperator 2 2 (lift v)⟫_ℂ = form u v := by
  rw [graph_form, heSpin_sum]
  simp [-neg_smul, lift_slot, slot, form_smul, form_zero, exchange_form, c_sq]
  ring

theorem lift_energy (u : H1) :
    formEnergy 2 (graphFormVector (lift u)) = energyOf u := by
  rw [← coulombFormOperator_inner, lift_form, energyOf]

theorem lift_inner (u v : H1) :
    ⟪fermionGraphValue 2 (lift u), fermionGraphValue 2 (lift v)⟫_ℂ = ⟪val u, val v⟫_ℂ := by
  change ⟪(fermionGraphValue 2 (lift u)).val, (fermionGraphValue 2 (lift v)).val⟫_ℂ = _
  rw [PiLp.inner_apply]
  change ∑ s, ⟪val (slot u s), val (slot v s)⟫_ℂ = _
  have hs (z : ℂ) (f : H1) : val (z • f) = z • val f := rfl
  have hz : val 0 = 0 := rfl
  rw [heSpin_sum]
  simp [-neg_smul, slot, hs, hz, inner_smul_left, inner_smul_right, exchange_inner]
  linear_combination 2 * ⟪val u, val v⟫_ℂ * c_sq

theorem lift_mass (u : H1) : ‖fermionGraphValue 2 (lift u)‖ ^ 2 = ‖val u‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), lift_inner, ← norm_sq_eq_re_inner]


def plus (u : H1) := (2⁻¹ : ℂ) • (u + exchange u)
def minus (u : H1) := (2⁻¹ : ℂ) • (u - exchange u)

theorem exchange_plus (u : H1) : exchange (plus u) = plus u := by
  simp only [plus, map_smul, map_add, exchange_twice, add_comm]

theorem exchange_minus (u : H1) : exchange (minus u) = -minus u := by
  simp only [minus, map_smul, map_sub, exchange_twice, ← smul_neg, neg_sub]

theorem split (u : H1) : plus u + minus u = u := by
  unfold plus minus
  module

def parallelSlot (u : H1) (s : Spins 2) := if s 0 = 0 ∧ s 1 = 0 then minus u else (0 : H1)

def parallelLift (u : H1) : fermionGraph 2 :=
  pack (parallelSlot u) (by
    intro s
    simp only [parallelSlot, Function.comp_apply, heSpinSwap, Equiv.swap_apply_left,
      Equiv.swap_apply_right, and_comm]
    split_ifs <;> simp [exchange_minus])

theorem parallelLift_triplet (u : H1) : parallelLift u ∈ heTripletSpace := by
  rw [mem_heTripletSpace]
  apply Subtype.ext
  apply PiLp.ext
  intro s
  change parallelSlot u (s ∘ heSpinSwap) = parallelSlot u s
  simp [parallelSlot, heSpinSwap, and_comm]

theorem parallelLift_energy (u : H1) :
    formEnergy 2 (graphFormVector (parallelLift u)) = energyOf (minus u) := by
  rw [← coulombFormOperator_inner, graph_form, heSpin_sum]
  have he (s) : (parallelLift u).val s = parallelSlot u s := rfl
  simp [he, parallelSlot, form_zero, energyOf]

theorem parallelLift_mass (u : H1) :
    ‖fermionGraphValue 2 (parallelLift u)‖ ^ 2 = ‖val (minus u)‖ ^ 2 := by
  rw [graphValue_norm_sq]
  change ∑ s, ‖val (parallelSlot u s)‖ ^ 2 = _
  simp [heSpin_sum, parallelSlot, show val 0 = 0 from rfl]

theorem lift_singlet {u : H1} (h : exchange u = u) : lift u ∈ heSingletSpace := by
  rw [mem_heSingletSpace]
  apply Subtype.ext
  apply PiLp.ext
  intro s
  change slot u (s ∘ heSpinSwap) = -slot u s
  rw [heSpin_cases s, heSpin_swap]
  generalize s 0 = a
  generalize s 1 = b
  fin_cases a <;> fin_cases b <;> simp [slot, h]

section
attribute [local irreducible] coulombFormOperator fermionGraph fermionGraphValue lift E form
  graphFormVector formEnergy

theorem exchange_orthogonal {u v : H1} (hu : exchange u = u) (hv : exchange v = -v) :
    ⟪val u, val v⟫_ℂ = 0 ∧ form u v = 0 := by
  have hi := exchange_inner u v
  have hq := exchange_form u v
  rw [hu,hv,show val (-v) = -val v from rfl,inner_neg_right] at hi
  simp only [hu, hv, ← lift_form, map_neg, inner_neg_right] at hq
  exact ⟨neg_eq_self.mp hi, (lift_form u v).symm.trans (neg_eq_self.mp hq)⟩

theorem split_energy (u : H1) : energyOf u = energyOf (plus u) + energyOf (minus u) := by
  have a := (exchange_orthogonal (exchange_plus u) (exchange_minus u)).2
  have b := exchange_form (minus u) (plus u)
  simp only [exchange_minus, exchange_plus, ← lift_form, map_neg, inner_neg_left] at b
  unfold energyOf
  conv_lhs => rw [← split u]
  rw [← lift_form] at a
  simp only [← lift_form, map_add, inner_add_left, inner_add_right, neg_eq_self.mp b,
    a, add_zero, zero_add, Complex.add_re]

theorem split_mass (u : H1) :
    ‖val u‖ ^ 2 = ‖val (plus u)‖ ^ 2 + ‖val (minus u)‖ ^ 2 := by
  have e : val u = val (plus u) + val (minus u) := congrArg val (split u).symm
  rw [e]
  simp only [sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _
    (exchange_orthogonal (exchange_plus u) (exchange_minus u)).1

def Ground (u : H1) : Prop :=
  ‖val u‖ ^ 2 = 1 ∧ WeakEigen 2 (E 2 2) (lift u)

theorem Ground.weak {u : H1} (h : Ground u) (v : H1) :
    form u v = (E 2 2 : ℂ) * ⟪val u, val v⟫_ℂ := by
  rw [← lift_form, he_weak_left h.2, lift_inner]

theorem Ground.weak_right {u : H1} (h : Ground u) (v : H1) :
    form v u = (E 2 2 : ℂ) * ⟪val v, val u⟫_ℂ := by
  rw [← lift_form, h.2, lift_inner]

theorem Ground.energy {u : H1} (h : Ground u) : energyOf u = E 2 2 := by
  rw [← lift_energy, he_weak_energy h.2, lift_mass, h.1, mul_one]

theorem Ground.of_energy {u : H1} (hm : ‖val u‖ ^ 2 = 1) (hq : energyOf u = E 2 2) :
    Ground u := by
  have ev : E 2 2 = OAI.CoulombAtom.energy 2 2 := by simpa only [Nat.cast_ofNat] using E_eq_variational 2 2
  refine ⟨hm, ?_⟩
  rw [ev]
  exact quantum_ground_form_equation (by norm_num) (lift u) ((lift_mass u).trans hm)
    ((lift_energy u).trans (hq.trans ev))

theorem Ground.floor {u : H1} (h : Ground u) (v : H1) (ho : ⟪val u, val v⟫_ℂ = 0) :
    -(5/2 : ℝ) * ‖val v‖ ^ 2 ≤ energyOf v := by
  rw [← lift_mass, ← lift_energy]
  exact real_he_ground_floor ((lift_mass u).trans h.1) h.2 _ ((lift_inner _ _).trans ho)

theorem Ground.phase {u v : H1} (h : Ground u) (hv : Ground v) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ v = z • u := by
  obtain ⟨z,hz,e⟩ := real_he_ground_unique_phase ((lift_mass u).trans h.1) h.2
    ((lift_mass v).trans hv.1) hv.2
  exact ⟨z,hz,lift_injective (e.trans (map_smul lift z u).symm)⟩

end

theorem singlet_swap {Φ : fermionGraph 2} (h : Φ ∈ heSingletSpace) (s : Spins 2) :
    Φ.val (s ∘ heSpinSwap) = -Φ.val s :=
  congrArg (fun F : fermionGraph 2 => F.val s) ((mem_heSingletSpace Φ).mp h)

def extract (Φ : fermionGraph 2) : H1 := c⁻¹ • Φ.val (heSpin 0 1)

theorem extract_symmetric {Φ : fermionGraph 2} (h : Φ ∈ heSingletSpace) :
    exchange (extract Φ) = extract Φ := by
  have e : exchange (Φ.val (heSpin 0 1)) = Φ.val (heSpin 0 1) := by
    have he := (mem_fermionSpace_ae (sectorGraphValue 2 Φ.val)).mp Φ.property
      heSpinSwap (heSpin 0 1)
    simp only [sectorGraphValue_apply, singlet_swap h] at he
    apply weakGraphValue_injective (sectorDirections 2)
    apply Lp.ext
    let f := val (Φ.val (heSpin 0 1))
    filter_upwards [he, exchange_val (Φ.val (heSpin 0 1)),
      (permuteConfiguration_preserving heSpinSwap).quasiMeasurePreserving.ae
        (Lp.coeFn_neg f)] with x hx hy hz
    rw [permuteConfiguration_apply] at hz
    change (-f) (x ∘ heSpinSwap) = _ * f x at hx
    rw [hz] at hx
    simp only [heSpinSwap, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide),
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, Pi.neg_apply, neg_inj] at hx
    exact hy.trans hx
  rw [extract, map_smul, e]

theorem lift_extract {Φ : fermionGraph 2} (h : Φ ∈ heSingletSpace) : lift (extract Φ) = Φ := by
  have ha (i j) : Φ.val (heSpin j i) = -Φ.val (heSpin i j) := by
    rw [← heSpin_swap, singlet_swap h]
  have hz (i) : Φ.val (heSpin i i) = 0 := by
    apply smul_right_injective (↥H1) (show (2 : ℂ) ≠ 0 by norm_num)
    change (2 : ℂ) • Φ.val (heSpin i i) = (2 : ℂ) • (0 : H1)
    exact (two_smul ℂ _).trans ((eq_neg_iff_add_eq_zero.mp (ha i i)).trans (smul_zero _).symm)
  apply Subtype.ext
  apply PiLp.ext
  intro s
  rw [lift_slot, heSpin_cases s]
  generalize s 0 = a
  generalize s 1 = b
  fin_cases a <;> fin_cases b <;>
    simp [slot, extract_symmetric h, hz, ha 0 1, show c • extract Φ = Φ.val (heSpin 0 1)
      from smul_inv_smul₀ c_ne _]


theorem extract_ground {Φ : fermionGraph 2} (hn : ‖fermionGraphValue 2 Φ‖ ^ 2 = 1)
    (h : WeakEigen 2 (E 2 2) Φ) : Ground (extract Φ) := by
  unfold Ground
  rw [← lift_mass, lift_extract (he_ground_singlet h)]
  exact ⟨hn,h⟩

theorem represents_unique {u v : H1} {φ : Wave} (hu : Represents u φ) (hv : Represents v φ) :
    u = v := weakGraphValue_injective (sectorDirections 2) (Lp.ext (hu.trans hv.symm))

theorem rep_exchange {u : H1} {φ : Wave} (hu : Represents u φ)
    (hs : ∀ x y, φ x y = φ y x) : exchange u = u := by
  refine represents_unique ?_ hu
  filter_upwards [exchange_val u, (permuteConfiguration_preserving heSpinSwap).quasiMeasurePreserving.ae
    hu] with x hx hy
  rw [permuteConfiguration_apply] at hy
  rw [hx, hy]
  simp only [amp, Function.comp_apply, heSpinSwap, Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact hs _ _

def symmetricRep (u : H1) : Wave := fun x y => (val u ![x,y] + val u ![y,x]) / 2

theorem symmetricRep_symm (u : H1) (x y) : symmetricRep u x y = symmetricRep u y x := by
  rw [symmetricRep, symmetricRep, add_comm]

theorem symmetricRep_rep {u : H1} (h : exchange u = u) : Represents u (symmetricRep u) := by
  have e := exchange_val u
  rw [h] at e
  filter_upwards [e] with x hx
  have a : ![x 0, x 1] = x := (finTwoArrowEquiv Space).symm_apply_apply x
  have b : ![x 1, x 0] = x ∘ heSpinSwap := by
    funext i
    fin_cases i <;> simp [heSpinSwap]
  rw [amp, symmetricRep, a, b, ← hx]
  ring

def Matches (Φ : fermionGraph 2) (φ : Wave) : Prop :=
  (∀ x y, φ x y = φ y x) ∧ ∀ s, ∀ᵐ x : X, graphComponent s none Φ x =
    if s 0 = 0 ∧ s 1 = 1 then c * amp φ x
    else if s 0 = 1 ∧ s 1 = 0 then -c * amp φ x else 0

theorem matches_lift {u : H1} {φ : Wave} (h : Represents u φ)
    (hs : ∀ x y, φ x y = φ y x) : Matches (lift u) φ := by
  refine ⟨hs, fun s => ?_⟩
  change ∀ᵐ x, val (slot u s) x = _
  unfold slot
  rw [rep_exchange h hs]
  filter_upwards [h, Lp.coeFn_smul c (val u), Lp.coeFn_smul (-c) (val u),
    Lp.coeFn_zero ℂ 2 (volume : Measure X)] with x hx hy hz hw
  split_ifs
  · exact hy.trans (congrArg (c * ·) hx)
  · exact hz.trans (congrArg (-c * ·) hx)
  · exact hw

theorem Matches.rep {Φ : fermionGraph 2} {φ : Wave} (h : Matches Φ φ) :
    Represents (extract Φ) φ := by
  have e := h.2 (heSpin 0 1)
  simp only [spin0, spin1, and_self, ↓reduceIte] at e
  filter_upwards [e,Lp.coeFn_smul c⁻¹ (graphComponent (heSpin 0 1) none Φ)] with x hx hy
  refine hy.trans ?_
  change c⁻¹ * graphComponent (heSpin 0 1) none Φ x = _
  rw [hx, inv_mul_cancel_left₀ c_ne]

theorem ground_iff {Φ : fermionGraph 2} :
    (‖fermionGraphValue 2 Φ‖ ^ 2 = 1 ∧ WeakEigen 2 (E 2 2) Φ) ↔
      ∃ φ : Wave, Matches Φ φ ∧ Ground (extract Φ) ∧ lift (extract Φ) = Φ := by
  constructor
  · rintro ⟨hn,h⟩
    have hs := he_ground_singlet h
    refine ⟨symmetricRep (extract Φ), ?_, extract_ground hn h, lift_extract hs⟩
    have m := matches_lift (symmetricRep_rep (extract_symmetric hs)) (symmetricRep_symm _)
    rwa [lift_extract hs] at m
  rintro ⟨_,_,⟨hn,h⟩,he⟩
  rw [← lift_mass, he] at hn
  rw [he] at h
  exact ⟨hn,h⟩

def Gap (φ : Wave) (Δ : ℝ) : Prop :=
  ∀ v : H1, (∫ x, star (amp φ x) * val v x) = 0 →
    (E 2 2 + Δ) * ‖val v‖ ^ 2 ≤ energyOf v

theorem rep_inner {u : H1} {φ : Wave} (h : Represents u φ) (v : H1) :
    ⟪val u, val v⟫_ℂ = ∫ x, star (amp φ x) * val v x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]
  exact mul_comm _ _

end HeSpatial
open HeSpatial

theorem he_ground_spatial_of_graph {Φ : fermionGraph 2} (hn : ‖fermionGraphValue 2 Φ‖ ^ 2 = 1)
    (h : WeakEigen 2 (E 2 2) Φ) :
    ∃ φ : Wave, IsHeGroundSpatialSinglet φ ∧ Matches Φ φ := by
  obtain ⟨φ,hφ,_⟩ := ground_iff.mp ⟨hn,h⟩
  exact ⟨φ,⟨Φ,hn,h,hφ⟩,hφ⟩

theorem real_he_ground_spatial_exists : ∃ φ : Wave, IsHeGroundSpatialSinglet φ := by
  obtain ⟨Φ,hn,h⟩ := real_he_ground_exists
  obtain ⟨φ,hφ,_⟩ := he_ground_spatial_of_graph hn h
  exact ⟨φ,hφ⟩

variable {φ : Wave}

theorem he_ground_spatial_iff : IsHeGroundSpatialSinglet φ ↔
    (∀ x y, φ x y = φ y x) ∧ ∃ u : H1, Represents u φ ∧ Ground u := by
  constructor
  · rintro ⟨Φ,hn,h,hs,hc⟩
    exact ⟨hs,extract Φ,Matches.rep (Φ := Φ) ⟨hs,hc⟩,extract_ground hn h⟩
  rintro ⟨hs,u,hr,hg⟩
  exact ⟨HeSpatial.lift u,(lift_mass _).trans hg.1,hg.2,matches_lift hr hs⟩

theorem IsHeGroundSpatialSinglet.spatial (h : IsHeGroundSpatialSinglet φ) :
    ∃ u : H1, Represents u φ ∧ Ground u := (he_ground_spatial_iff.mp h).2

theorem IsHeGroundSpatialSinglet.weak (h : IsHeGroundSpatialSinglet φ) (u : H1)
    (hr : Represents u φ) (v : H1) : form u v = (E 2 2 : ℂ) * ⟪val u, val v⟫_ℂ := by
  obtain ⟨w,hw,hg⟩ := h.spatial
  rw [represents_unique hr hw]
  exact hg.weak v

theorem IsHeGroundSpatialSinglet.bare_gap (h : IsHeGroundSpatialSinglet φ) : Gap φ heBareGap := by
  obtain ⟨u,hu,hg⟩ := h.spatial
  intro v ho
  rw [heBareGap, add_sub_cancel]
  exact hg.floor v ((rep_inner hu v).trans ho)

namespace HeSpatial


private theorem neg_haar {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V]
    [(volume : Measure V).IsAddHaarMeasure] : (volume : Measure V).IsNegInvariant := inferInstance

local instance : (volume : Measure X).IsNegInvariant := neg_haar

theorem neg_preserving : MeasurePreserving (fun x : X => -x) :=
  Measure.measurePreserving_neg _

theorem neg_integral {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : X → A) :
    (∫ x, f (-x)) = ∫ x, f x :=
  neg_preserving.integral_comp (ContinuousLinearEquiv.neg ℝ : X ≃L[ℝ] X).toHomeomorph.measurableEmbedding f

theorem hePair_even (x : X) : he1sPair (-x) = he1sPair x := by
  simp [he1sPair, he1sOrbital]

theorem hePair_real (x : X) : conj (he1sPair x) = he1sPair x := by
  simp only [he1sPair, he1sOrbital, map_mul, Complex.conj_ofReal]

private theorem mkH1 (f : X → ℂ) (d : Fin 2 × Fin 3 → X → ℂ)
    (hf : MemLp f 2) (hd : ∀ k, MemLp (d k) 2)
    (hw : ∀ k, IsWeakDerivative (sectorDirections 2 k) f (d k)) :
    ∃ v : H1, (val v : X → ℂ) =ᵐ[volume] f ∧
      ∀ i a, (grad v i a : X → ℂ) =ᵐ[volume] d (i,a) := by
  let A : WeakGraphAmbient X (Fin 2 × Fin 3) := WithLp.toLp 2 fun k => match k with
    | none => hf.toLp _
    | some j => (hd j).toLp _
  have hm : A ∈ H1 := (mem_weakGraph _ _).mpr fun k =>
    (hw k).congr_ae hf.coeFn_toLp.symm (hd k).coeFn_toLp.symm
  exact ⟨⟨A,hm⟩,hf.coeFn_toLp,fun i a => (hd (i,a)).coeFn_toLp⟩

private theorem symmetry_phase {u : H1} (h : Ground u)
    (e : X ≃L[ℝ] X) (he : MeasurePreserving e)
    (hn : ∀ i x, nuc i (e x) = nuc i x) (hs : ∀ x, sep (e x) = sep x)
    (f : X → ℂ) (d : Fin 2 × Fin 3 → X → ℂ)
    (hf : ∀ x, ‖f x‖ = ‖val u (e x)‖)
    (hd : ∀ k x, ‖d k x‖ = ‖u.val (some k) (e x)‖)
    (mf : MemLp f 2) (md : ∀ k, MemLp (d k) 2)
    (hw : ∀ k, IsWeakDerivative (sectorDirections 2 k) f (d k)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ᵐ x, f x = z * val u x := by
  obtain ⟨v,hv,hg⟩ := mkH1 f d mf md hw
  have hi (a b : L) (ha : ∀ᵐ x, ‖a x‖ = ‖b (e x)‖) : ‖a‖ ^ 2 = ‖b‖ ^ 2 := by
    rw [l2_norm_sq,l2_norm_sq, ← he.integral_comp e.toHomeomorph.measurableEmbedding
      (fun x => ‖b x‖ ^ 2)]
    exact integral_congr_ae (ha.mono fun _ hx => congrArg (· ^ 2) hx)
  have hp (w : X → ℝ) (hw' : ∀ x, w (e x) = w x) : pot w v v = pot w u u := by
    unfold pot
    rw [← he.integral_comp e.toHomeomorph.measurableEmbedding (fun x =>
      ⟪val u x / (Real.sqrt (w x) : ℂ), val u x / (Real.sqrt (w x) : ℂ)⟫_ℂ)]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    simp only [inner_self_eq_norm_sq_to_K, norm_div, hx, hf, hw']
  have hq : energyOf v = energyOf u := by
    have hk (i a) : ⟪grad v i a, grad v i a⟫_ℂ = ⟪grad u i a, grad u i a⟫_ℂ := by
      have eq := hi (grad v i a) (grad u i a) ((hg i a).mono fun x hx =>
        (congrArg norm hx).trans (hd (i,a) x))
      rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow,← RCLike.ofReal_pow,eq]
    simp only [energyOf,form,hk,hp sep hs,show ∀ i, pot (nuc i) v v = pot (nuc i) u u from
      fun i => hp _ (hn i)]
  have hm := hi (val v) (val u) (hv.mono fun x hx => (congrArg norm hx).trans (hf x))
  obtain ⟨z,hz,rfl⟩ := h.phase (v := v) (.of_energy (hm.trans h.1) (hq.trans h.energy))
  refine ⟨z,hz,hv.symm.trans ?_⟩
  exact Lp.coeFn_smul z (val u)

theorem Ground.overlap_ne {u : H1} (h : Ground u) :
    (∫ x, star (he1sPair x) * val u x) ≠ 0 := by
  let s := heSpin 0 1
  have ht := hePairCoeff_eq (fermionGraphValue 2 (lift u)) s
  rw [hePairCoeff_integral] at ht
  have e : (fermionGraphValue 2 (lift u)).val s = c • val u := by
    change val (slot u (heSpin 0 1)) = _
    simp only [slot,spin0,spin1,and_self,↓reduceIte]
    rfl
  rw [e] at ht
  have hspin : heSingletSpin s = c := by
    simp only [s, heSingletSpin, spin0, spin1, and_self, ↓reduceIte, c]
  rw [hspin] at ht
  intro hzero
  apply mul_ne_zero c_ne (he_ground_overlap_ne ((lift_mass _).trans h.1) h.2)
  rw [← ht]
  refine Eq.trans (b := c * (∫ x, star (he1sPair x) * val u x)) ?_ (by rw [hzero,mul_zero])
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c (val u)] with x hx
  rw [hx]
  exact mul_left_comm _ _ _

theorem Ground.even {u : H1} (h : Ground u) : ∀ᵐ x, val u (-x) = val u x := by
  let e : X ≃L[ℝ] X := ContinuousLinearEquiv.neg ℝ
  have he : MeasurePreserving e := neg_preserving
  have hw (k) : IsWeakDerivative (sectorDirections 2 k)
      (fun x => val u (-x)) (fun x => -u.val (some k) (-x)) := by
    have hd := ((mem_weakGraph _ _).mp u.property k).comp_linearEquiv e he
      (w := -sectorDirections 2 k) (neg_neg _)
    intro f hf hc
    have hh := hd f hf hc
    simp only [Function.comp_apply, lineDeriv_neg, Complex.ofReal_neg, mul_neg, integral_neg,
      neg_inj] at hh
    simp only [neg_mul,integral_neg,neg_neg]
    exact hh
  obtain ⟨z,_,hz⟩ := symmetry_phase h e he (by intros; simp [e,nuc])
    (by intro x; change ‖-x 0 - -x 1‖ = ‖x 0 - x 1‖; rw [neg_sub_neg,norm_sub_rev])
    _ _ (fun _ => rfl) (fun _ _ => norm_neg _)
    ((Lp.memLp _).comp_measurePreserving neg_preserving)
    (fun k => ((Lp.memLp (u.val (some k))).comp_measurePreserving neg_preserving).neg) hw
  change ∀ᵐ x, val u (-x) = z * val u x at hz
  have hh : (∫ x, star (he1sPair x) * val u x) = z * (∫ x, star (he1sPair x) * val u x) := by
    conv_lhs => rw [← neg_integral (fun x => star (he1sPair x) * val u x)]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    rw [hePair_even,hx,mul_left_comm]
  have heq : z = 1 := mul_right_cancel₀ h.overlap_ne (hh.symm.trans (one_mul _).symm)
  simpa only [heq, one_mul] using hz

theorem Ground.real_phase {u : H1} (h : Ground u) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ᵐ x, conj (z * val u x) = z * val u x := by
  have hw (k) : IsWeakDerivative (sectorDirections 2 k)
      (fun x => conj (val u x)) (fun x => conj (u.val (some k) x)) := by
    intro f hf hc
    have hh := congrArg (conj : ℂ → ℂ) ((mem_weakGraph _ _).mp u.property k f hf hc)
    simp only [map_neg, ← integral_conj, map_mul,Complex.conj_ofReal] at hh
    exact hh
  obtain ⟨z,_,hz⟩ := symmetry_phase h (ContinuousLinearEquiv.refl ℝ X)
    (MeasurePreserving.id _) (fun _ _ => rfl) (fun _ => rfl)
    _ _ (fun _ => Complex.norm_conj _) (fun _ _ => Complex.norm_conj _)
    (Lp.memLp (val u)).star (fun k => (Lp.memLp (u.val (some k))).star) hw
  change ∀ᵐ x, conj (val u x) = z * val u x at hz
  let a := ∫ x, star (he1sPair x) * val u x
  have ha : a ≠ 0 := h.overlap_ne
  have e : conj a = z * a := by
    unfold a
    rw [← integral_conj, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    simp only [Complex.star_def, map_mul, hePair_real, hx, mul_left_comm]
  refine ⟨conj a / ↑‖a‖, by simp [ha], ?_⟩
  filter_upwards [hz] with x hx
  rw [map_mul,map_div₀,starRingEnd_self_apply,Complex.conj_ofReal,hx,e]
  ring

end HeSpatial

theorem IsHeGroundSpatialSinglet.even (h : IsHeGroundSpatialSinglet φ) :
    ∀ᵐ x, amp φ (-x) = amp φ x := by
  obtain ⟨u,hr,hg⟩ := h.spatial
  filter_upwards [hg.even, hr, neg_preserving.quasiMeasurePreserving.ae hr] with x hx hy hz
  exact hz.symm.trans (hx.trans hy)

theorem IsHeGroundSpatialSinglet.real_phase (h : IsHeGroundSpatialSinglet φ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ᵐ x, conj (z * amp φ x) = z * amp φ x := by
  obtain ⟨u,hr,hg⟩ := h.spatial
  obtain ⟨z,hz,he⟩ := hg.real_phase
  exact ⟨z,hz,by filter_upwards [hr,he] with x hx hy; rwa [← hx]⟩

end
end AtomicIonization.Unconditional
