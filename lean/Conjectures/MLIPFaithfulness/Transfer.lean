import Conjectures.MLIPFaithfulness.SaddlePersistence
import Conjectures.MLIPFaithfulness.OERFaithfulness
import Conjectures.MLIPFaithfulness.PhysicalDRC
import Conjectures.MLIPFaithfulness.HERFaithfulness

/-! From the unique local continuations to electrochemical observables.
The reference and predicted free energies use the same branch throughout.
All ranking margins concern reference quantities and error budgets. -/

open MLIPFaithfulness Metric Real Conjectures.ElectrocatalysisGlobalLimits
namespace Conjectures.MLIPFaithfulness
noncomputable section

/-- A forward barrier compares two sites on the same pair of surfaces.
Different steps and catalysts may have different configuration spaces. -/
structure Surface where
  E : Type
  [group : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  V : E → ℝ
  W : E → ℝ
  F : ℝ
  G : ℝ
  D : ℝ
  growth : 0 ≤ G

attribute [instance] Surface.group Surface.inner Surface.finite

structure Correction where
  reference : ℝ
  predicted : ℝ
  ε : ℝ
  bound : |predicted - reference| ≤ ε

/-- The vibrational correction includes the entropy contribution. The electronic
value is evaluated at the continued stationary point, determined below. -/
structure FreeEnergyDecomposition (s : Surface) where
  x : s.E
  R : ℝ
  γ : ℝ
  L : ℝ
  H : ℝ
  r : ℝ
  bounds : LocalBounds s.V s.W x R γ L s.F H
  energy : EnergyBounds s.V s.W x R s.G s.D
  inside : r ≤ R
  curvature : H + L * r ≤ γ / 2
  force : 2 * s.F / γ ≤ r
  vib : Correction
  solv : Correction
  ref : Correction

namespace FreeEnergyDecomposition
variable {s : Surface} (a : FreeEnergyDecomposition s)

def point : s.E :=
  (saddle_persistence_half a.bounds a.inside a.curvature a.force).choose

theorem continued : Continuation s.W a.x a.r a.point ∧ ‖a.point - a.x‖ ≤ 2*s.F/a.γ :=
  let h := (saddle_persistence_half a.bounds a.inside a.curvature a.force).choose_spec
  ⟨h.1, h.2.2⟩

def εel := s.D + 2*s.G*s.F^2*(a.γ⁻¹)^2
def εcorr := a.vib.ε + a.solv.ε + a.ref.ε
def εeff := a.εel + a.εcorr
def correction := a.vib.reference + a.solv.reference + a.ref.reference
def mlCorrection := a.vib.predicted + a.solv.predicted + a.ref.predicted
def G := s.V a.x + a.correction
def mlG := s.W a.point + a.mlCorrection
def δG := a.mlG - a.G

theorem electronic_error : |s.W a.point - s.V a.x| ≤ a.εel := by
  obtain ⟨hy, hd⟩ := a.continued
  have hg := s.growth
  refine (stationary_value_error a.bounds a.energy
    (closedBall_subset_closedBall a.inside hy.1)).trans ?_
  calc
    _ ≤ s.D + s.G / 2 * (2*s.F/a.γ)^2 := by gcongr
    _ = a.εel := by unfold εel; rw [div_eq_mul_inv (2*s.F)]; ring

theorem correction_error : |a.mlCorrection - a.correction| ≤ a.εcorr := by
  unfold mlCorrection correction εcorr
  rw [add_sub_add_comm, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add a.vib.bound a.solv.bound)) a.ref.bound)

theorem free_energy_error : |a.δG| ≤ a.εeff := by
  unfold δG mlG G
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add a.electronic_error a.correction_error)

theorem εeff_nonneg : 0 ≤ a.εeff := (abs_nonneg _).trans a.free_energy_error

/-- The two continuations in the barrier estimate coincide with the points
used to compute all state and transition-state free energies. -/
theorem forward_barrier_error (b : FreeEnergyDecomposition s) :
    |(a.mlG - b.mlG) - (a.G - b.G)| ≤ a.εeff + b.εeff := by
  obtain ⟨y, w, hy, hw, h⟩ := barrier_error_closed a.bounds b.bounds a.energy b.energy
    s.growth a.inside a.curvature a.force b.inside b.curvature b.force
  rw [a.continued.1.2.2 y hy.1 hy.2.1, b.continued.1.2.2 w hw.1 hw.2.1] at h
  have hc := (abs_sub _ _).trans (add_le_add a.correction_error b.correction_error)
  unfold mlG G εeff εel
  rw [show s.W a.point + a.mlCorrection - (s.W b.point + b.mlCorrection) -
      (s.V a.x + a.correction - (s.V b.x + b.correction)) =
      (s.W a.point - s.W b.point - (s.V a.x - s.V b.x)) +
      (a.mlCorrection - a.correction - (b.mlCorrection - b.correction)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add h hc).trans (le_of_eq (by ring)))

end FreeEnergyDecomposition

/-- The convention in UnicyclicECatParams.k0Fwd. -/
def symmetricEa (α B g g' : ℝ) := B - α * (g' - g)

theorem symmetricEa_delta (α B B' g g' h h' : ℝ) :
    symmetricEa α B' h h' - symmetricEa α B g g' =
      (B' - B) - α * ((h' - g') - (h - g)) := by
  unfold symmetricEa
  ring

theorem symmetricEa_error {α B B' g g' h h' ε : ℝ} (hb : |B' - B| ≤ ε) :
    |symmetricEa α B' h h' - symmetricEa α B g g'| ≤
      ε + |α| * (|h' - g'| + |h - g|) := by
  rw [symmetricEa_delta]
  refine (abs_sub _ _).trans (add_le_add hb ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)

theorem transition_energy_eq (α B g g' : ℝ) :
    symmetricEa α B g g' + (1-α)*g + α*g' = B + g := by
  unfold symmetricEa
  ring

variable {m : ℕ} {s : Fin m → Surface}

abbrev Sites (s : Fin m → Surface) := ∀ i, FreeEnergyDecomposition (s i)

def referenceG (x : Sites s) := fun i => (x i).G
def predictedG (x : Sites s) := fun i => (x i).mlG
def errors (x : Sites s) := predictedG x - referenceG x
def budgets (x : Sites s) := fun i => (x i).εeff

theorem errors_mem (x : Sites s) : errors x ∈ ErrorBox (budgets x) :=
  fun i => (x i).free_energy_error

theorem predicted_eq (x : Sites s) : referenceG x + errors x = predictedG x :=
  add_sub_cancel _ _

section OERTransfer
open OER
variable {a b : Fin 3 → Surface}

/-- The three sites are OH, O and OOH in that order. -/
theorem mlip_oer_pds_preserved_of_local_bounds (x : Sites a) (U : ℝ) (i : Fin 4)
    {ε : ℝ} (he : ∀ j, budgets x j ≤ ε) (hm : ε < margin U (referenceG x) i) :
    (∀ j ≠ i, steps U (predictedG x) j < steps U (predictedG x) i) ∧
      |eta U (predictedG x) - eta U (referenceG x)| ≤ 2*ε := by
  have hd : errors x ∈ ErrorBox (fun _ => ε) := fun j => (errors_mem x j).trans (he j)
  have hn := (abs_nonneg _).trans (hd 0)
  rw [← predicted_eq]
  exact ⟨(unique_iff _ _ _ hn).mpr hm _ hd, eta_bound _ _ hd⟩

def oerResponse (U : ℝ) (x : Sites a) (δ : Energy) := eta U (referenceG x + δ)

private theorem continuous_response (U : ℝ) (x : Sites a) :
    Continuous (oerResponse U x) := by
  unfold oerResponse eta Papers.ElectrocatalysisScalingWall.theoOverpotentialOER
  apply Continuous.sub _ continuous_const
  refine Continuous.finset_sup'_apply (f := fun i δ => steps U (referenceG x + δ) i)
    Finset.univ_nonempty ?_
  intro i _
  simp_rw [step_affine]
  unfold score linearScore
  fun_prop

private theorem compact_box (ε : Energy) : IsCompact (ErrorBox ε) := by
  have eq : ErrorBox ε = Set.Icc (-ε) ε := by
    ext δ
    simp [ErrorBox, abs_le, Pi.le_def, forall_and]
  rw [eq]
  exact isCompact_Icc

/-- Exact separation of the two independent response ranges. Lower η wins. -/
theorem mlip_oer_ranking_preserved_of_local_bounds (x : Sites a) (y : Sites b) (U : ℝ)
    (h : sSup (oerResponse U x '' ErrorBox (budgets x)) <
         sInf (oerResponse U y '' ErrorBox (budgets y))) :
    eta U (predictedG x) < eta U (predictedG y) := by
  obtain ⟨_, hi⟩ := ((compact_box _).image (continuous_response U x)).exists_isGreatest
    (Set.Nonempty.image _ ⟨_, errors_mem x⟩)
  obtain ⟨_, lo⟩ := ((compact_box _).image (continuous_response U y)).exists_isLeast
    (Set.Nonempty.image _ ⟨_, errors_mem y⟩)
  rw [← predicted_eq x, ← predicted_eq y]
  exact (product_ranking_iff lo hi).mpr h _ (errors_mem y) _ (errors_mem x)

/-- A joint constraint can retain correlations across the two catalysts. -/
theorem mlip_oer_joint_ranking_of_local_bounds (x : Sites a) (y : Sites b) (U : ℝ)
    (C : Set (Energy × Energy)) (hc : IsClosed C) (hd : (errors y, errors x) ∈ C)
    (h : 0 < sInf ((fun p : Energy × Energy => oerResponse U y p.1 - oerResponse U x p.2) ''
      ((ErrorBox (budgets y) ×ˢ ErrorBox (budgets x)) ∩ C))) :
    eta U (predictedG x) < eta U (predictedG y) := by
  let S := (ErrorBox (budgets y) ×ˢ ErrorBox (budgets x)) ∩ C
  have hm : (errors y, errors x) ∈ S := ⟨⟨errors_mem y, errors_mem x⟩, hd⟩
  have hs : IsCompact S := ((compact_box _).prod (compact_box _)).inter_right hc
  have hf : Continuous (fun p : Energy × Energy =>
      oerResponse U y p.1 - oerResponse U x p.2) :=
    ((continuous_response U y).comp continuous_fst).sub
      ((continuous_response U x).comp continuous_snd)
  obtain ⟨_, lo⟩ := (hs.image hf).exists_isLeast (Set.Nonempty.image _ ⟨_, hm⟩)
  rw [← predicted_eq x, ← predicted_eq y]
  exact (joint_ranking_iff (S := S) (oerResponse U y) (oerResponse U x) lo).mpr h
    (errors y, errors x) hm

/-- A sufficient reference gap requiring no optimization over error boxes. -/
theorem mlip_oer_ranking_of_gap (x : Sites a) (y : Sites b) (U : ℝ) {e f : ℝ}
    (hx : ∀ j, budgets x j ≤ e) (hy : ∀ j, budgets y j ≤ f)
    (h : 2*e + 2*f < eta U (referenceG y) - eta U (referenceG x)) :
    eta U (predictedG x) < eta U (predictedG y) := by
  have bound {c : Fin 3 → Surface} (z : Sites c) {ε : ℝ} (he : ∀ j, budgets z j ≤ ε) :
      |eta U (predictedG z) - eta U (referenceG z)| ≤ 2*ε := by
    rw [← predicted_eq]
    exact eta_bound _ _ (fun j => (errors_mem z j).trans (he j))
  linarith [(abs_le.mp (bound x hx)).2, (abs_le.mp (bound y hy)).1]

end OERTransfer

section HERTransfer

/-- Positive current for every positive Volmer ratio and Tafel prefactor. -/
theorem HER.Model.activity_pos (M : HER.Model) (β g : ℝ) : 0 < M.activity β g := by
  rcases lt_trichotomy M.a 1 with ha | ha | ha
  · unfold HER.Model.activity
    rw [M.flip_current]
    exact mul_pos M.ha (M.flip.current_pos ((lt_div_iff₀ M.ha).mpr (by simpa)) _)
  · rw [M.symmetric_closed ha]
    exact div_pos (mul_pos (by norm_num) (sinh_pos_iff.mpr M.hw)) (cosh_pos _)
  · exact M.current_pos ha _

theorem HER.Model.log_activity_error (M : HER.Model) {β : ℝ} (hb : 0 < β) (g h : ℝ) :
    |log (M.activity β h)/β - log (M.activity β g)/β| ≤ |h-g| := by
  let f := fun z => log (M.activity β z)/β
  have hd : ∀ z ∈ Set.univ, DifferentiableAt ℝ f z :=
    fun z _ => (M.log_current_global hb z).1
  have he : ∀ z ∈ Set.univ, ‖deriv f z‖ ≤ 1 :=
    fun z _ => by rw [Real.norm_eq_abs]; exact (M.log_current_global hb z).2
  simpa only [Real.norm_eq_abs, one_mul, f] using
    (convex_univ.norm_image_sub_le_of_norm_deriv_le hd he (Set.mem_univ g) (Set.mem_univ h))

/-- The two catalysts may have different positive kinetic prefactors.
The margin is measured in free-energy units. -/
theorem mlip_her_vht_ranking_preserved_of_local_bounds {a b : Surface}
    (x : FreeEnergyDecomposition a) (y : FreeEnergyDecomposition b)
    (A B : HER.Model) {β : ℝ} (hb : 0 < β)
    (h : x.εeff + y.εeff < log (A.activity β x.G)/β - log (B.activity β y.G)/β) :
    B.activity β y.mlG < A.activity β x.mlG := by
  have hx := (A.log_activity_error hb x.G x.mlG).trans x.free_energy_error
  have hy := (B.log_activity_error hb y.G y.mlG).trans y.free_energy_error
  apply (log_lt_log_iff (B.activity_pos _ _) (A.activity_pos _ _)).mp
  apply (div_lt_div_iff_of_pos_right hb).mp
  linarith [(abs_le.mp hx).1, (abs_le.mp hy).2]

end HERTransfer

section CycleTransfer
open DRC
variable [NeZero m]

/-- Retain the kinetic parameters of p and rebuild the thermochemistry from
intermediate and absolute transition-state free energies. -/
def cycle (p : UnicyclicECatParams m) (G Z : Fin m → ℝ) : UnicyclicECatParams m :=
  { p with G0 := G
           Ea := fun i => symmetricEa (p.α i) (Z i - G i) (G i) (G (i+1)) }

variable (p : UnicyclicECatParams m) (x z : Sites s)

def referenceCycle := cycle p (referenceG x) (referenceG z)
def predictedCycle := cycle p (predictedG x) (predictedG z)

theorem cycle_forward (G Z : Fin m → ℝ) (i : Fin m) :
    (cycle p G Z).Ea i + p.α i * (cycle p G Z).dG0 i = Z i - G i := by
  exact sub_add_cancel _ _

theorem cycle_transition (G Z : Fin m → ℝ) (i : Fin m) :
    (cycle p G Z).Ea i + (1-p.α i)*G i + p.α i*G (i+1) = Z i :=
  (transition_energy_eq _ _ _ _).trans (sub_add_cancel _ _)

/-- The same initial state contributes to the forward barrier and the
reaction free energy. The next state enters only the latter. -/
theorem cycle_activation_error (i : Fin m) :
    |(predictedCycle p x z).Ea i - (referenceCycle p x z).Ea i| ≤
      (budgets z i + budgets x i) + |p.α i| * (|errors x (i+1)| + |errors x i|) :=
  symmetricEa_error ((z i).forward_barrier_error (x i))

/-- Substitution into the physical parameters cancels the shared state terms
exactly. Only the absolute transition-state error enters the row shift. -/
theorem cycle_shift :
    predictedCycle p x z = independentShift (referenceCycle p x z) (errors z) (errors x) := by
  unfold predictedCycle referenceCycle independentShift
  change cycle p (predictedG x) (predictedG z) =
    { cycle p (referenceG x) (referenceG z) with
      G0 := referenceG x + errors x
      Ea := fun i => (cycle p (referenceG x) (referenceG z)).Ea i + errors z i -
        (1-p.α i)*errors x i - p.α i*errors x (i+1) }
  rw [predicted_eq x]
  unfold cycle
  congr 1
  funext i
  simp only [symmetricEa, errors, Pi.sub_apply]
  ring

/-- A positive endpoint sum certifies strict pairwise order of the derivatives
of log flux. The same local data also control the symmetric barrier errors. -/
theorem mlip_unicyclic_drc_preserved_of_local_bounds {η : ℝ} (hη : 0 < η)
    {i k : Fin m} (hik : i ≠ k)
    (h : let q := referenceCycle p x z
         0 < ∑ j, endpoint p.β (budgets x j)
           (terms q η i j * exp (-p.β * budgets z i) -
            terms q η k j * exp (p.β * budgets z k))) :
    control (predictedCycle p x z) η k < control (predictedCycle p x z) η i ∧
    ∀ j, |(predictedCycle p x z).Ea j - (referenceCycle p x z).Ea j| ≤
      (budgets z j + budgets x j) + |p.α j| * (|errors x (j+1)| + |errors x j|) := by
  refine ⟨?_, cycle_activation_error p x z⟩
  rw [cycle_shift]
  exact (independent_control_iff (referenceCycle p x z) hη hik
    (u := budgets z) (v := budgets x) (fun j => (z j).εeff_nonneg)
    (fun j => (x j).εeff_nonneg)).mpr h _ (errors_mem z) _ (errors_mem x)

/-- When symmetric barriers are held fixed, the same state errors affect
both rows and columns. A general linear map allows shared descriptors. -/
theorem mlip_unicyclic_shared_drc_of_local_bounds {n : ℕ} {a : Fin n → Surface}
    (d : Sites a) (c : Fin m → Fin n → ℝ) {η : ℝ} (hη : 0 < η) {i k : Fin m}
    (hg : ∀ j, errors x j = linearScore (c j) (errors d))
    (ha : (predictedCycle p x z).Ea = (referenceCycle p x z).Ea)
    (h : let q := referenceCycle p x z
         0 < ∑ j, endpoint p.β (radius (c j) (budgets d))
           (terms q η i j * exp (-p.β *
             radius (zCoeff q c i - zCoeff q c k) (budgets d)) - terms q η k j)) :
    control (predictedCycle p x z) η k < control (predictedCycle p x z) η i := by
  have eq : predictedCycle p x z = stateShift (referenceCycle p x z)
      (fun j => linearScore (c j) (errors d)) := by
    rw [← funext hg]
    unfold stateShift
    change predictedCycle p x z = { referenceCycle p x z with G0 := referenceG x + errors x }
    rw [predicted_eq x]
    unfold predictedCycle referenceCycle cycle
    congr 1
  rw [eq]
  exact shared_control (referenceCycle p x z) c hη (ε := budgets d) h _ (errors_mem d)

end CycleTransfer
end
end Conjectures.MLIPFaithfulness
