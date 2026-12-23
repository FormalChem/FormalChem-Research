import Conjectures.MLIPFaithfulness.LinearRanking
import Conjectures.ElectrocatalysisGlobalLimits.Core
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Conjectures.MLIPFaithfulness.DRC
open Conjectures.ElectrocatalysisGlobalLimits Real
noncomputable section
variable {m : ℕ} [NeZero m]
abbrev Table (m : ℕ) := Fin m → Fin m → ℝ
def share (t : Table m) (i : Fin m) := (∑ j, t i j) / ∑ k, ∑ j, t k j

variable (p : UnicyclicECatParams m) (η : ℝ)
def terms : Table m := fun i j => exp (p.logTerm0 i j - p.slopeX i j * p.f * η)

def rowShift (i : Fin m) (s : ℝ) : UnicyclicECatParams m :=
  { p with Ea := fun k => if k = i then p.Ea k + s/p.β else p.Ea k }

theorem row_denom (i : Fin m) (s : ℝ) :
    (rowShift p i s).denom η = p.denom η + (exp s - 1) * ∑ j, terms p η i j := by
  rw [UnicyclicECatParams.denom_eq_sum_exp, p.denom_eq_sum_exp]
  have h (k : Fin m) :
      (∑ j, terms (rowShift p i s) η k j) = (∑ j, terms p η k j) +
        if k = i then (exp s - 1) * ∑ j, terms p η i j else 0 := by
    by_cases hk : k = i
    · subst k
      rw [ite_eq_left rfl, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hlog : (rowShift p i s).logTerm0 i j = p.logTerm0 i j + s := by
        simp only [UnicyclicECatParams.logTerm0, rowShift, ite_true]
        have := p.β_pos
        field_simp
        ring
      unfold terms
      rw [hlog, add_sub_right_comm, exp_add]
      change exp _ * exp s = _ + (exp s - 1) * exp (p.logTerm0 i j - p.slopeX i j * p.f * η)
      simp only [rowShift, UnicyclicECatParams.slopeX, UnicyclicECatParams.cumElec]
      ring
    · simp [terms, rowShift, UnicyclicECatParams.logTerm0, hk,
        UnicyclicECatParams.slopeX, UnicyclicECatParams.cumElec]
  change (∑ k, ∑ j, terms (rowShift p i s) η k j) = (∑ k, ∑ j, terms p η k j) + _
  simp_rw [h]
  simp [Finset.sum_add_distrib]

variable {η}

theorem row_derivative (hη : 0 < η) (i : Fin m) :
    HasDerivAt (fun s => log ((rowShift p i s).flux η)) (-(share (terms p η) i)) 0 := by
  let R := ∑ j, terms p η i j
  let N := 1 - exp (-p.nTotal * p.f * η)
  have hN : N ≠ 0 := by
    have hp := p.flux_pos_of_eta_pos hη
    rw [p.flux_eq_exp_ratio] at hp
    exact fun h => by change 0 < N / _ at hp; simp [h] at hp
  have eq (s : ℝ) : log ((rowShift p i s).flux η) =
      log N - log (p.denom η + (exp s - 1)*R) := by
    rw [UnicyclicECatParams.flux_eq_exp_ratio]
    change log (N / (rowShift p i s).denom η) = _
    rw [
      Real.log_div hN ((rowShift p i s).denom_pos η).ne', row_denom]
  simp_rw [eq]
  have hd := (((Real.hasDerivAt_exp 0).sub_const 1).mul_const R).const_add (p.denom η)
  have hh := (hd.log (by simpa using (p.denom_pos η).ne')).const_sub (log N)
  simpa [share, p.denom_eq_sum_exp, R, terms] using hh

/-- The argument is the new dimensionless barrier coordinate, not an increment. -/
def setBarrier (i : Fin m) (w : ℝ) : UnicyclicECatParams m :=
  {p with Ea := fun k => if k = i then -w/p.β else p.Ea k}

theorem physical_derivative (hη : 0 < η) (i : Fin m) :
    HasDerivAt (fun w => log ((setBarrier p i w).flux η)) (share (terms p η) i)
      (-p.β * p.Ea i) := by
  let w₀ := -p.β * p.Ea i
  have eq (w : ℝ) : setBarrier p i w = rowShift p i (w₀ - w) := by
    unfold setBarrier rowShift
    congr 1
    funext k
    split
    · subst k
      have := p.β_pos
      unfold w₀
      field_simp
      ring
    · rfl
  simp_rw [eq]
  have hd := (hasDerivAt_id' w₀).const_sub w₀
  have hr : HasDerivAt (fun s => log ((rowShift p i s).flux η)) (-(share (terms p η) i))
      (w₀ - w₀) := by rw [sub_self]; exact row_derivative p hη i
  simpa [Function.comp_def, w₀] using hr.comp w₀ hd

variable {β : ℝ} {t : Table m} {i k : Fin m}

def perturbed (t : Table m) (β : ℝ) (Z G : Fin m → ℝ) : Table m :=
  fun i j => exp (-β*G j) * (t i j * exp (β*Z i))

theorem compare_iff (ht : ∀ i j, 0 < t i j) (Z G : Fin m → ℝ) :
    share (perturbed t β Z G) k < share (perturbed t β Z G) i ↔
    0 < ∑ j, exp (-β*G j) * (t i j * exp (β*Z i) - t k j * exp (β*Z k)) := by
  have hd : 0 < ∑ l, ∑ j, perturbed t β Z G l j :=
    Finset.sum_pos (fun l _ => Finset.sum_pos (fun j _ =>
      mul_pos (exp_pos _) (mul_pos (ht l j) (exp_pos _))) Finset.univ_nonempty)
        Finset.univ_nonempty
  unfold share
  rw [div_lt_div_iff_of_pos_right hd, ← sub_pos, ← Finset.sum_sub_distrib]
  simp only [perturbed, mul_sub]

def endpoint (β v d : ℝ) := min (exp (-β*v)*d) (exp (β*v)*d)

private theorem endpoint_le (hb : 0 < β) {g v d : ℝ} (hg : |g| ≤ v) :
    endpoint β v d ≤ exp (-β*g)*d := by
  rcases abs_le.mp hg with ⟨l,r⟩
  rcases le_total 0 d with h | h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (by nlinarith)) h)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right
      (exp_le_exp.mpr (by nlinarith)) h)

def worst (β v d : ℝ) := if exp (-β*v)*d ≤ exp (β*v)*d then v else -v

theorem independent_iff (ht : ∀ i j, 0 < t i j) (hb : 0 < β) (hik : i ≠ k)
    {u v : Fin m → ℝ} (hu : ∀ r, 0 ≤ u r) (hv : ∀ r, 0 ≤ v r) :
    (∀ Z ∈ ErrorBox u, ∀ G ∈ ErrorBox v,
      share (perturbed t β Z G) k < share (perturbed t β Z G) i) ↔
    0 < ∑ j, endpoint β (v j) (t i j * exp (-β*u i) - t k j * exp (β*u k)) := by
  let d := fun j => t i j * exp (-β*u i) - t k j * exp (β*u k)
  simp_rw [compare_iff ht]
  constructor
  · intro h
    let Z := fun l => if l = i then -u l else u l
    let G := fun j => worst β (v j) (d j)
    have hz : Z ∈ ErrorBox u := by intro l; unfold Z; split <;> simp [abs_of_nonneg (hu l)]
    have hg : G ∈ ErrorBox v := by
      intro j; unfold G worst; split <;> simp [abs_of_nonneg (hv j)]
    refine (h Z hz G hg).trans_eq (Finset.sum_congr rfl ?_)
    intro j _
    simp only [Z, ite_true, ite_eq_right (Ne.symm hik), mul_neg, ← neg_mul]
    change exp (-β * worst β (v j) (d j)) * d j = endpoint β (v j) (d j)
    unfold worst endpoint
    split
    · exact (min_eq_left (by assumption)).symm
    · rw [neg_mul_neg, min_eq_right (by linarith)]
  · intro h Z hz G hg
    refine h.trans_le (Finset.sum_le_sum fun j _ => (endpoint_le hb (hg j)).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact sub_le_sub (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (by nlinarith [(abs_le.mp (hz i)).1])) (ht i j).le)
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (by nlinarith [(abs_le.mp (hz k)).2])) (ht k j).le)

/-- Correlated row changes, with columns allowed to use the same variables. -/
theorem shared_sufficient {n : ℕ} (ht : ∀ i j, 0 < t i j) (hb : 0 < β)
    (z : Fin m → Fin n → ℝ) {ε δ : Fin n → ℝ} (hδ : δ ∈ ErrorBox ε)
    {G v : Fin m → ℝ} (hg : G ∈ ErrorBox v)
    (h : 0 < ∑ j, endpoint β (v j)
      (t i j * exp (-β * radius (z i - z k) ε) - t k j)) :
    share (perturbed t β (fun l => linearScore (z l) δ) G) k <
    share (perturbed t β (fun l => linearScore (z l) δ) G) i := by
  rw [compare_iff ht]
  have hlin := (abs_le.mp (linear_bound (z i - z k) hδ)).1
  simp only [linearScore, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at hlin
  have he : exp (-β * radius (z i - z k) ε) ≤
      exp (β * linearScore (z i) δ - β * linearScore (z k) δ) := by
    apply exp_le_exp.mpr
    unfold linearScore
    nlinarith
  have hh := mul_pos h (exp_pos (β * linearScore (z k) δ))
  rw [Finset.sum_mul] at hh
  refine hh.trans_le (Finset.sum_le_sum fun j _ => ?_)
  apply (mul_le_mul_of_nonneg_right ((endpoint_le hb (hg j)).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub
      (mul_le_mul_of_nonneg_left he (ht i j).le) (le_refl (t k j))) (exp_pos _).le))
        (exp_pos _).le).trans
  rw [exp_sub]
  exact le_of_eq (by field_simp)

/-- Coefficients of the transition-state energies for a linear map to the states.
    For four states the first state can be fixed and the other three free. -/
def zCoeff {n : ℕ} (c : Fin m → Fin n → ℝ) (i : Fin m) : Fin n → ℝ :=
  fun r => (1-p.α i) * c i r + p.α i * c (i+1) r

def stateShift (G : Fin m → ℝ) : UnicyclicECatParams m := {p with G0 := p.G0 + G}

theorem state_terms {n : ℕ} (c : Fin m → Fin n → ℝ) (δ : Fin n → ℝ) (η : ℝ) :
    terms (stateShift p (fun j => linearScore (c j) δ)) η =
      perturbed (terms p η) p.β (fun i => linearScore (zCoeff p c i) δ)
        (fun j => linearScore (c j) δ) := by
  funext i j
  unfold terms perturbed
  rw [← exp_add, ← exp_add]
  congr 1
  simp only [stateShift, UnicyclicECatParams.logTerm0, UnicyclicECatParams.slopeX,
    UnicyclicECatParams.cumElec, Pi.add_apply, zCoeff, linearScore, add_mul,
    mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem shared_physical {n : ℕ} (c : Fin m → Fin n → ℝ) {ε δ : Fin n → ℝ}
    (hδ : δ ∈ ErrorBox ε) (η : ℝ)
    (h : 0 < ∑ j, endpoint p.β (radius (c j) ε)
      (terms p η i j * exp (-p.β * radius (zCoeff p c i - zCoeff p c k) ε) - terms p η k j)) :
    let q := stateShift p (fun j => linearScore (c j) δ)
    share (terms q η) k < share (terms q η) i := by
  dsimp only
  rw [state_terms]
  exact shared_sufficient (fun _ _ => exp_pos _) p.β_pos (zCoeff p c) hδ
    (fun j => linear_bound (c j) hδ) h

def control (η : ℝ) (i : Fin m) :=
  deriv (fun w => log ((setBarrier p i w).flux η)) (-p.β * p.Ea i)

theorem control_eq (hη : 0 < η) (i : Fin m) : control p η i = share (terms p η) i :=
  (physical_derivative p hη i).deriv

/-- Vary the transition-state energies and the intermediate energies independently
    by compensating the state contributions to the symmetric barriers. -/
def independentShift (Z G : Fin m → ℝ) : UnicyclicECatParams m :=
  { p with G0 := p.G0 + G
           Ea := fun i => p.Ea i + Z i - (1-p.α i)*G i - p.α i*G (i+1) }

theorem independent_terms (Z G : Fin m → ℝ) (η : ℝ) :
    terms (independentShift p Z G) η = perturbed (terms p η) p.β Z G := by
  funext i j
  unfold terms perturbed
  rw [← exp_add, ← exp_add]
  congr 1
  simp only [independentShift, UnicyclicECatParams.logTerm0, UnicyclicECatParams.slopeX,
    UnicyclicECatParams.cumElec, Pi.add_apply]
  ring

theorem independent_control_iff (hη : 0 < η) (hik : i ≠ k)
    {u v : Fin m → ℝ} (hu : ∀ r, 0 ≤ u r) (hv : ∀ r, 0 ≤ v r) :
    (∀ Z ∈ ErrorBox u, ∀ G ∈ ErrorBox v,
      control (independentShift p Z G) η k < control (independentShift p Z G) η i) ↔
    0 < ∑ j, endpoint p.β (v j)
      (terms p η i j * exp (-p.β*u i) - terms p η k j * exp (p.β*u k)) := by
  simp_rw [control_eq _ hη, independent_terms]
  exact independent_iff (fun _ _ => exp_pos _) p.β_pos hik hu hv

theorem shared_control {n : ℕ} (c : Fin m → Fin n → ℝ) {ε : Fin n → ℝ} (hη : 0 < η)
    (h : 0 < ∑ j, endpoint p.β (radius (c j) ε)
      (terms p η i j * exp (-p.β * radius (zCoeff p c i - zCoeff p c k) ε) - terms p η k j)) :
    ∀ δ ∈ ErrorBox ε,
      let q := stateShift p (fun j => linearScore (c j) δ)
      control q η k < control q η i := by
  intro δ hd
  dsimp only
  rw [control_eq _ hη, control_eq _ hη]
  exact shared_physical p c hd η h

end
end Conjectures.MLIPFaithfulness.DRC
