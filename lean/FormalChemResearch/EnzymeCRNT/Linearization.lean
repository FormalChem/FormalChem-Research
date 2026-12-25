module

public import FormalChemResearch.EnzymeCRNT.Triple

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Chemlib.Kinetics Matrix
open scoped Fin.CommRing

abbrev Concentration (m r : ℕ) := Species m r → ℝ

structure KineticChoice (m r : ℕ) where
  association : Fin m → ℝ
  ratio : Fin m → ℝ
  turnover : Fin m → ℝ
  feedback : Fin r → ℝ

namespace KineticChoice
variable {m r n : ℕ} [NeZero m] (p : KineticChoice m r) (σ : Assignment m r)

def Positive : Prop := (∀ i, 0 < p.association i) ∧ (∀ i, 0 < p.ratio i) ∧
  (∀ i, 0 < p.turnover i) ∧ ∀ a, 0 < p.feedback a

def ref : Concentration m r :=
  Sum.elim (fun i => (1+p.ratio i)/p.association i)
    (Sum.elim (fun i => 1/p.turnover i) (fun a => 1/p.feedback a))

def rates (j : Fin (m*3)) : ℝ :=
  let z := finProdFinEquiv.symm j
  ![p.association z.1 / enzyme σ p.ref z.1,
    p.ratio z.1 * p.turnover z.1, p.turnover z.1] z.2

def db (v : Concentration m r) (i : Fin m) :=
  p.association i * v (.inl i) - p.ratio i*p.turnover i*v (.inr (.inl i)) +
  (1+p.ratio i) * (σ i).elim 0 (fun a => p.feedback a * v (.inr (.inr a)))

def dc (v : Concentration m r) (i : Fin m) := p.turnover i * v (.inr (.inl i))

omit [NeZero m] in
theorem channel_rates (i : Fin m) (j : Fin 3) :
    p.rates σ (channel i j) = ![p.association i / enzyme σ p.ref i,
      p.ratio i * p.turnover i, p.turnover i] j := by
  simp only [rates,channel,Equiv.symm_apply_apply]

omit [NeZero m] in
theorem ref_positive (h : p.Positive) : IsPos p.ref := by
  rintro (i | i | a)
  · exact div_pos (add_pos zero_lt_one (h.2.1 i)) (h.1 i)
  · exact one_div_pos.mpr (h.2.2.1 _)
  · exact one_div_pos.mpr (h.2.2.2 _)

omit [NeZero m] in
theorem rates_positive (h : p.Positive) : PosRates (p.rates σ) := by
  intro j
  obtain ⟨⟨i,t⟩,rfl⟩ := finProdFinEquiv.surjective j
  change 0 < p.rates σ (channel i t)
  rw [channel_rates]
  fin_cases t
  · exact div_pos (h.1 _) (enzyme_pos σ (p.ref_positive h) _)
  · exact mul_pos (h.2.1 _) (h.2.2.1 _)
  · exact h.2.2.1 _

theorem steady (h : p.Positive) : (cycleNetwork σ).IsPosEquilibrium (p.rates σ) p.ref := by
  refine ⟨p.ref_positive h,steady_of_common_throughput (t := 1) (p.rates_positive σ h) ?_⟩
  intro i
  have ha := h.1 i
  have hc := h.2.2.1 i
  have he := enzyme_pos σ (p.ref_positive h) i
  simp only [binding,catalytic,channel_rates]
  change p.association i / enzyme σ p.ref i *
    ((1+p.ratio i)/p.association i * enzyme σ p.ref i) -
    p.ratio i*p.turnover i*(1/p.turnover i) = 1 ∧ p.turnover i*(1/p.turnover i) = 1
  constructor <;> field_simp
  ring

omit [NeZero m] in
theorem line_binding (h : p.Positive) (v : Concentration m r) (i : Fin m) :
    HasDerivAt (fun t : ℝ => binding σ (p.rates σ) (p.ref+t • v) i) (p.db σ v i) 0 := by
  have hd (j) : HasDerivAt (fun t : ℝ => (p.ref+t • v) j) (v j) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (v j)).const_add (p.ref j))
  have ha := h.1 i
  simp only [binding,channel_rates,enzyme,db]
  cases hi : σ i with
  | none =>
    simpa using ((hd (.inl i)).const_mul (p.association i)).fun_sub
      ((hd (.inr (.inl i))).const_mul (p.ratio i*p.turnover i))
  | some a =>
    have he := h.2.2.2 a
    convert (((hd (.inl i)).mul (hd (.inr (.inr a)))).const_mul
      (p.association i / p.ref (.inr (.inr a)))).fun_sub
      ((hd (.inr (.inl i))).const_mul (p.ratio i*p.turnover i)) using 1
    · rfl
    simp [ref]
    field_simp
    ring

omit [NeZero m] in
theorem line_catalytic (v : Concentration m r) (i : Fin m) :
    HasDerivAt (fun t : ℝ => catalytic (p.rates σ) (p.ref+t • v) i) (p.dc v i) 0 := by
  simp only [catalytic,channel_rates]
  have hd := ((hasDerivAt_id' (0 : ℝ)).mul_const (v (.inr (.inl i)))).const_add
    (p.ref (.inr (.inl i)))
  simpa [dc] using hd.const_mul (p.turnover i)

variable {σ} (q : Coordinates σ n)

def J := LinearMap.toMatrix' (fderiv ℝ (q.reduced (p.rates σ) p.ref) 0).toLinearMap

theorem jac_apply (v : Vec n) :
    fderiv ℝ (q.reduced (p.rates σ) p.ref) 0 v = p.J q *ᵥ v := by
  simp [J]

theorem linearization (h : p.Positive) (v : Vec n) (i : Fin m) :
    let w := q.lift v
    let z := q.lift (p.J q *ᵥ v)
    z (.inl i) = p.dc w (i-1) - p.db σ w i ∧
    z (.inr (.inl i)) = p.db σ w i - p.dc w i := by
  have hf := ((q.smooth (p.rates σ) p.ref).differentiable one_ne_zero 0).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hd := hf.comp_hasDerivAt_of_eq 0 hl (by simp)
  rw [jac_apply] at hd
  have der : HasDerivAt (fun t : ℝ =>
      (cycleNetwork σ).massActionVF (p.rates σ) (p.ref + t • q.lift v))
      (q.lift (p.J q *ᵥ v)) 0 := by
    apply (q.lift.hasFDerivAt.comp_hasDerivAt 0 hd).congr_of_eventuallyEq
    filter_upwards with t
    simp only [Function.comp_apply,Coordinates.reduced,map_smul]
    exact (q.right _ (ReactionNetworkSystem.netFlux_mem
      (ratedCycle σ _ (p.rates_positive σ h)) _)).symm
  have e (t : ℝ) := substrate_velocity σ (p.rates σ) (p.ref + t • q.lift v) (i-1)
  simp only [sub_add_cancel] at e
  have dx := hasDerivAt_pi.mp der (.inl i)
  have dc' := hasDerivAt_pi.mp der (.inr (.inl i))
  simp_rw [e] at dx
  simp_rw [complex_velocity] at dc'
  exact ⟨dx.unique ((p.line_catalytic σ _ _).fun_sub (p.line_binding σ h _ _)),
    dc'.unique ((p.line_binding σ h _ _).fun_sub (p.line_catalytic σ _ _))⟩
