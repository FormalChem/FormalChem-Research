module

public import FormalChemResearch.PhaseEqNRTL.Witness

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

open Chemlib.Thermodynamics

def closedComposition (n : ℕ) : Set (Amounts n) :=
  {z | ∀ i, 0 ≤ z i} ∩ {z | ∑ i, z i = 1}

theorem closedCompact (n : ℕ) : IsCompact (closedComposition n) := by
  have h := isCompact_range
    (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ (Fin n)).continuous
  rw [Convexity.StdSimplex.range_toFun_comp_weights] at h
  convert h using 1
  ext; simp [closedComposition]

theorem toClosed {z : Amounts n} (hz : z ∈ OpenSimplex n) : z ∈ closedComposition n :=
  ⟨fun i => (hz.1 i).le,hz.2⟩

theorem entropy_descent {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0)
    {r : ℝ} (hr : 0 < r) : ∃ s ∈ Ioo (0:ℝ) r, s * Real.log s + f s < f 0 := by
  have slopes := hf.hasDerivAt.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
  have small : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 r :=
    Ioo_mem_nhdsGT hr
  suffices h : ∀ᶠ s in 𝓝[>] (0:ℝ), s * Real.log s + f s < f 0 from (small.and h).exists
  filter_upwards [small, slopes.eventually (Iio_mem_nhds (lt_add_one (deriv f 0))),
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (-(deriv f 0 + 1)))]
    with s hs hd hl
  change _root_.slope f 0 s < deriv f 0 + 1 at hd
  rw [slope_def_field,sub_zero,div_lt_iff₀ hs.1] at hd
  linarith [mul_lt_mul_of_pos_right hl hs.1]

private theorem sep_cont : ContinuousOn separated (closedComposition 3) := by
  apply continuousOn_finsetSum
  intro i _
  apply (Real.continuous_mul_log.comp (continuous_apply i)).continuousOn.add
  unfold correction
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  exact fun z hz => (add_pos_of_pos_of_nonneg one_pos (hz.1 i)).ne'

private theorem interior_minimum {z : Amounts 3} (hz : z ∈ closedComposition 3)
    (hm : IsMinOn separated (closedComposition 3) z) : z ∈ OpenSimplex 3 := by
  have norm : ∑ i, z i = 1 := hz.2
  refine ⟨fun i => ?_, norm⟩
  by_contra! h
  have hi := le_antisymm h (hz.1 i)
  obtain ⟨j,hj⟩ : ∃ j, 0 < z j := by
    by_contra! all
    have := Finset.sum_nonpos (s := Finset.univ) fun j _ => all j
    linarith
  have ne : i ≠ j := by rintro rfl; linarith
  let f (s : ℝ) := correction s + localG (z j - s)
  have hd : DifferentiableAt ℝ f 0 := by
    unfold f localG correction
    fun_prop (disch := (norm_num <;> first | positivity | linarith))
  obtain ⟨s,hs,lt⟩ := entropy_descent hd hj
  let w : Amounts 3 := fun k => if k = i then s else if k = j then z j - s else z k
  have delta (u : ℝ → ℝ) : ∑ k, u (w k) =
      ∑ k, u (z k) + (u s - u 0) + (u (z j-s) - u (z j)) := by
    have eq (k : Fin 3) : u (w k) = u (z k) + (if k=i then u s-u 0 else 0) +
        (if k=j then u (z j-s)-u (z j) else 0) := by
      by_cases a : k = i
      · subst k; simp [w, hi, ne]
      by_cases b : k = j
      · subst k; simp [w,a]
      simp [w,a,b]
    simp only [eq,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hw : w ∈ closedComposition 3 := by
    constructor
    · intro k; unfold w
      split_ifs <;> first | exact hz.1 k | linarith [hs.1,hs.2]
    · change ∑ i, w i = 1
      have e := delta id
      simp only [id_eq,norm] at e
      linarith
  have he : separated z ≤ separated w := hm hw
  unfold separated at he
  rw [delta] at he
  simp only [f,localG,sub_zero,zero_mul,zero_add] at he lt
  linarith

theorem potential_at_minimum (hg : ∀ i j, 0 < G i j) (hx : x ∈ OpenSimplex n)
    (hm : IsMinOn (nrtlGmix τ G) (OpenSimplex n) x) (i : Fin n) :
    nrtlChemPot τ G x i = nrtlGmix τ G x := by
  let m := nrtlGmix τ G x
  let L := potentialDifferential (fun _ : Fin n => m)
  have eval (z : Amounts n) : L z = m * ∑ k, z k := by simp [L,Finset.mul_sum]
  have localMin : IsLocalMin (fun z => nrtlGmix τ G z - L z) x := by
    filter_upwards [(orthant_open n).mem_nhds hx.1] with w hw
    let s := ∑ k, w k
    let : Nonempty (Fin n) := ⟨i⟩
    have hs : 0 < s := Finset.sum_pos (fun j _ => hw j) Finset.univ_nonempty
    have hy : s⁻¹ • w ∈ OpenSimplex n := by
      refine ⟨fun j => mul_pos (inv_pos.mpr hs) (hw j), ?_⟩
      change ∑ k, (s⁻¹ • w) k = 1
      simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
      exact inv_mul_cancel₀ hs.ne'
    have h : m ≤ nrtlGmix τ G (s⁻¹ • w) := hm hy
    rw [nrtlGmix_homogeneous (inv_pos.mpr hs), ← div_eq_inv_mul, le_div_iff₀ hs] at h
    change m - L x ≤ nrtlGmix τ G w - L w
    rw [eval, eval, show ∑ k, x k = 1 from hx.2, mul_one, sub_self]
    exact sub_nonneg.mpr h
  have e := localMin.hasFDerivAt_eq_zero ((nrtl_hasFDerivAt (τ := τ)
    (Nat.zero_lt_of_lt i.isLt) hg hx.1).sub L.hasFDerivAt)
  have e' := DFunLike.congr_fun e (Pi.single i 1)
  simpa [L, Pi.single_apply, mul_ite, sub_eq_zero, m] using e'

structure IsThreePhaseEquilibrium (μ : Amounts 3 → Amounts 3) (x y z : Amounts 3) : Prop where
  xy : IsCommonTangentEquilibrium μ x y
  xz : IsCommonTangentEquilibrium μ x z
  yz : y ≠ z

abbrev IsThreePhaseEquilibriumNRTL (A B : Matrix (Fin 3) (Fin 3) ℝ) :=
  IsThreePhaseEquilibrium (nrtlChemPot A B)

theorem nrtl_symmetric_strict_LLLE :
    ∃ x y z, IsThreePhaseEquilibriumNRTL nrtlLLLETau nrtlLLLEG x y z := by
  obtain ⟨u,hu,hmin⟩ := (closedCompact 3).exists_isMinOn ⟨_,toClosed center_mem⟩ sep_cont
  have h := interior_minimum hu hmin
  have minG (w : Amounts 3) (hw : w ∈ OpenSimplex 3) : witnessG u ≤ witnessG w := by
    rw [nrtl_LLLE_simplex_formula h.2,nrtl_LLLE_simplex_formula hw.2]
    exact hmin (toClosed hw)
  have asym : ¬ (u 0 = u 1 ∧ u 1 = u 2) := by
    rintro ⟨a,b⟩
    have norm : ∑ i, u i = 1 := h.2
    rw [Fin.sum_univ_three] at norm
    have eq : u = nrtlCenter := by
      ext i; fin_cases i <;> dsimp [nrtlCenter] <;> linarith
    have lt := (minG _ (rich_mem 0)).trans_lt (rich_lower 0)
    exact lt.ne (congrArg witnessG eq)
  have hg : ∀ i j, 0 < nrtlLLLEG i j := fun _ _ => Real.exp_pos _
  have mu := potential_at_minimum hg h (show IsMinOn witnessG (OpenSimplex 3) u from
    fun w hw => minG w hw)
  have contact (w : Amounts 3) (hw : w ∈ OpenSimplex 3) (eq : separated w = separated u)
      (ne : u ≠ w) : IsCommonTangentEquilibrium witnessMu u w := by
    have eg : witnessG w = witnessG u := by
      rw [nrtl_LLLE_simplex_formula hw.2,nrtl_LLLE_simplex_formula h.2,eq]
    have mw : IsMinOn witnessG (OpenSimplex 3) w := fun z hz => eg.trans_le (minG z hz)
    refine ⟨h,hw,ne,fun i => (mu i).trans ((potential_at_minimum hg hw mw i).trans eg).symm,?_⟩
    intro z hz
    unfold tpdFromChemPot witnessMu
    simp only [mul_sub,Finset.sum_sub_distrib,nrtl_euler hg hz.1,mu,← Finset.sum_mul,
      show ∑ i, z i = 1 from hz.2,one_mul]
    exact sub_nonneg.mpr (minG z hz)
  let y : Amounts 3 := ![u 1,u 2,u 0]
  let z : Amounts 3 := ![u 2,u 0,u 1]
  have norm : ∑ i, u i = 1 := h.2
  rw [Fin.sum_univ_three] at norm
  refine ⟨u,y,z,contact y ⟨?_,?_⟩ ?_ ?_,contact z ⟨?_,?_⟩ ?_ ?_,?_⟩
  · intro i; fin_cases i <;> apply h.1
  · change ∑ i, y i = 1; simp [y,Fin.sum_univ_three]; linarith
  · simp [separated,y,Fin.sum_univ_three]; ring
  · intro e; exact asym ⟨congrFun e 0,congrFun e 1⟩
  · intro i; fin_cases i <;> apply h.1
  · change ∑ i, z i = 1; simp [z,Fin.sum_univ_three]; linarith
  · simp [separated,z,Fin.sum_univ_three]; ring
  · intro e; exact asym ⟨congrFun e 1 |>.symm,congrFun e 2 |>.symm⟩
  · intro e; exact asym ⟨congrFun e 2,congrFun e 0⟩
