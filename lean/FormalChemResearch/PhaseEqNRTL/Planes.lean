module

public import FormalChemResearch.PhaseEqNRTL.FourPhase

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

open Chemlib.Thermodynamics
abbrev plane (a : Triple) := potentialDifferential a
def regularExtension (p : RegParams) (z : Triple) :=
  ∑ i, z i * Real.log (z i) + interaction p z
def Below (p : RegParams) (a : Triple) :=
  ∀ z ∈ closedComposition 3, plane a z ≤ regularExtension p z

theorem extension_cont (p : RegParams) : Continuous (regularExtension p) := by
  apply Continuous.add
  · exact continuous_finsetSum _ fun i _ => Real.continuous_mul_log.comp (continuous_apply i)
  · unfold interaction; fun_prop

theorem vertex_in (k : Fin 3) : Pi.single k (1:ℝ) ∈ closedComposition 3 := by
  constructor
  · intro i; simp [Pi.single_apply]; split <;> norm_num
  · change ∑ i, Pi.single k (1:ℝ) i = 1
    simp

variable {p : RegParams} {a z : Triple}

theorem plane_nonpos (ha : Below p a) (i : Fin 3) : a i ≤ 0 := by
  have h := ha _ (vertex_in i)
  fin_cases i <;> norm_num [plane,regularExtension,interaction,Pi.single_apply,Fin.sum_univ_three] at h ⊢
  all_goals exact h

theorem plane_interior (ha : Below p a) (hz : z ∈ closedComposition 3)
    (eq : plane a z = regularExtension p z) : z ∈ OpenSimplex 3 := by
  have norm : ∑ i, z i = 1 := hz.2
  refine ⟨fun i => ?_,norm⟩
  by_contra! bad
  have zero := le_antisymm bad (hz.1 i)
  obtain ⟨j,hj⟩ : ∃ j, 0 < z j := by
    by_contra! hn
    have h := Finset.sum_nonpos (s := Finset.univ) fun j _ => hn j
    linarith
  have ne : i ≠ j := fun e => hj.ne' (e ▸ zero)
  let y (s : ℝ) := z + s • (Pi.single i (1:ℝ) - Pi.single j (1:ℝ))
  let f (s : ℝ) := (z j-s)*Real.log (z j-s) + interaction p (y s) - plane a (y s)
  have dy : DifferentiableAt ℝ y 0 := by unfold y; fun_prop
  have df : DifferentiableAt ℝ f 0 := by
    unfold f interaction
    fun_prop (disch := simpa using hj.ne')
  obtain ⟨s,hs,lt⟩ := entropy_descent df hj
  have yi : y s i = s := by simp [y,ne,zero]
  have yj : y s j = z j-s := by simp [y,ne.symm,sub_eq_add_neg]
  have same (k : Fin 3) (hi : k ≠ i) (hj' : k ≠ j) : y s k = z k :=
    by simp [y,hi,hj']
  have hy : y s ∈ closedComposition 3 := by
    constructor
    · intro k
      by_cases u : k=i
      · rw [u,yi]; exact hs.1.le
      by_cases v : k=j
      · rw [v,yj]; exact (sub_pos.mpr hs.2).le
      rw [same k u v]; exact hz.1 k
    · change ∑ k, y s k = 1
      simp [y,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,norm]
  let E (u : ℝ) := u*Real.log u
  have diff (k : Fin 3) : E (y s k)-E (z k) = (if k=i then E s else 0) +
      (if k=j then E (z j-s) - E (z j) else 0) := by
    by_cases u : k=i
    · subst k; simp [yi,zero,ne,E]
    by_cases v : k=j
    · subst k; simp [yj,u]
    simp [same k u v,u,v]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => diff k)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,E] at h
  have le := ha _ hy
  unfold regularExtension at eq le
  simp only [f,show y 0 = z by simp [y],sub_zero] at lt
  linarith

theorem plane_contact (ha : Below p a) (hz : z ∈ OpenSimplex 3)
    (eq : plane a z = regularExtension p z) : regSolChemPot p z = a := by
  have localMin : IsLocalMin (fun y => regSolGmix p y - plane a y) z := by
    filter_upwards [(orthant_open 3).mem_nhds hz.1] with y hy
    let s := ∑ i, y i
    have hs : 0 < s := Finset.sum_pos (fun i _ => hy i) Finset.univ_nonempty
    have hw : s⁻¹ • y ∈ closedComposition 3 := by
      refine ⟨fun i => (mul_pos (inv_pos.mpr hs) (hy i)).le,?_⟩
      change ∑ i, (s⁻¹ • y) i = 1
      simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
      exact inv_mul_cancel₀ hs.ne'
    have h : plane a (s⁻¹ • y) ≤ regSolGmix p (s⁻¹ • y) := by
      rw [regSolGmix_simplex p hw.2]; exact ha _ hw
    rw [map_smul,smul_eq_mul,regSolGmix,nrtlGmix_homogeneous (inv_pos.mpr hs)] at h
    change regSolGmix p z - plane a z ≤ regSolGmix p y - plane a y
    rw [eq,show regSolGmix p z = regularExtension p z from regSolGmix_simplex p hz.2,sub_self]
    exact sub_nonneg.mpr ((mul_le_mul_iff_of_pos_left (inv_pos.mpr hs)).mp h)
  have h := localMin.hasFDerivAt_eq_zero ((nrtl_hasFDerivAt (τ := p.table) (G := unitWeights)
    (by decide) (fun _ _ => one_pos) hz.1).sub (plane a).hasFDerivAt)
  ext i
  simpa [regSolChemPot,plane,Pi.single_apply,mul_ite,sub_eq_zero] using
    DFunLike.congr_fun h (Pi.single i 1)

theorem optimal_plane (p : RegParams) :
    ∃ a, Below p a ∧ ∀ b, Below p b → ∑ i, b i ≤ ∑ i, a i := by
  obtain ⟨w,_,hw⟩ := (closedCompact 3).exists_isMinOn ⟨_,toClosed center_mem⟩
    (extension_cont p).continuousOn
  let c := regularExtension p w
  let base : Triple := fun _ => c
  have hb : Below p base := by
    intro u hu
    have e : plane base u = c := by
      simp [plane,base,← Finset.mul_sum,show ∑ i, u i = 1 from hu.2]
    exact e.trans_le (hw hu)
  have hc : 0 ≤ -c := neg_nonneg.mpr (plane_nonpos hb 0)
  let K := Icc (fun _ : Fin 3 => 3*c) (0:Triple) ∩ {u | Below p u}
  have compact : IsCompact K := by
    apply isCompact_Icc.inter_right
    rw [show {u | Below p u} = ⋂ y ∈ closedComposition 3,
      {u | plane u y ≤ regularExtension p y} by ext; simp [Below]]
    apply isClosed_iInter; intro y
    apply isClosed_iInter; intro _
    exact isClosed_le (by simp only [plane,potentialDifferential_apply]; fun_prop) continuous_const
  have member : base ∈ K := ⟨⟨fun _ => by change 3*c ≤ c; linarith,plane_nonpos hb⟩,hb⟩
  obtain ⟨u,hu,maxU⟩ := compact.exists_isMaxOn ⟨base,member⟩
    (f := fun b : Triple => ∑ i, b i) (by fun_prop)
  refine ⟨u,hu.2,fun b h => ?_⟩
  by_cases l : ∀ i, 3*c ≤ b i
  · exact maxU (show b ∈ K from ⟨⟨l,plane_nonpos h⟩,h⟩)
  push Not at l
  obtain ⟨i,hi⟩ := l
  have low : ∑ j, base j ≤ ∑ j, u j := maxU member
  simp [base] at low
  have le := Finset.single_le_sum (s := Finset.univ) (f := fun j => -b j)
    (fun j _ => neg_nonneg.mpr (plane_nonpos h j)) (Finset.mem_univ i)
  rw [Finset.sum_neg_distrib] at le
  linarith
