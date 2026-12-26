module

public import FormalChemResearch.RefinedBMV.PathExpansion
public import FormalChemResearch.RefinedBMV.Golden

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open Matrix Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section
variable {d : ℕ}

theorem word_map {F : Type} [FunLike F (Mat d) (Mat d)] [RingHomClass F (Mat d) (Mat d)]
    (f : F) (A B : Mat d) (n m : ℕ) :
    f (wordSum A B n m) = wordSum (f A) (f B) n m := by
  induction n generalizing m with
  | zero => simp [wordSum]
  | succ n ih =>
    induction m with
    | zero => simp [wordSum]
    | succ m jh => rw [wordSum.eq_3,wordSum.eq_3 (f A),map_add,map_mul,map_mul,ih,jh]

theorem word_continuous (B : Mat d) (n m : ℕ) : Continuous fun A => wordSum A B n m := by
  induction n generalizing m with
  | zero => simp [wordSum]; exact continuous_const
  | succ n ih =>
    induction m with
    | zero => simp only [wordSum.eq_2]; fun_prop
    | succ m jh =>
      simp only [wordSum.eq_3]
      exact (continuous_id.mul (ih (m+1))).add (continuous_const.mul jh)

theorem power_basis {A : Mat d} (ha : A.PosSemidef) (t : ℝ) :
    basisChange ha.isHermitian.eigenvectorUnitary (A^t) =
      diagonal (fun i => ((ha.isHermitian.eigenvalues i ^ t : ℝ) : ℂ)) := by
  rw [CFC.rpow_def,cfc_nnreal_eq_real _ _ ha.nonneg,ha.isHermitian.cfc_eq,
    IsHermitian.cfc,basisChange,← Unitary.conjStarAlgAut_mul_apply]
  simp
  intro i
  simp [max_eq_left (ha.eigenvalues_nonneg i)]

def diagonalDefect (a : Fin 3 → ℝ) (B : Mat 3) (n : ℕ) : ℝ :=
  average (diagReal a) B n 5 -
    ((diagReal (fun i => a i ^ ((n:ℝ)/5))*B)^5).trace.re

theorem defect_basis {A : Mat 3} (ha : A.PosSemidef) (B : Mat 3) (n : ℕ) :
    average A B n 5 - ((A^((n:ℝ)/5)*B)^5).trace.re =
      diagonalDefect ha.isHermitian.eigenvalues (basisChange ha.isHermitian.eigenvectorUnitary B) n := by
  unfold diagonalDefect average
  rw [← trace_change ha.isHermitian.eigenvectorUnitary (wordSum A B n 5),
    ← trace_change ha.isHermitian.eigenvectorUnitary ((A^((n:ℝ)/5)*B)^5),
    word_map, map_pow,map_mul,power_basis ha,show basisChange ha.isHermitian.eigenvectorUnitary A =
      diagReal ha.isHermitian.eigenvalues from ha.isHermitian.conjStarAlgAut_star_eigenvectorUnitary]
  rfl

theorem diagonal_permute (a : Fin 3 → ℝ) (B : Mat 3) (n : ℕ) (p : Equiv.Perm (Fin 3)) :
    diagonalDefect a B n = diagonalDefect (a ∘ p) (B.submatrix p p) n := by
  let f := Matrix.reindexAlgEquiv ℂ ℂ p.symm
  have tr (A : Mat 3) : A.trace = (f A).trace :=
    (Equiv.sum_comp p (fun i => A i i)).symm
  have perm (x : Fin 3 → ℝ) : f (diagReal x) = diagReal (x ∘ p) := by
    ext i j
    change diagReal x (p i) (p j) = _
    simp [diagReal,diagonal_apply]
  unfold diagonalDefect average
  rw [tr (wordSum _ B _ _),tr ((_ * B)^5),word_map,map_pow,map_mul,perm,perm]
  rfl

theorem diagonal_continuous (B : Mat 3) (n : ℕ) : Continuous fun a => diagonalDefect a B n := by
  have hd : Continuous diagReal := (show Continuous (fun a : Fin 3 → ℝ =>
    fun i => (a i:ℂ)) by fun_prop).matrix_diagonal
  have he : Continuous (fun a : Fin 3 → ℝ => fun i => a i ^ ((n:ℝ)/5)) :=
    continuous_pi fun i => (Real.continuous_rpow_const (by positivity)).comp (continuous_apply i)
  have hc := (word_continuous B n 5).comp hd
  have hp := hd.comp he
  unfold diagonalDefect average
  exact ((Complex.continuous_re.comp hc.matrix_trace).div_const _).sub
    (Complex.continuous_re.comp ((hp.mul continuous_const).pow 5).matrix_trace)

def StrictCharts (n : ℕ) : Prop :=
  ∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) → StrictMono a →
    ∃ g : Gaps, ∀ q i, ChartBound g (quinticWeight a n) q i

theorem diagonal_of_charts {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i) {B : Mat 3}
    (hb : B.PosSemidef) (n : ℕ)
    (hr : ∃ g : Gaps, ∀ q i, ChartBound g (quinticWeight a n) q i) : 0 ≤ diagonalDefect a B n := by
  obtain ⟨g,cert⟩ := hr
  rw [diagonalDefect,path_expansion ha]
  exact walks_of_charts hb (quinticWeight_mono_vertex ha n 0) (quinticWeight_mono_vertex ha n 1)
    (quinticWeight_mono_vertex ha n 2) (quinticWeight_nonneg ha n) cert

theorem conjectureE_of_strictCharts {n : ℕ} (hr : StrictCharts n) : ConjectureE 3 n 5 := by
  intro A B hA hB
  rw [Nat.cast_ofNat,← sub_nonneg,defect_basis hA]
  let p := Tuple.sort hA.isHermitian.eigenvalues
  rw [diagonal_permute _ _ _ p]
  let a := hA.isHermitian.eigenvalues ∘ p
  have hmono : Monotone a := Tuple.monotone_sort _
  have hpos (i : Fin 3) : 0 ≤ a i := hA.eigenvalues_nonneg (p i)
  let b := fun t : ℝ => fun i : Fin 3 => a i + t*(i.val+1:ℝ)
  have lim : Tendsto b (𝓝[>] 0) (𝓝 a) := by
    have hc : Continuous b := by unfold b; fun_prop
    simpa [b] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h : (basisChange hA.isHermitian.eigenvectorUnitary B).PosSemidef := by
    rw [basisChange,Unitary.conjStarAlgAut_star_apply]
    exact hB.conjTranspose_mul_mul_same _
  apply ge_of_tendsto (((diagonal_continuous _ n).tendsto a).comp lim)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hx (i : Fin 3) : 0 < b t i := add_pos_of_nonneg_of_pos (hpos i) (by positivity)
  apply diagonal_of_charts (fun i => (hx i).le) (h.submatrix p) n
  apply hr _ hx
  intro i j hij
  exact add_lt_add_of_le_of_lt (hmono hij.le)
    (mul_lt_mul_of_pos_left (by exact_mod_cast Nat.add_lt_add_right hij 1) ht')

theorem quintic_of_charts (h : ∀ n : ℕ, 0 < n → StrictCharts n) :
    (∀ n : ℕ, 0 < n → ConjectureE 3 n 5) ∧
    (∀ n : ℕ, 0 < n → ConjectureL 3 n 5) ∧
    (∀ n : ℕ, 0 < n → ConjectureL 3 5 n) ∧
    (∀ H B : Mat 3, H.IsHermitian → B.PosSemidef → 0 ≤ continuousDefect 5 H B) := by
  have e (n : ℕ) (hn : 0 < n) := conjectureE_of_strictCharts (h n hn)
  have l (n : ℕ) (hn : 0 < n) := conjectureL_of_E (by decide : 0 < 5) (e n hn)
  refine ⟨e,l,fun n hn => conjectureL_swap (l n hn),fun H B hH hB => ?_⟩
  exact continuum_of_E (by decide) ((eventually_gt_atTop 0).mono e) hH hB

end
end FormalChemResearch.RefinedBMV
