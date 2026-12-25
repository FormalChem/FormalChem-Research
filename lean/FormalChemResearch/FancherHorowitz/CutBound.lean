module

public import FormalChemResearch.FancherHorowitz.CutExcursion
public import FormalChemResearch.FancherHorowitz.Gibbs

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.Cuts
open Function Relation OrderFive
noncomputable section
variable {N : ℕ} {G : Fin N → Fin N → Prop}
open Gibbs Finset
variable [DecidableRel G]

def adjObs (H : Fin N → Fin N → Prop) [DecidableRel H] (W : Fin N → Fin N → ℝ)
    (v : Fin N → ℝ) := drift v (traffic H W)

def BinaryCutBound (H : Fin N → Fin N → Prop) [DecidableRel H] (S : Finset (Fin N))
    (d : Fin N × Fin N → ℝ) (A : Profile H) :=
  ∀ W, (∀ i j, H i j → 0 ≤ W i j) →
    ∑ r, adjObs H W (cutIndicator S) r * mean H W d r ≤
      ∑ r, adjObs H W (cutIndicator S) r * totalData d A r

theorem gap_identity (W : Fin N → Fin N → ℝ) (hw : ∀ i j, G i j → 0 ≤ W i j)
    (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ) :
    (∑ i, ∑ j, traffic G W i j * ((v i - v j) * (mean G W d i + d (i,j)))) = 0 := by
  let K := fun (t : ℝ) (e : Label G) => onLabel G W e + t * (onLabel G W e * d e.val)
  have h0 : K 0 = onLabel G W := by ext; simp [K]
  have hd (e : Label G) : HasDerivAt (fun t => K t e) (K 0 e * d e.val) 0 := by
    rw [h0]
    simpa [K] using (((hasDerivAt_id' (0 : ℝ)).mul_const (onLabel G W e * d e.val)).const_add (onLabel G W e))
  have hrow (r : Fin N) (T : Row G r) :
      cost (fun e : Label G => d e.val) T.edges =
        ∑ a, (if T.usesEdge a then (1 : ℝ) else 0) * d a := by
    let f := fun a => (if T.usesEdge a then (1 : ℝ) else 0) * d a
    have hh : cost (fun e : Label G => d e.val) T.edges = ∑ e : Label G, f e.val := by
      simp [cost,Row.edges,sum_filter,f,ite_mul]
    rw [hh,← sum_subtype (univ.filter (fun a : Fin N × Fin N => G a.1 a.2 ∧ a.1 ≠ a.2))
      (by simp) f,sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases he : a.1 ≠ r ∧ T.parent a.1 = a.2
    · exact ite_eq_left ⟨he.2 ▸ T.valid_edge _ he.1,fun h => he.1 (T.legal.1.only (he.2.trans h.symm))⟩
    simp [f,Row.usesEdge,he]
  have htree (r) : HasDerivAt (fun x => treeSum (network G) (K x) r)
      (treeSum (network G) (K 0) r * mean G W d r) 0 := by
    have h := HasDerivAt.fun_sum (u := trees (network G) r) fun T _ =>
      weight_deriv K (fun e => d e.val) 0 hd T
    convert h using 1
    · rfl
    rw [h0, partition_bridge, ← sum_rows]
    simp only [mass_bridge,hrow,F_vec_eq_avg_G]
    by_cases hn : partition G W r = 0
    · have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun T : Row G r => rowMass W T)
        (fun T _ => by
          unfold rowMass Exchange.productScore
          exact prod_nonneg fun i hi => hw _ _ (T.valid_edge i (mem_erase.mp hi).1))).mp hn
      rw [hn,zero_mul]
      exact (sum_eq_zero fun T ht => by rw [hz T ht,zero_mul]).symm
    exact mul_div_cancel₀ _ hn
  have hz := adjoint_trilinear (network G) (fun x => treeSum (network G) (K x)) K 0
    (mean G W d) v (fun e => d e.val) htree hd (fun t => kirchhoff _ (loopless G) (K t) v)
  rw [h0] at hz
  simp only [partition_bridge] at hz
  let f := fun a : Fin N × Fin N => partition G W a.1 * W a.1 a.2 *
    ((v a.1 - v a.2) * (mean G W d a.1 + d a))
  change ∑ a : Label G, f a.val = 0 at hz
  rw [← sum_subtype (univ.filter (fun a : Fin N × Fin N => G a.1 a.2 ∧ a.1 ≠ a.2))
    (by simp) f,sum_filter,Fintype.sum_prod_type] at hz
  refine Eq.trans ?_ hz
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> by_cases h' : G i j <;> simp [traffic,h,h',f]

theorem binaryCutBound_of_potential {S : Finset (Fin N)} {d : Fin N × Fin N → ℝ}
    {A : Profile G} {ψ : Fin N → ℝ} (_ha : Strict G A) (h : BinaryCutPotential G S d A ψ) :
    BinaryCutBound G S d A := by
  intro W hw
  let v := cutIndicator S
  have hz : (∑ i, ∑ j, traffic G W i j * (ψ i - ψ j)) = 0 := by
    simp only [mul_sub,sum_sub_distrib,sub_eq_zero]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← sum_mul,← sum_mul,balFlux_stationary]
  have hle : 0 ≤ ∑ i, ∑ j, traffic G W i j * (v i - v j) * (totalData d A i + d (i,j)) := by
    rw [← hz]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases he : G i j
    · rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left (h i j he)
      rw [traffic,ite_eq_left he]
      refine mul_nonneg (sum_nonneg fun T _ => ?_) (hw _ _ he)
      unfold rowMass Exchange.productScore
      exact prod_nonneg fun k hk => hw _ _ (T.valid_edge k (mem_erase.mp hk).1)
    simp [traffic,he]
  have he := gap_identity W hw v d
  simp only [← mul_assoc,mul_add,sum_add_distrib,← sum_mul] at he hle
  change (∑ r, drift v (traffic G W) r * mean G W d r) ≤ ∑ r, drift v (traffic G W) r * totalData d A r
  unfold drift
  linarith only [he,hle]

omit [DecidableRel G] in
theorem oneSidedBinaryCut_conjectureC_all_N (G : Fin N → Fin N → Prop) [DecidableRel G]
    (_hLoopless : ∀ a, ¬ G a a) (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hSide : (∀ a ∈ S, Nonempty (InducedInTree G S a)) ∨
      (∀ a ∈ Sᶜ, Nonempty (InducedInTree G Sᶜ a))) (d : Fin N × Fin N → ℝ) :
    ∃ α : Profile G, Strict G α ∧ Identifiable G α ∧
      BinaryCutBound G S d α := by
  obtain ⟨α,hα,φ,hφ⟩ := cut_potential S hS hSc hConn hSide d
  exact ⟨α,hα,hα.isUniquelyConstructable,binaryCutBound_of_potential (ψ := φ) hα hφ⟩

def K22 (i j : Fin 4) := (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val)
def S_K22 : Finset (Fin 4) := {0,1}
def d_K22 : Fin 4 × Fin 4 → ℝ := fun a =>
  if a = (0,3) ∨ a = (1,3) ∨ a = (2,1) then -3 else if a = (3,1) then 1 else 0

theorem K22_from_zero {b : Fin 4} (h : K22 0 b) : b = 2 ∨ b = 3 := by
  fin_cases b <;> norm_num [K22] at *

theorem K22_from_one {b : Fin 4} (h : K22 1 b) : b = 2 ∨ b = 3 := by
  fin_cases b <;> norm_num [K22] at *

theorem K22_from_two {b : Fin 4} (h : K22 2 b) : b = 0 ∨ b = 1 := by
  fin_cases b <;> norm_num [K22] at *

theorem K22_from_three {b : Fin 4} (h : K22 3 b) : b = 0 ∨ b = 1 := by
  fin_cases b <;> norm_num [K22] at *

theorem K22_no_two_cycle {r x y : Fin 4} (T : Row K22 r)
    (hx : x ≠ r) (hxy : T.parent x = y) (hyx : T.parent y = x) : False := by
  have h := T.reaches_root x
  change T.parent (T.parent (T.parent (T.parent x))) = r at h
  rw [hxy, hyx, hxy, hyx] at h
  exact hx h

theorem K22_root_one_bound (α : Profile K22) : totalData d_K22 α 1 ≤ -2 := by
  rw [totalData_parent, parentData,
    show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide]
  norm_num [Finset.sum_insert]
  let T := α 1
  change d_K22 (0, T.parent 0) + (d_K22 (2, T.parent 2) + d_K22 (3, T.parent 3)) ≤ -2
  have h0 := K22_from_zero (T.valid_edge 0 (by decide))
  have h2 := K22_from_two (T.valid_edge 2 (by decide))
  have h3 := K22_from_three (T.valid_edge 3 (by decide))
  rcases h0 with h0 | h0 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    first
    | exact (K22_no_two_cycle T (by decide) h0 h2).elim
    | norm_num [d_K22, h0, h2, h3]

theorem K22_root_two_bound (α : Profile K22) : -3 ≤ totalData d_K22 α 2 := by
  rw [totalData_parent, parentData,
    show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide]
  norm_num [Finset.sum_insert]
  let T := α 2
  change -3 ≤ d_K22 (0, T.parent 0) + (d_K22 (1, T.parent 1) + d_K22 (3, T.parent 3))
  have h0 := K22_from_zero (T.valid_edge 0 (by decide))
  have h1 := K22_from_one (T.valid_edge 1 (by decide))
  have h3 := K22_from_three (T.valid_edge 3 (by decide))
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3 <;>
    first
    | exact (K22_no_two_cycle T (by decide) h0 h3).elim
    | exact (K22_no_two_cycle T (by decide) h1 h3).elim
    | norm_num [d_K22, h0, h1, h3]

/-- Even an unrestricted tree family fails global cut separation on this K₂,₂. -/
theorem not_gcs_K22_all_families (α : Profile K22) :
    ∃ eOut : Fin 4 × Fin 4, eOut.1 ∈ S_K22 ∧ eOut.2 ∉ S_K22 ∧ K22 eOut.1 eOut.2 ∧
      ∃ eIn : Fin 4 × Fin 4, eIn.1 ∉ S_K22 ∧ eIn.2 ∈ S_K22 ∧ K22 eIn.1 eIn.2 ∧
        totalData d_K22 α eOut.1 + d_K22 eOut <
          totalData d_K22 α eIn.1 + d_K22 eIn := by
  refine ⟨(1, 3), by decide, by decide, by norm_num [K22],
    (2, 0), by decide, by decide, by norm_num [K22], ?_⟩
  have h₁ := K22_root_one_bound α
  have h₂ := K22_root_two_bound α
  change totalData d_K22 α 1 + d_K22 (1, 3) < totalData d_K22 α 2 + d_K22 (2, 0)
  norm_num [d_K22]
  linarith only [h₁, h₂]

end

end FormalChemResearch.FancherHorowitz.FiniteGraph.Cuts
