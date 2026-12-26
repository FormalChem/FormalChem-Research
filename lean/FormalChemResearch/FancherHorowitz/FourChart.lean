module

public import FormalChemResearch.FancherHorowitz.Pendant
public import FormalChemResearch.FancherHorowitz.RowBridge

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph
abbrev Vertex := Fin 4
abbrev K4 := completeDigraph 4
abbrev Parents := Vertex → Vertex
def k4Parents (r : Vertex) (i : Fin 16) : Parents :=
  fun u => (#v[
    #v[#v[0, 0, 0, 0], #v[0, 0, 0, 1], #v[0, 0, 0, 2], #v[0, 0, 1, 0], #v[0, 0, 1, 1], #v[0, 0, 1, 2], #v[0, 0, 3, 0], #v[0, 0, 3, 1], #v[0, 2, 0, 0], #v[0, 2, 0, 1], #v[0, 2, 0, 2], #v[0, 2, 3, 0], #v[0, 3, 0, 0], #v[0, 3, 0, 2], #v[0, 3, 1, 0], #v[0, 3, 3, 0]],
    #v[#v[1, 1, 0, 0], #v[1, 1, 0, 1], #v[1, 1, 0, 2], #v[1, 1, 1, 0], #v[1, 1, 1, 1], #v[1, 1, 1, 2], #v[1, 1, 3, 0], #v[1, 1, 3, 1], #v[2, 1, 1, 0], #v[2, 1, 1, 1], #v[2, 1, 1, 2], #v[2, 1, 3, 1], #v[3, 1, 0, 1], #v[3, 1, 1, 1], #v[3, 1, 1, 2], #v[3, 1, 3, 1]],
    #v[#v[1, 2, 2, 0], #v[1, 2, 2, 1], #v[1, 2, 2, 2], #v[1, 3, 2, 2], #v[2, 0, 2, 0], #v[2, 0, 2, 1], #v[2, 0, 2, 2], #v[2, 2, 2, 0], #v[2, 2, 2, 1], #v[2, 2, 2, 2], #v[2, 3, 2, 0], #v[2, 3, 2, 2], #v[3, 0, 2, 2], #v[3, 2, 2, 1], #v[3, 2, 2, 2], #v[3, 3, 2, 2]],
    #v[#v[1, 2, 3, 3], #v[1, 3, 0, 3], #v[1, 3, 1, 3], #v[1, 3, 3, 3], #v[2, 0, 3, 3], #v[2, 2, 3, 3], #v[2, 3, 1, 3], #v[2, 3, 3, 3], #v[3, 0, 0, 3], #v[3, 0, 1, 3], #v[3, 0, 3, 3], #v[3, 2, 0, 3], #v[3, 2, 3, 3], #v[3, 3, 0, 3], #v[3, 3, 1, 3], #v[3, 3, 3, 3]]
  ].get r |>.get i).get u

abbrev ValidK4Parents (r : Vertex) (p : Parents) :=
  p r = r ∧ (∀ j, j ≠ r → j ≠ p j) ∧ ∀ j, p^[4] j = r

theorem k4Parents_valid : ∀ r i, ValidK4Parents r (k4Parents r i) := by
  decide +kernel

def rootedTreeK4 (r : Vertex) (i : Fin 16) : Row K4 r :=
  let h := k4Parents_valid r i
  Row.ofSteps _ h.1 h.2.1 h.2.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem k4Parents_complete : ∀ (r a b c d : Vertex),
    ValidK4Parents r ![a, b, c, d] → ∃ i, ∀ v, k4Parents r i v = ![a, b, c, d] v := by
  decide +kernel

theorem k4Parents_injective : ∀ r (i j : Fin 16),
    (∀ v, k4Parents r i v = k4Parents r j v) → i = j := by
  decide +kernel

noncomputable def k4TreeEquiv (r : Vertex) : Fin 16 ≃ Row K4 r :=
  Equiv.ofBijective (rootedTreeK4 r) ⟨

    fun i j h => k4Parents_injective r i j (congrFun (congrArg Row.parent h)),
    fun T => by
      have he : ![T.parent 0, T.parent 1, T.parent 2, T.parent 3] = T.parent := by
        funext v
        fin_cases v <;> rfl
      have hv : ValidK4Parents r ![T.parent 0, T.parent 1, T.parent 2, T.parent 3] := by
        rw [he]
        exact ⟨T.root_fixed, T.valid_edge, T.reaches_root⟩
      obtain ⟨i, hi⟩ := k4Parents_complete r _ _ _ _ hv
      exact ⟨i, Row.ext ((funext hi).trans he)⟩⟩

/-- The explicit table enumerates all 16 trees at each root. -/
theorem univ_rootedTrees_K4 (r : Fin 4) :
    (Finset.univ : Finset (Row (completeDigraph 4) r)) =
      (List.ofFn (rootedTreeK4 r)).toFinset := by
  ext T
  simp only [Finset.mem_univ, List.mem_toFinset, List.mem_ofFn, true_iff]
  exact (k4TreeEquiv r).surjective T

noncomputable section

theorem k4TreeWeight (W : Vertex → Vertex → ℝ) (r : Vertex) (i : Fin 16) :
    rowMass W (rootedTreeK4 r i) =
      W (r.succAbove 0) (k4Parents r i (r.succAbove 0)) *
      W (r.succAbove 1) (k4Parents r i (r.succAbove 1)) *
      W (r.succAbove 2) (k4Parents r i (r.succAbove 2)) := by
  unfold rowMass Exchange.productScore
  have h : (∏ v ∈ Finset.univ.erase r, W v ((rootedTreeK4 r i).parent v)) =
      ∏ j : Fin 3, W (r.succAbove j) ((rootedTreeK4 r i).parent (r.succAbove j)) := by
    symm
    apply Finset.prod_bij (fun j _ => r.succAbove j)
    · intro j _
      simp
    · intro a _ b _ hab
      exact Fin.succAbove_right_injective hab
    · intro v hv
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hv).1
      exact ⟨j, Finset.mem_univ _, rfl⟩
    · intros
      rfl
  rw [h, Fin.prod_univ_three]
  rfl

abbrev Arc := Vertex × Vertex
def treeArc (r : Vertex) (i : Fin 16) : Fin 3 → Arc :=
  fun j => (r.succAbove j,(rootedTreeK4 r i).parent (r.succAbove j))

theorem treeSum_K4_rows (W : Vertex → Vertex → ℝ) (r : Vertex) :
    partition K4 W r = ∑ i : Fin 16, rowMass W (rootedTreeK4 r i) :=
  ((k4TreeEquiv r).sum_comp (rowMass W)).symm

theorem treeWeight_scale {n : ℕ} {G : Fin n → Fin n → Prop} {r : Fin n}
    (W : Fin n → Fin n → ℝ) (τ : Fin n → ℝ) (T : Row G r) :
    rowMass (fun u v => τ u * W u v) T =
      (∏ u ∈ Finset.univ.erase r, τ u) * rowMass W T := by
  simp [rowMass, Exchange.productScore, Finset.prod_mul_distrib]

theorem treeSum_scale {n : ℕ} (G : Fin n → Fin n → Prop) [DecidableRel G]
    (W : Fin n → Fin n → ℝ) (τ : Fin n → ℝ) (r : Fin n) :
    partition G (fun u v => τ u * W u v) r =
      (∏ u ∈ Finset.univ.erase r, τ u) * partition G W r := by
  simp only [partition, treeWeight_scale, Finset.mul_sum]

theorem P_mat_scale {n : ℕ} (G : Fin n → Fin n → Prop) [DecidableRel G]
    (W : Fin n → Fin n → ℝ) (τ : Fin n → ℝ) (hτ : ∀ u, 0 < τ u) (r : Fin n) (e : Fin n × Fin n) :
    prob G (fun u v => τ u * W u v) r e = prob G W r e := by
  rw [prob, treeSum_scale, prob]
  let c := ∏ u ∈ Finset.univ.erase r, τ u
  have h (T : Row G r) :
      (if T.usesEdge e then rowMass (fun u v => τ u * W u v) T else 0) =
        c * (if T.usesEdge e then rowMass W T else 0) := by
    split <;> simp [*, c, treeWeight_scale]
  simp only [h, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (ne_of_gt (Finset.prod_pos (fun u _ => hτ u)))

/-- Exit-rate scaling by the rooted-tree sums gives a common denominator. -/
theorem treeSum_K4_balanced_flux (W : Vertex → Vertex → ℝ) (r : Vertex) :
    partition K4 (fun u v => partition K4 W u * W u v) r = ∏ u, partition K4 W u := by
  rw [treeSum_scale, mul_comm, ← Finset.prod_insert (Finset.notMem_erase r Finset.univ)]
  simp

end

noncomputable section

theorem kirchhoff_balanced_flux_K4 (W : Vertex → Vertex → ℝ) (r : Vertex) :
    (∑ v, partition K4 W r * W r v) = ∑ v, partition K4 W v * W v r := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r),
    ← Finset.sum_erase_add _ (fun v => partition K4 W v * W v r) (Finset.mem_univ r)]
  have h := balFlux_stationary K4 W r
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r),
    ← Finset.sum_erase_add _ (traffic K4 W r) (Finset.mem_univ r)] at h
  rw [add_left_inj] at h ⊢
  refine Eq.trans ?_ (h.symm.trans ?_) <;> apply Finset.sum_congr rfl <;> intro i hi
  · exact (ite_eq_left (Finset.mem_erase.mp hi).1.symm).symm
  · exact ite_eq_left (Finset.mem_erase.mp hi).1
end
abbrev ChartVars := Fin 9 → ℝ
def chartArcs : Vertex → Vertex → List (Fin 9) :=
  ![![[],[0,6,7,8],[1],[2]], ![[0],[],[3,6,8],[4,7]],
    ![[1,6],[3],[],[5,8]], ![[2,7,8],[4],[5],[]]]
def pairIndex : Vertex → Vertex → Fin 6 :=
  ![![0,0,1,2],![0,0,3,4],![1,3,0,5],![2,4,5,0]]
def pairLow : Fin 6 → Vertex := ![0,0,0,1,1,2]
def pairHigh : Fin 6 → Vertex := ![1,2,3,2,3,3]
def orientation (t : Fin 6 → Bool) (u v : Vertex) :=
  if u < v then t (pairIndex u v) else !(t (pairIndex u v))

theorem pairIndex_order : ∀ u v : Vertex, u < v →
    (pairLow (pairIndex u v) = u ∧ pairHigh (pairIndex u v) = v) ∧
      (pairLow (pairIndex v u) = u ∧ pairHigh (pairIndex v u) = v) := by
  decide +kernel

def permutationRow : Fin 24 → Parents :=
  fun i j => (#v[#v[0, 1, 2, 3], #v[0, 1, 3, 2], #v[0, 2, 1, 3], #v[0, 2, 3, 1], #v[0, 3, 1, 2], #v[0, 3, 2, 1], #v[1, 0, 2, 3], #v[1, 0, 3, 2], #v[1, 2, 0, 3], #v[1, 2, 3, 0], #v[1, 3, 0, 2], #v[1, 3, 2, 0], #v[2, 0, 1, 3], #v[2, 0, 3, 1], #v[2, 1, 0, 3], #v[2, 1, 3, 0], #v[2, 3, 0, 1], #v[2, 3, 1, 0], #v[3, 0, 1, 2], #v[3, 0, 2, 1], #v[3, 1, 0, 2], #v[3, 1, 2, 0], #v[3, 2, 0, 1], #v[3, 2, 1, 0]].get i).get j

theorem permutationRow_injective : ∀ i u v,
    permutationRow i u = permutationRow i v → u = v := by
  decide +kernel

def tournamentShape : Vertex → Fin 6 → Bool :=
  ![![true,true,true,true,true,true],![true,false,true,true,true,true],
    ![true,false,false,true,false,false],![true,false,false,true,true,true]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem tournament_classification : ∀ (a b c d e f : Bool),
    ∃ (i : Fin 24) (k : Fin 4), ∀ j : Fin 6,
      orientation ![a, b, c, d, e, f] (permutationRow i (pairLow j))
        (permutationRow i (pairHigh j)) = tournamentShape k j := by
  decide +kernel

noncomputable section

def balancedFluxChartK4 (x : ChartVars) :=
  fun i j => List.sum (List.map x (chartArcs i j))
def skew (w : Vertex → Vertex → ℝ) :=
  fun e => w (pairLow e) (pairHigh e) - w (pairHigh e) (pairLow e)

theorem orientation_spec (q : Vertex → Vertex → ℝ) (u v : Vertex) (h : u ≠ v) :
    if orientation (fun j => decide (0 ≤ skew q j)) u v
      then 0 ≤ q u v - q v u
      else q u v - q v u ≤ 0 := by
  by_cases huv : u < v
  · have hp := (pairIndex_order u v huv).1
    simp only [orientation, ite_eq_left huv, skew, hp.1, hp.2]
    split <;> rename_i hs
    · exact of_decide_eq_true hs
    · exact le_of_not_ge (by simpa using hs)
  · have hvu : v < u := lt_of_le_of_ne (le_of_not_gt huv) h.symm
    have hp := (pairIndex_order v u hvu).2
    simp only [orientation, ite_eq_right huv, skew, hp.1, hp.2]
    by_cases hs : 0 ≤ q v u - q u v
    · simp [hs]
      linarith
    · simp [hs]
      linarith

theorem shape_circulation (k : Fin 4) (a b c d e f : ℝ)
    (h : ∀ j : Fin 6, if tournamentShape k j then 0 ≤ ![a, b, c, d, e, f] j
      else ![a, b, c, d, e, f] j ≤ 0)
    (h0 : a + b + c = 0) (h1 : d + e = a) (h2 : f = b + d) :
    ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      a = x + y + z ∧ b = -x ∧ c = -(y + z) ∧ d = x + z ∧ e = y ∧ f = z := by
  have ha := h 0
  have hb := h 1
  have hc := h 2
  have hd := h 3
  have he := h 4
  have hf := h 5
  fin_cases k
  · change 0 ≤ a at ha
    change 0 ≤ b at hb
    change 0 ≤ c at hc
    change 0 ≤ d at hd
    change 0 ≤ e at he
    change 0 ≤ f at hf
    refine ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · change 0 ≤ c at hc
    change b ≤ 0 at hb
    change 0 ≤ e at he
    change 0 ≤ f at hf
    refine ⟨-b, 0, 0, by linarith, le_rfl, le_rfl, ?_, by simp, ?_, ?_, ?_, ?_⟩ <;> linarith
  · change c ≤ 0 at hc
    change b ≤ 0 at hb
    change e ≤ 0 at he
    change f ≤ 0 at hf
    refine ⟨-b, 0, 0, by linarith, le_rfl, le_rfl, ?_, by simp, ?_, ?_, ?_, ?_⟩ <;> linarith
  · change b ≤ 0 at hb
    change 0 ≤ e at he
    change 0 ≤ f at hf
    refine ⟨-b, e, f, by linarith, he, hf, ?_, by simp, ?_, ?_, rfl, rfl⟩ <;> linarith

theorem split_pair (p q x y : ℝ) (h : p - q = x - y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x = 0 ∨ y = 0) :
    p = min p q + x ∧ q = min p q + y := by
  rcases hz with rfl | rfl
  · rw [min_eq_left (show p ≤ q by linarith)]
    constructor <;> linarith
  · rw [min_eq_right (show q ≤ p by linarith)]
    constructor <;> linarith

/-- Every nonnegative balanced flux on the off-diagonal arcs of `K4`
is a relabeling of the symmetric-pair and three-cycle chart. -/
theorem balanced_flux_normal_form_K4 (q : Fin 4 → Fin 4 → ℝ)
    (hn : ∀ u v, u ≠ v → 0 ≤ q u v) (hb : ∀ u, ∑ v, q u v = ∑ v, q v u) :
    ∃ π : Equiv.Perm (Fin 4), ∃ x : Fin 9 → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ u v, u ≠ v → q (π u) (π v) = balancedFluxChartK4 x u v := by
  let t (j : Fin 6) := decide (0 ≤ skew q j)
  have ht : ![t 0, t 1, t 2, t 3, t 4, t 5] = t := by
    funext j
    fin_cases j <;> rfl
  obtain ⟨i, k, hik⟩ := tournament_classification (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  rw [ht] at hik
  have hi : Function.Injective (permutationRow i) := permutationRow_injective i
  let π : Equiv.Perm Vertex := Equiv.ofBijective _ ⟨hi, Finite.surjective_of_injective hi⟩
  let Q (u v : Vertex) := q (π u) (π v)
  have hbal (u : Vertex) : ∑ v, Q u v = ∑ v, Q v u := by
    exact (Equiv.sum_comp π (fun v => q (π u) v)).trans
      ((hb (π u)).trans (Equiv.sum_comp π (fun v => q v (π u))).symm)
  have hsign (j : Fin 6) : if tournamentShape k j then 0 ≤ skew Q j else skew Q j ≤ 0 := by
    rw [← hik j]
    have hne : ∀ j : Fin 6, pairLow j ≠ pairHigh j := by decide +kernel
    exact orientation_spec q _ _ (π.injective.ne (hne j))
  have h0 := hbal 0
  have h1 := hbal 1
  have h2 := hbal 2
  simp only [Fin.sum_univ_four] at h0 h1 h2
  have hz : ![skew Q 0, skew Q 1, skew Q 2, skew Q 3, skew Q 4, skew Q 5] = skew Q := by
    funext j
    fin_cases j <;> rfl
  obtain ⟨x, y, z, hx, hy, hz', h01, h02, h03, h12, h13, h23⟩ :=
    shape_circulation k (skew Q 0) (skew Q 1) (skew Q 2) (skew Q 3) (skew Q 4) (skew Q 5)
      (by rw [hz]; exact hsign)
      (by change (Q 0 1 - Q 1 0) + (Q 0 2 - Q 2 0) + (Q 0 3 - Q 3 0) = 0; linarith)
      (by change (Q 1 2 - Q 2 1) + (Q 1 3 - Q 3 1) = Q 0 1 - Q 1 0; linarith)
      (by change Q 2 3 - Q 3 2 = (Q 0 2 - Q 2 0) + (Q 1 2 - Q 2 1); linarith)
  let s (j : Fin 6) := min (Q (pairLow j) (pairHigh j)) (Q (pairHigh j) (pairLow j))
  let xs : ChartVars := ![s 0, s 1, s 2, s 3, s 4, s 5, x, y, z]
  refine ⟨π, xs, ?_, ?_⟩
  · have hs (j : Fin 6) : 0 ≤ s j := by
      have hne : ∀ j : Fin 6, pairLow j ≠ pairHigh j := by decide +kernel
      exact le_min (hn _ _ (π.injective.ne (hne j))) (hn _ _ (π.injective.ne (hne j).symm))
    intro j
    fin_cases j <;> first | exact hs _ | exact hx | exact hy | exact hz'
  · have p01 := split_pair (Q 0 1) (Q 1 0) (x + y + z) 0
      (by rw [sub_zero]; exact h01) (by positivity) le_rfl (Or.inr rfl)
    have p02 := split_pair (Q 0 2) (Q 2 0) 0 x
      (by rw [zero_sub]; exact h02) le_rfl hx (Or.inl rfl)
    have p03 := split_pair (Q 0 3) (Q 3 0) 0 (y + z)
      (by rw [zero_sub]; exact h03) le_rfl (by positivity) (Or.inl rfl)
    have p12 := split_pair (Q 1 2) (Q 2 1) (x + z) 0
      (by rw [sub_zero]; exact h12) (by positivity) le_rfl (Or.inr rfl)
    have p13 := split_pair (Q 1 3) (Q 3 1) y 0
      (by rw [sub_zero]; exact h13) hy le_rfl (Or.inr rfl)
    have p23 := split_pair (Q 2 3) (Q 3 2) z 0
      (by rw [sub_zero]; exact h23) hz' le_rfl (Or.inr rfl)
    intro u v huv
    change Q u v = balancedFluxChartK4 xs u v
    fin_cases u <;> fin_cases v <;> try exact (huv rfl).elim
    · change Q 0 1 = min (Q 0 1) (Q 1 0) + (x + (y + (z + (0))))
      simpa only [add_zero, add_assoc] using p01.1
    · change Q 0 2 = min (Q 0 2) (Q 2 0) + (0)
      simpa only [add_zero, add_assoc] using p02.1
    · change Q 0 3 = min (Q 0 3) (Q 3 0) + (0)
      simpa only [add_zero, add_assoc] using p03.1
    · change Q 1 0 = min (Q 0 1) (Q 1 0) + (0)
      simpa only [add_zero, add_assoc] using p01.2
    · change Q 1 2 = min (Q 1 2) (Q 2 1) + (x + (z + (0)))
      simpa only [add_zero, add_assoc] using p12.1
    · change Q 1 3 = min (Q 1 3) (Q 3 1) + (y + (0))
      simpa only [add_zero, add_assoc] using p13.1
    · change Q 2 0 = min (Q 0 2) (Q 2 0) + (x + (0))
      simpa only [add_zero, add_assoc] using p02.2
    · change Q 2 1 = min (Q 1 2) (Q 2 1) + (0)
      simpa only [add_zero, add_assoc] using p12.2
    · change Q 2 3 = min (Q 2 3) (Q 3 2) + (z + (0))
      simpa only [add_zero, add_assoc] using p23.1
    · change Q 3 0 = min (Q 0 3) (Q 3 0) + (y + (z + (0)))
      simpa only [add_zero, add_assoc] using p03.2
    · change Q 3 1 = min (Q 1 3) (Q 3 1) + (0)
      simpa only [add_zero, add_assoc] using p13.2
    · change Q 3 2 = min (Q 2 3) (Q 3 2) + (0)
      simpa only [add_zero, add_assoc] using p23.2

end

end FormalChemResearch.FancherHorowitz.FiniteGraph
