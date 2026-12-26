module

public import FormalChemResearch.FancherHorowitz.Rows

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph
noncomputable section

private theorem real_prod_pos {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : 0 < ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact mul_pos (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

variable {N : ℕ} {H G : Fin N → Fin N → Prop}

def CenteredHull (G : Fin N → Fin N → Prop) [DecidableRel G] (W : Fin N → Fin N → ℝ) :=
  ∃ p, UniqueWeights G p ∧ ∀ i j e, prob G W i e - prob G W j e =
    ∑ t, p t * (entry t i e - entry t j e)

theorem conjectureA_iff_conjectureB [DecidableRel G] {W : Fin N → Fin N → ℝ}
    (_hs : ∀ r, 0 < partition G W r) : Hull G W ↔ CenteredHull G W := by
  constructor
  · rintro ⟨p,h,he⟩
    exact ⟨p,h,fun i j e => by simp [he,mul_sub,Finset.sum_sub_distrib]⟩
  rintro ⟨p,h,he⟩
  refine ⟨p,h,fun i e => ?_⟩
  obtain ⟨a,b⟩ := e
  have hz : prob G W a (a,b) = 0 := by simp [prob]
  simpa [hz,entry] using he i a (a,b)

def includeTree (sub : ∀ i j, H i j → G i j) (i : Fin N) : Row H i ↪ Row G i :=
  ⟨fun t => ⟨t.parent,t.legal.1, fun j h => sub j _ (t.valid_edge j h)⟩,
    fun _ _ h => Row.ext (congrArg (Row.parent : Row G i → _) h)⟩

def includeFamily (sub : ∀ i j, H i j → G i j) : Profile H ↪ Profile G :=
  ⟨fun t i => includeTree sub i (t i),fun _ _ h =>
    funext fun i => (includeTree sub i).injective (congrFun h i)⟩

private theorem includeFamily_multiset (hSub : ∀ u v, H u v → G u v) (α : Profile H) :
    edgeMultiset (includeFamily hSub α) = edgeMultiset α := rfl

private theorem includeFamily_unique (hSub : ∀ u v, H u v → G u v) (α : Profile H)
    (h : Identifiable G (includeFamily hSub α)) :
    Identifiable H α := by
  intro β hβ
  apply (includeFamily hSub).injective
  exact h (includeFamily hSub β) (by simpa only [includeFamily_multiset] using hβ)

private theorem exists_includeFamily (hSub : ∀ u v, H u v → G u v) (α : Profile G)
    (h : ∀ r v, v ≠ r → H v ((α r).parent v)) :
    ∃ β : Profile H, includeFamily hSub β = α :=

  ⟨fun i => ⟨(α i).parent,(α i).legal.1,h i⟩,rfl⟩

def extendRates [DecidableRel H] (w : Fin N → Fin N → ℝ) (δ : ℝ) :=
  fun a b => if H a b then w a b else δ

private theorem extendRates_pos [DecidableRel H] {W : Fin N → Fin N → ℝ}
    (hW : ∀ u v, H u v → 0 < W u v) {ε : ℝ} (hε : 0 < ε) (u v : Fin N) :
    0 < extendRates (H := H) W ε u v := by
  unfold extendRates
  split
  · exact hW _ _ ‹_›
  · exact hε

private theorem treeWeight_pos_of_rates {W : Fin N → Fin N → ℝ}
    (hW : ∀ u v, H u v → 0 < W u v) {r : Fin N} (T : Row H r) :
    0 < rowMass W T :=
  real_prod_pos (Finset.univ.erase r) (fun i => W i (T.parent i)) fun _ hv => hW _ _ (T.valid_edge _ (Finset.mem_erase.mp hv).1)

theorem treeSum_pos_of_tree [DecidableRel H] {W : Fin N → Fin N → ℝ}
    (hW : ∀ u v, H u v → 0 < W u v) {r : Fin N} (hr : Nonempty (Row H r)) :
    0 < partition H W r :=
  Finset.sum_pos (fun T _ => treeWeight_pos_of_rates hW T)
    ⟨hr.some, Finset.mem_univ _⟩

theorem tree_exists_of_treeSum [DecidableRel H] {W : Fin N → Fin N → ℝ}
    {r : Fin N} (hr : 0 < partition H W r) : Nonempty (Row H r) := by
  by_contra! h
  let _ : IsEmpty (Row H r) := h
  simp [partition] at hr

private theorem extend_zero_sum [DecidableRel H] [DecidableRel G]
    (hSub : ∀ u v, H u v → G u v) (W : Fin N → Fin N → ℝ) (r : Fin N)
    (f : (Fin N → Fin N) → ℝ) :
    (∑ t : Row G r, rowMass (extendRates (H := H) W 0) t * f t.parent) =
      ∑ t : Row H r, rowMass W t * f t.parent := by
  classical
  let E := includeTree hSub r
  have heq : (∑ t ∈ Finset.univ.map E,
      rowMass (extendRates (H := H) W 0) t * f t.parent) =
      ∑ t : Row H r, rowMass W t * f t.parent := by
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro t _
    change rowMass (extendRates (H := H) W 0) (E t) * f t.parent =
      rowMass W (E t) * f t.parent
    congr 1
    unfold rowMass Exchange.productScore
    apply Finset.prod_congr rfl
    intro v hv
    exact ite_eq_left (t.valid_edge v (Finset.mem_erase.mp hv).1)
  rw [← heq]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro t _ ht
  have hb : ¬ ∀ v, v ≠ r → H v (t.parent v) := by
    intro h
    exact ht (Finset.mem_map.mpr
      ⟨⟨t.parent,t.legal.1,h⟩, Finset.mem_univ _, rfl⟩)
  push Not at hb
  obtain ⟨v, hv, hv'⟩ := hb
  have hz : rowMass (extendRates (H := H) W 0) t = 0 :=
    Finset.prod_eq_zero (f := fun i => extendRates (H := H) W 0 i (t.parent i)) (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩) (ite_eq_right hv')
  rw [hz, zero_mul]

private theorem extend_zero_treeSum [DecidableRel H] [DecidableRel G]
    (hSub : ∀ u v, H u v → G u v) (W : Fin N → Fin N → ℝ) (r : Fin N) :
    partition G (extendRates (H := H) W 0) r = partition H W r := by
  simpa only [partition, mul_one] using extend_zero_sum hSub W r (fun _ => 1)

private theorem extend_zero_P [DecidableRel H] [DecidableRel G]
    (hSub : ∀ u v, H u v → G u v) (W : Fin N → Fin N → ℝ) (r : Fin N)
    (e : Fin N × Fin N) :
    prob G (extendRates (H := H) W 0) r e = prob H W r e := by
  unfold prob
  rw [extend_zero_treeSum hSub]
  congr 1
  simpa only [Row.usesEdge, decide_eq_true_eq, mul_ite, mul_one, mul_zero] using
    extend_zero_sum hSub W r (fun p => if decide (e.1 ≠ r ∧ p e.1 = e.2) then 1 else 0)

private def RightLimit (g : ℝ → ℝ) (x : ℝ) :=
  ∀ d : ℝ, 0 < d → ∃ radius : ℝ, 0 < radius ∧ ∀ h, 0 < h → h < radius → |g h - x| < d

private theorem RightLimit.const (a : ℝ) : RightLimit (fun _ => a) a := by
  intro δ hδ
  exact ⟨1, zero_lt_one, fun _ _ _ => by simpa using hδ⟩

private theorem RightLimit.id : RightLimit (fun ε => ε) 0 := by
  intro δ hδ
  exact ⟨δ, hδ, fun ε hε he => by simpa [abs_of_pos hε] using he⟩

private theorem RightLimit.add {f g : ℝ → ℝ} {a b : ℝ}
    (hf : RightLimit f a) (hg : RightLimit g b) :
    RightLimit (fun ε => f ε + g ε) (a + b) := by
  intro δ hδ
  obtain ⟨ηf, hfpos, hηf⟩ := hf (δ / 2) (by linarith)
  obtain ⟨ηg, hgpos, hηg⟩ := hg (δ / 2) (by linarith)
  refine ⟨min ηf ηg, lt_min hfpos hgpos, fun ε he hε => ?_⟩
  have h1 := hηf ε he (hε.trans_le (min_le_left _ _))
  have h2 := hηg ε he (hε.trans_le (min_le_right _ _))
  have heq : f ε + g ε - (a + b) = (f ε - a) + (g ε - b) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans_lt (by linarith)

private theorem RightLimit.mul {f g : ℝ → ℝ} {a b : ℝ}
    (hf : RightLimit f a) (hg : RightLimit g b) :
    RightLimit (fun ε => f ε * g ε) (a * b) := by
  intro δ hδ
  let K := |a| + |b| + 1
  have hK : 0 < K := by dsimp [K]; linarith [abs_nonneg a, abs_nonneg b]
  let d := δ / (2 * K)
  have hd : 0 < d := div_pos hδ (by linarith)
  obtain ⟨ηf, hfpos, hηf⟩ := hf d hd
  obtain ⟨ηg, hgpos, hηg⟩ := hg (min 1 d) (lt_min zero_lt_one hd)
  refine ⟨min ηf ηg, lt_min hfpos hgpos, fun ε he hε => ?_⟩
  have h1 := hηf ε he (hε.trans_le (min_le_left _ _))
  have h2 := hηg ε he (hε.trans_le (min_le_right _ _))
  have hab : |g ε| ≤ K := calc
    _ = |(g ε - b) + b| := by rw [sub_add_cancel]
    _ ≤ |g ε - b| + |b| := abs_add_le _ _
    _ ≤ K := by
      have := h2.trans_le (min_le_left _ _)
      dsimp [K]
      linarith [abs_nonneg a]
  have hac : |a| ≤ K := by dsimp [K]; linarith [abs_nonneg b]
  have hδ' : d * K = δ / 2 := by
    dsimp [d]
    calc
      _ = (δ / 2) / K * K := by rw [div_div]
      _ = δ / 2 := div_mul_cancel₀ _ hK.ne'
  have heq : f ε * g ε - a * b = (f ε - a) * g ε + a * (g ε - b) := by ring
  rw [heq]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul, abs_mul]
  have hfirst := (mul_le_mul_of_nonneg_left hab (abs_nonneg (f ε - a))).trans_lt
    (mul_lt_mul_of_pos_right h1 hK)
  have hsecond := (mul_le_mul_of_nonneg_right hac (abs_nonneg (g ε - b))).trans_lt
    (mul_lt_mul_of_pos_left (h2.trans_le (min_le_right _ _)) hK)
  rw [hδ'] at hfirst
  rw [mul_comm K d, hδ'] at hsecond
  linarith

private theorem RightLimit.inv {f : ℝ → ℝ} {a : ℝ} (hf : RightLimit f a)
    (ha : 0 < a) : RightLimit (fun ε => (f ε)⁻¹) a⁻¹ := by
  intro δ hδ
  have ha2 : 0 < a / 2 := by linarith
  have hp : 0 < δ * (a / 2 * a) := mul_pos hδ (mul_pos ha2 ha)
  obtain ⟨η, hη, hclose⟩ := hf (min (a / 2) (δ * (a / 2 * a))) (lt_min ha2 hp)
  refine ⟨η, hη, fun ε he hε => ?_⟩
  have hc := hclose ε he hε
  have ht := abs_lt.mp (hc.trans_le (min_le_left _ _))
  have hl : a / 2 < f ε := by linarith [ht.1]
  have hfpos := ha2.trans hl
  have hident : (f ε)⁻¹ - a⁻¹ = (a - f ε) / (f ε * a) := by
    apply (eq_div_iff (mul_ne_zero hfpos.ne' ha.ne')).2
    rw [sub_mul]
    congr 1
    · rw [← mul_assoc, inv_mul_cancel₀ hfpos.ne', one_mul]
    · rw [mul_comm (f ε), ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  rw [hident, abs_div, abs_of_pos (mul_pos hfpos ha), abs_sub_comm]
  apply (div_lt_iff₀ (mul_pos hfpos ha)).2
  exact (hc.trans_le (min_le_right _ _)).trans
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hl ha) hδ)

private theorem RightLimit.sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ s, RightLimit (f i) (a i)) :
    RightLimit (fun ε => ∑ i ∈ s, f i ε) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RightLimit.const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem RightLimit.prod {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ s, RightLimit (f i) (a i)) :
    RightLimit (fun ε => ∏ i ∈ s, f i ε) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RightLimit.const 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem treeWeight_limit [DecidableRel H] (W : Fin N → Fin N → ℝ)
    {r : Fin N} (T : Row G r) :
    RightLimit (fun ε => rowMass (extendRates (H := H) W ε) T)
      (rowMass (extendRates (H := H) W 0) T) := by
  unfold rowMass Exchange.productScore
  apply RightLimit.prod
  intro v _
  by_cases h : H v (T.parent v)
  · simpa only [extendRates, ite_eq_left h] using RightLimit.const (W v (T.parent v))
  · simpa only [extendRates, ite_eq_right h] using RightLimit.id

private theorem spanning_P_limit [DecidableRel H] [DecidableRel G]
    (hSub : ∀ u v, H u v → G u v) {W : Fin N → Fin N → ℝ}
    (hSum : ∀ r, 0 < partition H W r) (r : Fin N) (e : Fin N × Fin N) :
    RightLimit (fun ε => prob G (extendRates (H := H) W ε) r e) (prob H W r e) := by
  rw [← extend_zero_P hSub]
  unfold prob
  simp only [div_eq_mul_inv]
  apply RightLimit.mul
  · apply RightLimit.sum
    intro t _
    cases he : t.usesEdge e
    · simpa only [he, Bool.false_eq_true, ite_false] using RightLimit.const 0
    · simpa only [he, ite_true] using treeWeight_limit (H := H) W t
  · apply RightLimit.inv
    · exact RightLimit.sum _ _ _ fun t _ => treeWeight_limit (H := H) W t
    · rw [extend_zero_treeSum hSub]
      exact hSum r

def incidenceFunctional (weights observables : Fin N → Fin N × Fin N → ℝ) :=
  ∑ i, ∑ a, weights i a * observables i a

private theorem M_mat_range (α : Profile G) (r : Fin N) (e : Fin N × Fin N) :
    0 ≤ entry α r e ∧ entry α r e ≤ 1 := by
  unfold entry
  split <;> norm_num

private theorem M_mat_zero_of_not_edge {r : Fin N} (α : Profile H)
    (e : Fin N × Fin N) (he : ¬ H e.1 e.2) : entry α r e = 0 := by
  unfold entry
  split
  · rename_i hm
    obtain ⟨hr, hp⟩ := of_decide_eq_true hm
    exact (he (hp ▸ (α r).valid_edge _ hr)).elim
  · rfl

private theorem P_mat_zero_of_not_edge [DecidableRel H] (W : Fin N → Fin N → ℝ)
    (r : Fin N) (e : Fin N × Fin N) (he : ¬ H e.1 e.2) : prob H W r e = 0 := by
  have hu (t : Row H r) : t.usesEdge e = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨hr, hp⟩ := of_decide_eq_true ht
    exact he (hp ▸ t.valid_edge _ hr)
  simp [prob, hu]

private theorem functional_bound_of_conjectureA [DecidableRel G] {W : Fin N → Fin N → ℝ}
    (hA : Hull G W) (c : Fin N → Fin N × Fin N → ℝ) (B : ℝ)
    (hB : ∀ α : Profile G, Identifiable G α →
      incidenceFunctional c (entry α) ≤ B) :
    incidenceFunctional c (prob G W) ≤ B := by
  obtain ⟨θ, ⟨hn, hs, htotal⟩, hP⟩ := hA
  have heq : incidenceFunctional c (prob G W) =
      ∑ α, θ α * incidenceFunctional c (entry α) := by
    unfold incidenceFunctional
    simp only [hP, Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N × Fin N)))
      (t := (Finset.univ : Finset (Profile G)))]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [heq, ← one_mul B, ← htotal, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro α _
  by_cases h : Identifiable G α
  · exact mul_le_mul_of_nonneg_left (hB α h) (hn α)
  · simp [hs α h]

/-- A strict separator on a spanning subgraph lifts to positive rates on the supergraph. -/
theorem not_conjectureA_of_subgraph_witness [DecidableRel H] [DecidableRel G]
    (hSub : ∀ u v, H u v → G u v)
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, H u v → 0 < W u v)
    (hSum : ∀ r, 0 < partition H W r)
    (c : Fin N → Fin N × Fin N → ℝ) (B : ℝ)
    (hStrict : B < incidenceFunctional c (prob H W))
    (hBound : ∀ α : Profile H, Identifiable H α →
      incidenceFunctional c (entry α) ≤ B) :
    ∃ W' : Fin N → Fin N → ℝ, (∀ u v, G u v → 0 < W' u v) ∧
      (∀ r, 0 < partition G W' r) ∧ ¬Hull G W' ∧ ¬CenteredHull G W' := by
  classical
  let A := ∑ r, ∑ e, |c r e|
  let C := A + |B| + 1
  let penalty (r : Fin N) (e : Fin N × Fin N) := c r e - if H e.1 e.2 then 0 else C
  have hC : 0 ≤ C := by
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [C]
    linarith [abs_nonneg B]
  have hpen (X : Fin N → Fin N × Fin N → ℝ) :
      incidenceFunctional penalty X =
        incidenceFunctional c X - ∑ r, ∑ e, (if H e.1 e.2 then 0 else C) * X r e := by
    simp only [incidenceFunctional, penalty, sub_mul, Finset.sum_sub_distrib]
  have hpenH : incidenceFunctional penalty (prob H W) = incidenceFunctional c (prob H W) := by
    rw [hpen]
    have hz (r : Fin N) (e : Fin N × Fin N) :
        (if H e.1 e.2 then 0 else C) * prob H W r e = 0 := by
      split
      · exact zero_mul _
      · rw [P_mat_zero_of_not_edge W r e ‹_›, mul_zero]
    simp [hz]
  have hpenBound (α : Profile G) (hα : Identifiable G α) :
      incidenceFunctional penalty (entry α) ≤ B := by
    rw [hpen]
    by_cases hgood : ∀ r v, v ≠ r → H v ((α r).parent v)
    · obtain ⟨β, rfl⟩ := exists_includeFamily hSub α hgood
      have hz (r : Fin N) (e : Fin N × Fin N) :
          (if H e.1 e.2 then 0 else C) * entry β r e = 0 := by
        split
        · exact zero_mul _
        · rw [M_mat_zero_of_not_edge β e ‹_›, mul_zero]
      change incidenceFunctional c (entry β) - _ ≤ B
      simpa only [show entry (includeFamily hSub β) = entry β from rfl, hz,
        Finset.sum_const_zero, sub_zero] using hBound β (includeFamily_unique hSub β hα)
    · push Not at hgood
      obtain ⟨r, v, hv, he⟩ := hgood
      let edge := (v, (α r).parent v)
      have hA : incidenceFunctional c (entry α) ≤ A := by
        apply Finset.sum_le_sum
        intro r _
        apply Finset.sum_le_sum
        intro e _
        exact (mul_le_mul_of_nonneg_right (le_abs_self _) (M_mat_range α r e).1).trans
          (by simpa using mul_le_mul_of_nonneg_left (M_mat_range α r e).2 (abs_nonneg (c r e)))
      have hnon (r : Fin N) (e : Fin N × Fin N) :
          0 ≤ (if H e.1 e.2 then 0 else C) * entry α r e :=
        mul_nonneg (by split <;> simp [hC]) (M_mat_range α r e).1
      have hused : entry α r edge = 1 := by simp [entry, Row.usesEdge, edge, hv]
      have hforce : C ≤ ∑ r, ∑ e, (if H e.1 e.2 then 0 else C) * entry α r e := by
        calc
          C = (if H edge.1 edge.2 then 0 else C) * entry α r edge := by
            rw [hused, mul_one, ite_eq_right he]
          _ ≤ ∑ e, (if H e.1 e.2 then 0 else C) * entry α r e :=
            Finset.single_le_sum (fun e _ => hnon r e) (Finset.mem_univ edge)
          _ ≤ _ := Finset.single_le_sum
            (fun k _ => Finset.sum_nonneg fun e _ => hnon k e) (Finset.mem_univ r)
      dsimp [C] at hforce
      linarith [neg_abs_le B]
  have hl : RightLimit
      (fun ε => incidenceFunctional penalty (prob G (extendRates (H := H) W ε)))
      (incidenceFunctional penalty (prob H W)) := by
    apply RightLimit.sum
    intro r _
    apply RightLimit.sum
    intro e _
    exact (RightLimit.const (penalty r e)).mul (spanning_P_limit hSub hSum r e)
  have hpos : 0 < incidenceFunctional penalty (prob H W) - B := by
    rw [hpenH]
    exact sub_pos.mpr hStrict
  obtain ⟨η, hη, hclose⟩ := hl _ hpos
  let ε := η / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let W' := extendRates (H := H) W ε
  have hstrict' : B < incidenceFunctional penalty (prob G W') := by
    have hh := abs_lt.mp (hclose ε hε (by dsimp [ε]; linarith))
    dsimp [W']
    linarith [hh.1]
  have hsum' (r : Fin N) : 0 < partition G W' r :=
    treeSum_pos_of_tree (fun u v _ => extendRates_pos hW hε u v)
      ⟨includeTree hSub r (tree_exists_of_treeSum (hSum r)).some⟩
  have hn : ¬ Hull G W' := fun ha =>
    (not_le_of_gt hstrict') (functional_bound_of_conjectureA ha penalty B hpenBound)
  exact ⟨W', fun u v _ => extendRates_pos hW hε u v, hsum', hn,
    fun hb => hn ((conjectureA_iff_conjectureB hsum').mpr hb)⟩

/-- A finite collection of lower and upper bounds has a common point when
every lower bound is below every upper bound. -/
private theorem exists_between_bounds {J : Type} [Fintype J]
    (a l u : J → ℝ) (h : ∀ j k, a j < 0 → 0 < a k → l j ≤ u k) :
    ∃ x, (∀ j, a j < 0 → l j ≤ x) ∧ (∀ k, 0 < a k → x ≤ u k) := by
  classical
  let lows := Finset.univ.filter fun j => a j < 0
  let highs := Finset.univ.filter fun j => 0 < a j
  by_cases hl : lows.Nonempty
  · obtain ⟨j, hj, hmax⟩ := lows.exists_max_image l hl
    exact ⟨l j, fun i hi => hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩),
      fun k hk => h j k (Finset.mem_filter.mp hj).2 hk⟩
  · by_cases hu : highs.Nonempty
    · obtain ⟨k, _, hmin⟩ := highs.exists_min_image u hu
      exact ⟨u k, fun j hj => (hl ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩).elim,
        fun i hi => hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩
    · exact ⟨0, fun j hj => (hl ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩).elim,
        fun k hk => (hu ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩).elim⟩

/-- Closure of a finitely specified system under limits of its right-hand sides.
Eliminating one coordinate gives the zero-coefficient rows and the pairwise
comparisons between lower and upper bounds. -/
private theorem finiteSystem_limit {I : Type} (s : Finset I) :
    ∀ (J : Type) [Fintype J] (a : J → I → ℝ) (b : J → ℝ) (f : J → ℝ → ℝ),
      (∀ j, RightLimit (f j) (b j)) →
      (∃ η > 0, ∀ ε, 0 < ε → ε < η →
        ∃ x : I → ℝ, ∀ j, (∑ i ∈ s, a j i * x i) ≤ f j ε) →
      ∃ x : I → ℝ, ∀ j, (∑ i ∈ s, a j i * x i) ≤ b j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro J _ a b f hf happ
    obtain ⟨η, hη, happ⟩ := happ
    refine ⟨fun _ => 0, fun j => ?_⟩
    simp only [Finset.sum_empty]
    by_contra! h
    obtain ⟨ν, hν, hcl⟩ := hf j (-b j) (by linarith)
    let ε := min η ν / 2
    have hε : 0 < ε := div_pos (lt_min hη hν) (by norm_num)
    have hle : ε < min η ν := by dsimp [ε]; linarith [lt_min hη hν]
    obtain ⟨x, hx⟩ := happ ε hε (hle.trans_le (min_le_left _ _))
    have hu := (abs_lt.mp (hcl ε hε (hle.trans_le (min_le_right _ _)))).2
    simp only [Finset.sum_empty] at hx
    linarith [hx j]
  | @insert i s hi ih =>
    intro J _ a b f hf happ
    let A (j : J) := a j i
    let keep : J ⊕ (J × J) → Prop
      | Sum.inl j => A j = 0
      | Sum.inr (j, k) => A j < 0 ∧ 0 < A k
    let row (q : J ⊕ (J × J)) (v : I) := if keep q then
      match q with
      | Sum.inl j => a j v
      | Sum.inr (j, k) => A k * a j v + (-A j) * a k v
      else 0
    let rhs (g : J → ℝ) (q : J ⊕ (J × J)) := if keep q then
      match q with
      | Sum.inl j => g j
      | Sum.inr (j, k) => A k * g j + (-A j) * g k
      else 0
    have hlim (q : J ⊕ (J × J)) :
        RightLimit (fun ε => rhs (fun j => f j ε) q) (rhs b q) := by
      by_cases hh : keep q
      · rcases q with j | ⟨j, k⟩
        · simpa only [rhs, ite_eq_left hh] using hf j
        · simpa only [rhs, ite_eq_left hh] using
            ((RightLimit.const (A k)).mul (hf j)).add ((RightLimit.const (-A j)).mul (hf k))
      · simpa only [rhs, ite_eq_right hh] using RightLimit.const 0
    have hrow (j k : J) (x : I → ℝ) :
        (∑ v ∈ s, (A k * a j v + (-A j) * a k v) * x v) =
        A k * (∑ v ∈ s, a j v * x v) + (-A j) * (∑ v ∈ s, a k v * x v) := by
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    obtain ⟨η, hη, happrox⟩ := happ
    have hsub : ∃ ν > 0, ∀ ε, 0 < ε → ε < ν →
        ∃ x : I → ℝ, ∀ q, (∑ v ∈ s, row q v * x v) ≤ rhs (fun j => f j ε) q := by
      refine ⟨η, hη, fun ε hε hε' => ?_⟩
      obtain ⟨x, hx⟩ := happrox ε hε hε'
      simp only [Finset.sum_insert hi] at hx
      refine ⟨x, fun q => ?_⟩
      by_cases hq : keep q
      · rcases q with j | ⟨j, k⟩
        · have h0 : a j i = 0 := hq
          simpa only [row, rhs, ite_eq_left hq, h0, zero_mul, zero_add] using hx j
        · have hj : A j < 0 := hq.1
          have hk : 0 < A k := hq.2
          have hj' := mul_le_mul_of_nonneg_left (hx j) hk.le
          have hk' := mul_le_mul_of_nonneg_left (hx k) (neg_nonneg.mpr hj.le)
          simp only [row, rhs, ite_eq_left hq, hrow]
          have he : A k * (a j i * x i) + (-A j) * (a k i * x i) = 0 := by dsimp [A]; ring
          rw [mul_add] at hj' hk'
          linarith only [hj', hk', he]
      · simp [row, rhs, hq]
    obtain ⟨x, hx⟩ := ih _ row (rhs b) (fun q ε => rhs (fun j => f j ε) q) hlim hsub
    let t (j : J) := b j - ∑ v ∈ s, a j v * x v
    have hpair (j k : J) (hj : A j < 0) (hk : 0 < A k) : t j / A j ≤ t k / A k := by
      have hq : keep (Sum.inr (j, k)) := ⟨hj, hk⟩
      have hh := hx (Sum.inr (j, k))
      simp only [row, rhs, ite_eq_left hq, hrow] at hh
      apply (div_le_iff_of_neg hj).2
      rw [mul_comm, ← mul_div_assoc]
      apply (div_le_iff₀ hk).2
      dsimp [t]
      linarith only [hh]
    obtain ⟨y, hy, hy'⟩ := exists_between_bounds A (fun j => t j / A j) _ hpair
    refine ⟨Function.update x i y, fun j => ?_⟩
    have ho : (∑ v ∈ s, a j v * Function.update x i y v) = ∑ v ∈ s, a j v * x v := by
      exact Finset.sum_congr rfl fun v hv => by
        have hn : v ≠ i := fun he => hi (he ▸ hv)
        rw [Function.update_of_ne hn]
    rw [Finset.sum_insert hi, Function.update_self, ho]
    rcases lt_trichotomy (A j) 0 with hj | hj | hj
    · have h := (div_le_iff_of_neg hj).1 (hy j hj)
      change t j ≥ y * A j at h
      dsimp [t, A] at h
      rw [mul_comm] at h
      linarith only [h]
    · have hq : keep (Sum.inl j) := hj
      have he := hx (Sum.inl j)
      simp only [row, rhs, ite_eq_left hq] at he
      change a j i = 0 at hj
      simpa only [hj, zero_mul, zero_add] using he
    · have h := (le_div_iff₀ hj).1 (hy' j hj)
      dsimp [t, A] at h
      rw [mul_comm] at h
      linarith only [h]

private theorem finite_mixture_limit {I J : Type} [Fintype I] [Fintype J]
    (s : Finset I) (M : I → J → ℝ) (P : J → ℝ) (f : J → ℝ → ℝ)
    (hlim : ∀ j, RightLimit (f j) (P j))
    (h : ∃ η > 0, ∀ ε, 0 < ε → ε < η → ∃ θ : I → ℝ,
      (∀ i, 0 ≤ θ i) ∧ (∑ i ∈ s, θ i) = 1 ∧
      ∀ j, (∑ i ∈ s, θ i * M i j) = f j ε) :
    ∃ θ : I → ℝ, (∀ i ∈ s, 0 ≤ θ i) ∧ (∑ i ∈ s, θ i) = 1 ∧
      ∀ j, (∑ i ∈ s, θ i * M i j) = P j := by
  classical
  let a : I ⊕ (Bool × (Unit ⊕ J)) → I → ℝ
    | Sum.inl i, k => if k = i then -1 else 0
    | Sum.inr (sign, j), k => (if sign then 1 else -1) *
      (match j with | Sum.inl _ => 1 | Sum.inr j => M k j)
  let rhs (F : J → ℝ) : I ⊕ (Bool × (Unit ⊕ J)) → ℝ
    | Sum.inl _ => 0
    | Sum.inr (sign, j) => (if sign then 1 else -1) *
      (match j with | Sum.inl _ => 1 | Sum.inr j => F j)
  have hR (q : I ⊕ (Bool × (Unit ⊕ J))) :
      RightLimit (fun ε => rhs (fun j => f j ε) q) (rhs P q) := by
    rcases q with i | ⟨b, j | j⟩
    · exact RightLimit.const 0
    · exact RightLimit.const ((if b then 1 else -1) * 1)
    · exact (RightLimit.const (if b then 1 else -1)).mul (hlim j)
  obtain ⟨η, hη, h⟩ := h
  have hsum (x : I → ℝ) (b : Bool) (j : Unit ⊕ J) :
      (∑ i ∈ s, a (Sum.inr (b, j)) i * x i) =
        (if b then 1 else -1) * ∑ i ∈ s, x i *
          (match j with | Sum.inl _ => 1 | Sum.inr j => M i j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [a]
    ring
  have hsingle (x : I → ℝ) (i : I) :
      (∑ k ∈ s, a (Sum.inl i) k * x k) = if i ∈ s then -x i else 0 := by
    simp only [a, ite_mul, neg_one_mul, zero_mul, Finset.sum_ite_eq']
  obtain ⟨x, hx⟩ := finiteSystem_limit s _ a (rhs P) (fun q ε => rhs (fun j => f j ε) q) hR
    ⟨η, hη, fun ε hε he => by
      obtain ⟨θ, hn, ht, hm⟩ := h ε hε he
      refine ⟨θ, fun q => ?_⟩
      rcases q with i | ⟨b, j | j⟩
      · rw [hsingle]
        change _ ≤ 0
        split <;> simp [hn]
      · rw [hsum θ b (Sum.inl j)]
        simp [rhs, ht]
      · rw [hsum θ b (Sum.inr j)]
        simp [rhs, hm]⟩
  refine ⟨x, fun i hi => ?_, ?_, fun j => ?_⟩
  · have hc := hx (Sum.inl i)
    rw [hsingle, ite_eq_left hi] at hc
    exact neg_nonpos.mp hc
  · have hpos := hx (Sum.inr (true, Sum.inl ()))
    have hneg := hx (Sum.inr (false, Sum.inl ()))
    simp only [hsum, rhs, ite_true, Bool.false_eq_true, ite_false, mul_one, one_mul,
      neg_one_mul] at hpos hneg
    linarith only [hpos, hneg]
  · have hpos := hx (Sum.inr (true, Sum.inr j))
    have hneg := hx (Sum.inr (false, Sum.inr j))
    simp only [hsum, rhs, ite_true, Bool.false_eq_true, ite_false, one_mul,
      neg_one_mul] at hpos hneg
    linarith only [hpos, hneg]

/-- Universal validity on a supergraph implies universal validity on its
spanning subgraph whenever the latter has an in-tree at each root. -/
theorem conjectureA_of_spanning_supergraph [DecidableRel H] [DecidableRel G]
    (hSub : ∀ u v, H u v → G u v) (hTree : ∀ r, Nonempty (Row H r))
    (hG : ∀ W : Fin N → Fin N → ℝ, (∀ u v, G u v → 0 < W u v) → Hull G W)
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, H u v → 0 < W u v) : Hull H W := by
  classical
  let s := Finset.univ.filter (Identifiable G)
  let P (j : Fin N × (Fin N × Fin N)) := prob H W j.1 j.2
  let F (j : Fin N × (Fin N × Fin N)) (ε : ℝ) :=
    prob G (extendRates (H := H) W ε) j.1 j.2
  have hSum (r : Fin N) : 0 < partition H W r := treeSum_pos_of_tree hW (hTree r)
  have hlim (j : Fin N × (Fin N × Fin N)) : RightLimit (F j) (P j) :=
    spanning_P_limit hSub hSum j.1 j.2
  have hre (θ : Profile G → ℝ) (hs : ∀ α, ¬ Identifiable G α → θ α = 0)
      (f : Profile G → ℝ) :
      (∑ α ∈ s, θ α * f α) = ∑ α, θ α * f α := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro α _ h
    rw [hs α (by simpa [s] using h), zero_mul]
  obtain ⟨x, hx, hsum, hm⟩ := finite_mixture_limit s
    (fun α (j : Fin N × (Fin N × Fin N)) => entry α j.1 j.2) P F hlim
    ⟨1, zero_lt_one, fun ε hε _ => by
      obtain ⟨θ, ⟨hn, hs, ht⟩, hmat⟩ := hG _ (fun u v _ => extendRates_pos hW hε u v)
      exact ⟨θ, hn, (by simpa only [mul_one] using hre θ hs (fun _ => 1) : (∑ α ∈ s, θ α) = _).trans ht,
        fun j => (hre θ hs _).trans (hmat j.1 j.2).symm⟩⟩
  let θ (α : Profile G) := if α ∈ s then x α else 0
  have hnon (α : Profile G) : 0 ≤ θ α := by
    unfold θ
    by_cases h : α ∈ s <;> simp [h, hx]
  have hsupport (α : Profile G) (h : ¬ Identifiable G α) : θ α = 0 := by
    simp [θ, s, h]
  have hs_filter : (Finset.univ.filter fun α => α ∈ s) = s := by
    ext α
    simp
  have ht (r : Fin N) (e : Fin N × Fin N) :
      (∑ α, θ α * entry α r e) = prob H W r e := by
    simpa only [θ, ite_mul, zero_mul, ← Finset.sum_filter, hs_filter] using hm (r, e)
  have hθ : (∑ α, θ α) = 1 := by
    simpa only [θ, ← Finset.sum_filter, hs_filter] using hsum
  have hrange (α : Profile G) (hα : θ α ≠ 0) : α ∈ Set.range (includeFamily hSub) := by
    apply exists_includeFamily hSub
    intro r v hv
    by_contra he
    let e := (v, (α r).parent v)
    have h0 := ht r e
    rw [P_mat_zero_of_not_edge W r e he] at h0
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun β _ => mul_nonneg (hnon β) (M_mat_range β r e).1)).mp h0 α (Finset.mem_univ _)
    have h1 : entry α r e = 1 := by simp [entry, e, Row.usesEdge, hv]
    exact hα (by simpa [h1] using hz)
  have htransfer (f : Profile G → ℝ) :
      (∑ β, θ (includeFamily hSub β) * f (includeFamily hSub β)) =
        ∑ α, θ α * f α := by
    rw [← Finset.sum_map Finset.univ (includeFamily hSub) (fun α => θ α * f α)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro α _ hα
    have hz : θ α = 0 := by
      by_contra h
      obtain ⟨β, hβ⟩ := hrange α h
      exact hα (Finset.mem_map.mpr ⟨β, Finset.mem_univ _, hβ⟩)
    rw [hz, zero_mul]
  refine ⟨fun β => θ (includeFamily hSub β), ⟨fun _ => hnon _, fun β hb => ?_, ?_⟩,
    fun r e => ?_⟩
  · exact hsupport _ (fun hu => hb (includeFamily_unique hSub β hu))
  · have he : (∑ β, θ (includeFamily hSub β)) = ∑ α, θ α := by
      simpa only [mul_one] using htransfer (fun _ => 1)
    exact he.trans hθ
  · exact ((htransfer fun α => entry α r e).trans (ht r e)).symm

end

end FormalChemResearch.FancherHorowitz.FiniteGraph
