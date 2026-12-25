module

public import FormalChemResearch.FancherHorowitz.Minor
public import FormalChemResearch.FancherHorowitz.ChannelLift

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph
section BalancedRates

noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G]
variable {q : Fin N → Fin N → ℝ}

theorem exists_positive_tree {r : Fin N} (hq : ∀ u v, 0 ≤ q u v)
    (hr : 0 < partition G q r) :
    ∃ T : Row G r, ∀ v, v ≠ r → 0 < q v (T.parent v) := by
  have hex : ∃ T : Row G r, 0 < rowMass q T := by
    by_contra! h
    exact hr.not_ge (Finset.sum_nonpos fun T _ => h T)
  obtain ⟨T, hT⟩ := hex
  refine ⟨T, fun v hv => lt_of_le_of_ne (hq _ _) ?_⟩
  intro he
  exact hT.ne' (Finset.prod_eq_zero
    (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩) he.symm)

theorem stationary_constant_on_positive_arcs
    (hq : ∀ u v, 0 ≤ q u v) (hb : ∀ u, ∑ v, q u v = ∑ v, q v u)
    (t : Fin N → ℝ) (ht : ∀ v, ∑ u, q u v * t u = (∑ u, q v u) * t v) :
    ∀ u v, 0 < q u v → t u = t v := by
  let total := ∑ v, (∑ u, q v u) * t v ^ 2
  have hout : (∑ u, ∑ v, q u v * t u ^ 2) = total := by
    simp only [← Finset.sum_mul, total]
  have hin : (∑ u, ∑ v, q u v * t v ^ 2) = total := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, total, ← hb]
  have hcross : (∑ u, ∑ v, q u v * t u * t v) = total := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ht]
    simp [total, pow_two, mul_assoc]
  have henergy : ∑ u, ∑ v, q u v * (t u - t v) ^ 2 = 0 := by
    calc
      _ = (∑ u, ∑ v, q u v * t u ^ 2) +
          (∑ u, ∑ v, q u v * t v ^ 2) -
          2 * (∑ u, ∑ v, q u v * t u * t v) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = 0 := by rw [hout, hin, hcross]; ring
  have hn (u v : Fin N) : 0 ≤ q u v * (t u - t v) ^ 2 :=
    mul_nonneg (hq u v) (sq_nonneg _)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun u _ => Finset.sum_nonneg fun v _ => hn u v)).mp henergy
  intro u v huv
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hn u v)).mp
    (hz u (Finset.mem_univ u)) v (Finset.mem_univ v)
  rcases mul_eq_zero.mp hz' with h | h
  · exact (huv.ne' h).elim
  · exact sub_eq_zero.mp (by rwa [pow_two, mul_self_eq_zero] at h)

theorem balanced_treeSum_eq (hq : ∀ u v, 0 ≤ q u v)
    (hs : ∀ u v, ¬ G u v → q u v = 0) (hb : ∀ u, ∑ v, q u v = ∑ v, q v u)
    {r : Fin N} (hr : 0 < partition G q r) (u : Fin N) :
    partition G q u = partition G q r := by
  let t := partition G q
  have hflux (x y : Fin N) : traffic G q x y = t x * q x y := by
    by_cases he : G x y
    · simp [traffic, he, t]
    · simp [traffic, he, hs x y he]
  have hstat (x : Fin N) : (∑ y, q y x * t y) = (∑ y, q x y) * t x := by
    simpa only [hflux, mul_comm (t _), ← Finset.sum_mul] using balFlux_stationary G q x
  have he := stationary_constant_on_positive_arcs hq hb t hstat
  obtain ⟨T, hT⟩ := exists_positive_tree hq hr
  have hparent (x : Fin N) : t x = t (T.parent x) := by
    by_cases hx : x = r
    · subst x
      rw [T.root_fixed]
    · exact he x _ (hT x hx)
  have hi (k : ℕ) : t u = t ((T.parent^[k]) u) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hparent _)
  simpa only [T.reaches_root] using hi N

/-- Multiplying rates by a positive factor at each source leaves the row marginals unchanged. -/
theorem P_mat_mul_source (W : Fin N → Fin N → ℝ) (s : Fin N → ℝ)
    (hs : ∀ u, 0 < s u) (r : Fin N) (e : Fin N × Fin N) :
    prob G (fun u v => s u * W u v) r e = prob G W r e := by
  let k := ∏ u ∈ Finset.univ.erase r, s u
  have hw (T : Row G r) :
      rowMass (fun u v => s u * W u v) T = k * rowMass W T := by
    simp [k, rowMass, Exchange.productScore, Finset.prod_mul_distrib]
  have hnum (T : Row G r) :
      (if T.usesEdge e then rowMass (fun u v => s u * W u v) T else 0) =
        k * (if T.usesEdge e then rowMass W T else 0) := by
    split <;> simp_all
  unfold prob
  simp_rw [hnum]
  simp only [partition, hw, ← Finset.mul_sum]
  have hk : 0 < k := Finset.prod_pos fun u _ => hs u
  exact mul_div_mul_left _ _ hk.ne'

theorem P_mat_congr_on_arcs (W V : Fin N → Fin N → ℝ)
    (h : ∀ x y, G x y → W x y = V x y) (r : Fin N) (e : Fin N × Fin N) :
    prob G W r e = prob G V r e := by
  have hw (T : Row G r) : rowMass W T = rowMass V T := by
    unfold rowMass Exchange.productScore
    apply Finset.prod_congr rfl
    intro x hx
    exact h x _ (T.valid_edge x (Finset.mem_erase.mp hx).1)
  simp [prob, partition, hw]

theorem P_mat_balFlux (W : Fin N → Fin N → ℝ)
    (hW : ∀ r, 0 < partition G W r) (r : Fin N) (e : Fin N × Fin N) :
    prob G (traffic G W) r e = prob G W r e := by
  calc
    _ = prob G (fun x y => partition G W x * W x y) r e :=
      P_mat_congr_on_arcs _ _ (fun x y h => by simp [traffic, h]) r e
    _ = _ := P_mat_mul_source W (partition G W) hW r e

theorem balancedFlux_exists_suppressible (hN : 1 < N)
    (hloop : ∀ u, ¬ G u u) (hminor : NoK4Minor (underlyingUndir G))
    (hq : ∀ u v, 0 ≤ q u v) (hs : ∀ u v, ¬ G u v → q u v = 0)
    (hb : ∀ u, ∑ v, q u v = ∑ v, q v u)
    (hor : ∀ u v, 0 < q u v → ¬ 0 < q v u)
    {r : Fin N} (hr : 0 < partition G q r) :
    ∃ a v b, a ≠ b ∧ a ≠ v ∧ b ≠ v ∧ 0 < q a v ∧ q a v = q v b ∧
      (∀ x, 0 < q x v → x = a) ∧ (∀ x, 0 < q v x → x = b) := by
  classical
  let H (u v : Fin N) := 0 < q u v
  have hHG (u v : Fin N) (h : H u v) : G u v := by
    by_contra hnot
    exact h.ne' (hs u v hnot)
  have hHloop (x : Fin N) : ¬ H x x := fun h => hloop x (hHG x x h)
  have hOut (v : Fin N) : ∃ b, H v b := by
    have : Nontrivial (Fin N) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hN)
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨T, hT⟩ := exists_positive_tree hq (by rwa [balanced_treeSum_eq hq hs hb hr w])
    exact ⟨T.parent v, hT v hw.symm⟩
  have hIn (v : Fin N) : ∃ a, H a v := by
    obtain ⟨b, hb'⟩ := hOut v
    have hpos : 0 < ∑ x, q v x :=
      hb'.trans_le (Finset.single_le_sum (fun x _ => hq v x) (Finset.mem_univ b))
    rw [hb v] at hpos
    by_contra! h
    exact hpos.not_ge (Finset.sum_nonpos fun x _ => le_of_not_gt (h x))
  have hmH : NoK4Minor (underlyingUndir H) :=
    noK4Minor_of_subgraph hminor fun x y h => ⟨h.1,
      h.2.elim (fun e => Or.inl (hHG x y e)) (fun e => Or.inr (hHG y x e))⟩
  obtain ⟨v, hv⟩ := noK4Minor_exists_deg_le_two (by omega)
    (U := underlyingUndir H) (fun {_ _} h => ⟨h.1.symm, h.2.symm⟩) (fun _ h => h.1 rfl) hmH
  obtain ⟨a, hav⟩ := hIn v
  obtain ⟨b, hvb⟩ := hOut v
  have hav' : a ≠ v := fun h => hHloop v (h ▸ hav)
  have hbv : b ≠ v := fun h => hHloop v (h ▸ hvb)
  have hab : a ≠ b := fun h => hor a v hav (h ▸ hvb)
  let neigh := Finset.univ.filter (underlyingUndir H v)
  have hpair : ({a, b} : Finset (Fin N)) = neigh :=
    Finset.eq_of_subset_of_card_le (by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav'.symm, Or.inr hav⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbv.symm, Or.inl hvb⟩)
      (by simpa [Finset.card_pair hab] using hv)
  have hInUnique (x : Fin N) (hx : H x v) : x = a := by
    have hxv : v ≠ x := fun h => hHloop v (h ▸ hx)
    have hm : x ∈ neigh := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv, Or.inr hx⟩
    rw [← hpair, Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.resolve_right fun he => hor v b hvb (he ▸ hx)
  have hOutUnique (x : Fin N) (hx : H v x) : x = b := by
    have hxv : v ≠ x := fun h => hHloop v (h ▸ hx)
    have hm : x ∈ neigh := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv, Or.inl hx⟩
    rw [← hpair, Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.resolve_left fun he => hor a v hav (he ▸ hx)
  have hin : ∑ x, q x v = q a v :=
    Finset.sum_eq_single a
      (fun x _ hx => le_antisymm (le_of_not_gt fun hp => hx (hInUnique x hp)) (hq x v))
      (fun hn => (hn (Finset.mem_univ a)).elim)
  have hout : ∑ x, q v x = q v b :=
    Finset.sum_eq_single b
      (fun x _ hx => le_antisymm (le_of_not_gt fun hp => hx (hOutUnique x hp)) (hq v x))
      (fun hn => (hn (Finset.mem_univ b)).elim)
  exact ⟨a, v, b, hab, hav', hbv, hav, hin.symm.trans ((hb v).symm.trans hout),
    hInUnique, hOutUnique⟩

end
end BalancedRates

section TreeReduction

noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop} {q : Fin N → Fin N → ℝ}

abbrev ContractedChannel {K : ℕ} (π : Fin N → Fin K) (w : Fin N → Fin N → ℝ) :=
  Subtype fun e : Fin N × Fin N => 0 < w e.fst e.snd ∧ π e.fst ≠ π e.snd

def contractedDigraph {K : ℕ} (π : Fin N → Fin K) (w : Fin N → Fin N → ℝ) :
    Network K (ContractedChannel π w) :=
  ⟨⟨fun e => π e.val.fst, fun e => π e.val.snd⟩,fun e => e.property.2⟩

def contractedRates {K : ℕ} {π : Fin N → Fin K} {q : Fin N → Fin N → ℝ} :=
  fun e : ContractedChannel π q => q e.val.fst e.val.snd

theorem aggRate_contractedDigraph {K : ℕ} (π : Fin N → Fin K)
    (hq : ∀ u v, 0 ≤ q u v) (a b : Fin K) :
    (contractedDigraph π q).aggRate contractedRates a b =
      ∑ e : Fin N × Fin N, if π e.1 = a ∧ π e.2 = b ∧ a ≠ b then q e.1 e.2 else 0 := by
  classical
  unfold Network.aggRate Network.channels
  rw [Finset.sum_filter]
  change (∑ c : ContractedChannel π q,
    if π c.val.1 = a ∧ π c.val.2 = b then q c.val.1 c.val.2 else 0) = _
  rw [← Finset.sum_subtype (Finset.univ.filter
    (fun e : Fin N × Fin N => 0 < q e.1 e.2 ∧ π e.1 ≠ π e.2)) (by
      simp) (fun e =>
      if π e.1 = a ∧ π e.2 = b then q e.1 e.2 else 0)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : π e.1 = a ∧ π e.2 = b
  · by_cases hab : a = b
    · simp [he, hab]
    · by_cases hq' : 0 < q e.1 e.2
      · simp [he, hq', hab]
      · have hz : q e.1 e.2 = 0 := le_antisymm (le_of_not_gt hq') (hq _ _)
        simp [hz]
  · simp [he, show ¬ (π e.1 = a ∧ π e.2 = b ∧ a ≠ b) from fun h => he ⟨h.1, h.2.1⟩]

theorem contractedDigraph_balanced {K : ℕ} (π : Fin N → Fin K)
    (hq : ∀ u v, 0 ≤ q u v) (hb : ∀ u, ∑ v, q u v = ∑ v, q v u) (a : Fin K) :
    (∑ b, (contractedDigraph π q).aggRate contractedRates a b) =
      ∑ b, (contractedDigraph π q).aggRate contractedRates b a := by
  classical
  simp only [aggRate_contractedDigraph π hq]
  rw [Finset.sum_comm (f := fun b (e : Fin N × Fin N) =>
    if π e.1 = a ∧ π e.2 = b ∧ a ≠ b then q e.1 e.2 else 0),
    Finset.sum_comm (f := fun b (e : Fin N × Fin N) =>
      if π e.1 = b ∧ π e.2 = a ∧ b ≠ a then q e.1 e.2 else 0)]
  have hout (e : Fin N × Fin N) :
      (∑ b : Fin K, if π e.1 = a ∧ π e.2 = b ∧ a ≠ b then q e.1 e.2 else 0) =
        if π e.1 = a ∧ π e.2 ≠ a then q e.1 e.2 else 0 := by
    rw [Finset.sum_eq_single (π e.2)]
    · simp [ne_comm]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have hin (e : Fin N × Fin N) :
      (∑ b : Fin K, if π e.1 = b ∧ π e.2 = a ∧ b ≠ a then q e.1 e.2 else 0) =
        if π e.2 = a ∧ π e.1 ≠ a then q e.1 e.2 else 0 := by
    rw [Finset.sum_eq_single (π e.1)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp only [hout, hin, Fintype.sum_prod_type]
  have hcutout (u v : Fin N) :
      (if π u = a ∧ π v ≠ a then q u v else 0) =
        (if π u = a then q u v else 0) - (if π u = a ∧ π v = a then q u v else 0) := by
    by_cases hu : π u = a <;> by_cases hv : π v = a <;> simp [hu, hv]
  have hcutin (u v : Fin N) :
      (if π v = a ∧ π u ≠ a then q u v else 0) =
        (if π v = a then q u v else 0) - (if π u = a ∧ π v = a then q u v else 0) := by
    by_cases hu : π u = a <;> by_cases hv : π v = a <;> simp [hu, hv]
  simp only [hcutout, hcutin, Finset.sum_sub_distrib, sub_left_inj]
  rw [Finset.sum_comm (f := fun u v : Fin N => if π v = a then q u v else 0)]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : π u = a <;> simp [hu, hb u]

theorem contractedDigraph_noK4Minor {K : ℕ} (π : Fin N → Fin K)
    (hminor : NoK4Minor (underlyingUndir G)) (hs : ∀ u v, ¬ G u v → q u v = 0)
    (hsurj : Function.Surjective π) (hfiber : ∀ x u v, π u = x → π v = x →
      InducedReachable (underlyingUndir G) {z | π z = x} u v) :
    NoK4Minor (underlyingUndir (contractedDigraph π q).underlying) := by
  apply noK4Minor_of_contract hminor π hsurj hfiber
  intro a b hab
  rcases hab.2 with ⟨c, ha, hb⟩ | ⟨c, hb, ha⟩
  · refine ⟨c.val.1, c.val.2, ha, hb, ?_, Or.inl ?_⟩
    · intro h
      exact c.property.2 (congrArg π h)
    · by_contra h
      exact c.property.1.ne' (hs _ _ h)
  · refine ⟨c.val.2, c.val.1, ha, hb, ?_, Or.inr ?_⟩
    · intro h
      exact c.property.2 (congrArg π h.symm)
    · by_contra h
      exact c.property.1.ne' (hs _ _ h)

theorem contractedEdge_pos_of_support {K : ℕ} {π : Fin N → Fin K}
    (hs : ∀ u v, ¬ G u v → q u v = 0) (c : ContractedChannel π q) : G c.val.1 c.val.2 :=
  Classical.byContradiction fun h => c.property.1.ne' (hs _ _ h)

structure PairFiber {K : ℕ} (π : Fin N → Fin K) (i j : Fin N) : Prop where
  surj : π.Surjective
  distinct : i ≠ j
  same : π i = π j
  cases {u v : Fin N} : π u = π v → u = v ∨ (u = i ∧ v = j) ∨ (u = j ∧ v = i)

section TreeContraction

variable {K : ℕ} {π : Fin N → Fin K} {a b r : Fin N}

def contractionMark (π : Fin N → Fin K) (row : Row G r) :=
  fun i => i = r ∨ π (row.parent i) ≠ π i

theorem exists_contractionMark (T : Row G r) (hπ : Function.Surjective π)
    (i : Fin K) : ∃ x, π x = i ∧ contractionMark π T x := by
  obtain ⟨x, hx⟩ := hπ i
  have go (k : ℕ) (y : Fin N) (hy : π y = i) (he : (T.parent^[k]) y = r) :
      ∃ x, π x = i ∧ contractionMark π T x := by
    induction k generalizing y with
    | zero => exact ⟨y, hy, Or.inl he⟩
    | succ k ih =>
      by_cases h : π (T.parent y) = π y
      · exact ih _ (h.trans hy) (by simpa only [Function.iterate_succ_apply] using he)
      · exact ⟨y, hy, Or.inr h⟩
  exact go N x hx (T.reaches_root x)

theorem contractionMark_unique (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (T : Row G r) (hT : ∃ x, x ≠ r ∧ π (T.parent x) = π x) :
    ∀ ⦃x y⦄, π x = π y → contractionMark π T x → contractionMark π T y → x = y := by
  obtain ⟨z, hz, hp⟩ := hT
  have hzm : ¬ contractionMark π T z := fun h => h.elim hz (fun h => h hp)
  have hzab : z = a ∨ z = b := by
    rcases hπ.cases hp.symm with he | he | he
    · exact (hl z (by simpa only [← he] using T.valid_edge z hz)).elim
    · exact Or.inl he.1
    · exact Or.inr he.1
  intro x y hxy hx hy
  rcases hπ.cases hxy with he | he | he
  · exact he
  · exact (hzab.elim (fun h => hzm (he.1.trans h.symm ▸ hx))
      (fun h => hzm (he.2.trans h.symm ▸ hy))).elim
  · exact (hzab.elim (fun h => hzm (he.2.trans h.symm ▸ hy))
      (fun h => hzm (he.1.trans h.symm ▸ hx))).elim

def expansionExit (t : LabelledRow (contractedDigraph π q) (π r)) : Fin K → Fin N :=
  fun i => if hi : i = π r then r else (t.outChan ⟨i,hi⟩).val.fst

theorem expansionExit_project (T : LabelledRow (contractedDigraph π q) (π r))
    (i : Fin K) : π (expansionExit T i) = i := by
  by_cases hi : i = π r
  · simp [expansionExit, hi]
  · exact (congrArg π (dite_eq_right hi)).trans (T.src_outChan ⟨i, hi⟩)

def expansionParent (t : LabelledRow (contractedDigraph π q) (π r)) :=
  fun i => if i = expansionExit t (π i) then
    if h : π i = π r then r else (t.outChan ⟨π i,h⟩).val.snd
  else expansionExit t (π i)

theorem expansionParent_at_exit
    (T : LabelledRow (contractedDigraph π q) (π r)) (i : Fin K) (hi : i ≠ π r) :
    expansionParent T (expansionExit T i) = (T.outChan ⟨i, hi⟩).val.2 := by
  unfold expansionParent
  have he := expansionExit_project T i
  split
  · split
    · next h => exact (hi (he.symm.trans h)).elim
    · rename_i h
      have hh : (⟨π (expansionExit T i), h⟩ : {i // i ≠ π r}) = ⟨i, hi⟩ := Subtype.ext he
      exact congrArg (fun j => (T.outChan j).val.2) hh
  · next h => exact (h (by rw [he])).elim

def expandContractedTree (hπ : PairFiber π a b) (hab : G a b) (hba : G b a)
    (hs : ∀ i j, ¬ G i j → q i j = 0)
    (T : LabelledRow (contractedDigraph π q) (π r)) : Row G r := by
  let p := expansionParent T
  have hr : p r = r := by simp [p, expansionParent, expansionExit]
  have hexRoot : expansionExit T (π r) = r := by simp [expansionExit]
  have hLocal (x : Fin N) : Exchange.Reach p x (expansionExit T (π x)) := by
    by_cases h : x = expansionExit T (π x)
    · exact ⟨0,h⟩
    exact ⟨1,by simp [p,expansionParent,h]⟩
  refine Row.ofSteps p hr ?_ (fun x => iterate_eq_fixed_of_exists hr ?_)

  · intro x hxr
    by_cases hx : x = expansionExit T (π x)
    · have hi : π x ≠ π r := by
        intro h
        exact hxr (hx.trans ((congrArg (expansionExit T) h).trans hexRoot))
      have he : (T.outChan ⟨π x, hi⟩).val.1 = x := by
        simpa only [expansionExit, dite_eq_right hi] using hx.symm
      simpa only [p, expansionParent, ite_eq_left hx, dite_eq_right hi, he] using
        contractedEdge_pos_of_support hs (T.outChan ⟨π x, hi⟩)
    · have he := hπ.cases (expansionExit_project T (π x)).symm
      rcases he with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact (hx h).elim
      · rw [show p x = expansionExit T (π x) from ite_eq_right hx, h₂, h₁]
        exact hab
      · rw [show p x = expansionExit T (π x) from ite_eq_right hx, h₂, h₁]
        exact hba
  · have go (k : ℕ) (y : Fin N) (h : (T.toRootedTree.parent^[k]) (π y) = π r) :
        ∃ j, (p^[j]) y = r := by
      obtain ⟨j, hj⟩ := hLocal y
      induction k generalizing y j with
      | zero => exact ⟨j, hj.trans ((congrArg (expansionExit T) h).trans hexRoot)⟩
      | succ k ih =>
        by_cases hy : π y = π r
        · exact ⟨j, hj.trans ((congrArg (expansionExit T) hy).trans hexRoot)⟩
        let z := (T.outChan ⟨π y, hy⟩).val.2
        have hz : π z = T.toRootedTree.parent (π y) := T.tgt_outChan ⟨π y, hy⟩
        obtain ⟨l, hl⟩ := hLocal z
        obtain ⟨m, hm⟩ := ih z (by
          simpa only [hz, ← Function.iterate_succ_apply] using h) l hl
        exact ⟨m + (j + 1), by
          rw [Function.iterate_add_apply, Function.iterate_succ_apply', hj]
          rw [show p (expansionExit T (π y)) = z from expansionParent_at_exit T (π y) hy, hm]⟩
    exact go K x (T.toRootedTree.reaches_root (π x))

theorem expansionMark_iff (hπ : PairFiber π a b) (hab : G a b) (hba : G b a)
    (hs : ∀ u v, ¬ G u v → q u v = 0) (T : LabelledRow (contractedDigraph π q) (π r))
    (x : Fin N) :
    contractionMark π (expandContractedTree hπ hab hba hs T) x ↔
      x = expansionExit T (π x) := by
  change (x = r ∨ π (expansionParent T x) ≠ π x) ↔ _
  by_cases hx : x = expansionExit T (π x)
  · refine ⟨fun _ => hx, fun _ => ?_⟩
    by_cases hi : π x = π r
    · exact Or.inl (hx.trans ((congrArg (expansionExit T) hi).trans (by simp [expansionExit])))
    · apply Or.inr
      have he := ((contractedDigraph π q).loopless (T.outChan ⟨π x, hi⟩)).symm
      change (contractedDigraph π q).tgt (T.outChan ⟨π x,hi⟩) ≠ (contractedDigraph π q).src (T.outChan ⟨π x,hi⟩) at he
      rw [T.src_outChan] at he
      change π (T.outChan ⟨π x, hi⟩).val.2 ≠ π x at he
      simpa only [expansionParent, ite_eq_left hx, dite_eq_right hi] using he
  · have hxr : x ≠ r := fun h => hx (by simp [h, expansionExit])
    simp [hx, hxr, expansionParent, expansionExit_project]

theorem expansion_has_innerArc (hπ : PairFiber π a b) (hab : G a b) (hba : G b a)
    (hs : ∀ u v, ¬ G u v → q u v = 0) (T : LabelledRow (contractedDigraph π q) (π r)) :
    ∃ x, x ≠ r ∧ π ((expandContractedTree hπ hab hba hs T).parent x) = π x := by
  let U := expandContractedTree hπ hab hba hs T
  have hex : ∃ x, x ≠ expansionExit T (π x) := by
    by_cases h : a = expansionExit T (π a)
    · refine ⟨b, fun h' => hπ.distinct ?_⟩
      rw [← hπ.same] at h'
      exact h.trans h'.symm
    · exact ⟨a, h⟩
  obtain ⟨x, hx⟩ := hex
  have hn : ¬ contractionMark π U x := fun hm => hx ((expansionMark_iff hπ hab hba hs T x).1 hm)
  exact ⟨x, fun h => hn (Or.inl h), Classical.byContradiction fun h => hn (Or.inr h)⟩

def compressionExit (h : π.Surjective) (row : Row G r) :=
  fun i => Classical.choose (exists_contractionMark row h i)

theorem compressionExit_spec (hπ : Function.Surjective π) (T : Row G r)
    (i : Fin K) : π (compressionExit hπ T i) = i ∧ contractionMark π T (compressionExit hπ T i) :=
  (exists_contractionMark T hπ i).choose_spec

theorem compressionExit_eq_iff (hπ : PairFiber π a b)
    (hl : ∀ x, ¬ G x x) (T : Row G r)
    (hT : ∃ x, x ≠ r ∧ π (T.parent x) = π x) (x : Fin N) :
    contractionMark π T x ↔ x = compressionExit hπ.surj T (π x) := by
  constructor
  · intro hx
    have he := compressionExit_spec hπ.surj T (π x)
    exact contractionMark_unique hπ hl T hT he.1.symm hx he.2
  · intro h
    exact h ▸ (compressionExit_spec hπ.surj T (π x)).2

def compressionChannel (hπ : π.Surjective)
    (hq : ∀ i j, G i j → π i ≠ π j → 0 < q i j) (T : Row G r)
    (i : {v : Fin K // v ≠ π r}) : ContractedChannel π q := by
  let u := compressionExit hπ T i.val
  obtain ⟨hu,mark⟩ := compressionExit_spec hπ T i.val
  have hn : u ≠ r := fun e => i.property (hu.symm.trans (congrArg π e))
  have hd := (mark.resolve_left hn).symm
  exact ⟨(u,T.parent u),hq _ _ (T.valid_edge u hn) hd,hd⟩

def compressContractedTree (hπ : PairFiber π a b) (hl : ∀ i, ¬ G i i)
    (hq : ∀ i j, G i j → π i ≠ π j → 0 < q i j) (T : Row G r)
    (hT : ∃ i, i ≠ r ∧ π (T.parent i) = π i) :
    LabelledRow (contractedDigraph π q) (π r) := by
  let exit := compressionExit hπ.surj T
  let p := π ∘ T.parent ∘ exit
  have hr : exit (π r) = r := ((compressionExit_eq_iff hπ hl T hT r).1 (.inl rfl)).symm
  have hp : p (π r) = π r := by simp [p,hr,T.root_fixed]
  let ch := compressionChannel hπ.surj hq T
  have he (i : {i : Fin K // i ≠ π r}) : (contractedDigraph π q).src (ch i) = i.val :=
    (compressionExit_spec hπ.surj T i.val).1
  refine ⟨Row.ofSteps p hp (fun i hi => ⟨ch ⟨i,hi⟩,he ⟨i,hi⟩,rfl⟩)
    (fun i => iterate_eq_fixed_of_exists hp ?_),fun i => ⟨ch i, Network.mem_channels.mpr ⟨he i,rfl⟩⟩⟩

  have go (k : ℕ) (x : Fin N) (hx : (T.parent^[k]) x = r) : ∃ l, (p^[l]) (π x) = π r := by
    induction k generalizing x with
    | zero => exact ⟨0, congrArg π hx⟩
    | succ k ih =>
      obtain ⟨l, hl'⟩ := ih (T.parent x) (by simpa only [Function.iterate_succ_apply] using hx)
      by_cases h : π (T.parent x) = π x
      · exact ⟨l, h ▸ hl'⟩
      · have hm : x = exit (π x) := (compressionExit_eq_iff hπ hl T hT x).1 (Or.inr h)
        have hstep : p (π x) = π (T.parent x) := congrArg (fun y => π (T.parent y)) hm.symm
        exact ⟨l + 1, by rw [Function.iterate_succ_apply, hstep, hl']⟩
  obtain ⟨l, hl'⟩ := go N (exit i) (T.reaches_root _)
  exact ⟨l, (compressionExit_spec hπ.surj T i).1 ▸ hl'⟩

theorem compress_outChan_val (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v) (T : Row G r)
    (hT : ∃ x, x ≠ r ∧ π (T.parent x) = π x) (i : {i : Fin K // i ≠ π r}) :
    ((compressContractedTree hπ hl hq T hT).outChan i).val =
      (compressionExit hπ.surj T i.val, T.parent (compressionExit hπ.surj T i.val)) := rfl

theorem contraction_expand_compress (hπ : PairFiber π a b) (hab : G a b) (hba : G b a)
    (hl : ∀ x, ¬ G x x) (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v)
    (hs : ∀ u v, ¬ G u v → q u v = 0)
    (T : Row G r) (hT : ∃ x, x ≠ r ∧ π (T.parent x) = π x) :
    expandContractedTree hπ hab hba hs (compressContractedTree hπ hl hq T hT) = T := by
  let U := compressContractedTree hπ hl hq T hT
  let exit := compressionExit hπ.surj T
  have hExit (i : Fin K) : expansionExit U i = exit i := by
    by_cases hi : i = π r
    · subst i
      rw [expansionExit, dite_eq_left (show π r = π r from rfl)]
      exact (compressionExit_eq_iff hπ hl T hT r).1 (Or.inl rfl)
    · rw [expansionExit, dite_eq_right hi]
      rfl
  apply Row.ext
  funext x
  change expansionParent U x = T.parent x
  by_cases hx : x = exit (π x)
  · have hx' : x = expansionExit U (π x) := hx.trans (hExit _).symm
    by_cases hi : π x = π r
    · have hroot : x = r := hx'.trans (by simp [expansionExit, hi])
      subst x
      rw [T.root_fixed]
      simp [expansionParent, expansionExit]
    · rw [expansionParent, ite_eq_left hx', dite_eq_right hi]
      change T.parent (exit (π x)) = T.parent x
      exact congrArg T.parent hx.symm
  · have hx' : x ≠ expansionExit U (π x) := fun h => hx (h.trans (hExit _))
    rw [expansionParent, ite_eq_right hx', hExit]
    have hm : ¬ contractionMark π T x := fun h => hx ((compressionExit_eq_iff hπ hl T hT x).1 h)
    have hxr : x ≠ r := fun h => hm (Or.inl h)
    have hp : π (T.parent x) = π x := Classical.byContradiction fun h => hm (Or.inr h)
    have hpx : x ≠ T.parent x := fun h =>
      hl x (by simpa only [← h] using T.valid_edge x hxr)
    have he := (compressionExit_spec hπ.surj T (π x)).1
    rcases hπ.cases hp.symm with hp' | hp' | hp'
    · exact (hpx hp').elim
    · rcases hπ.cases he.symm with h | h | h
      · exact (hx h).elim
      · exact h.2.trans hp'.2.symm
      · exact (hπ.distinct (hp'.1.symm.trans h.1)).elim
    · rcases hπ.cases he.symm with h | h | h
      · exact (hx h).elim
      · exact (hπ.distinct (h.1.symm.trans hp'.1)).elim
      · exact h.2.trans hp'.2.symm

theorem contraction_compress_expand (hπ : PairFiber π a b) (hab : G a b) (hba : G b a)
    (hl : ∀ x, ¬ G x x) (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v)
    (hs : ∀ u v, ¬ G u v → q u v = 0)
    (T : LabelledRow (contractedDigraph π q) (π r)) :
    compressContractedTree hπ hl hq (expandContractedTree hπ hab hba hs T)
      (expansion_has_innerArc hπ hab hba hs T) = T := by
  let U := expandContractedTree hπ hab hba hs T
  have hInner := expansion_has_innerArc hπ hab hba hs T
  apply LabelledRow.ext
  intro i
  have hπi := expansionExit_project T i.val
  have hmark : contractionMark π U (expansionExit T i.val) :=
    (expansionMark_iff hπ hab hba hs T _).2 (by rw [hπi])
  have he : expansionExit T i.val = compressionExit hπ.surj U i.val :=
    (compressionExit_eq_iff hπ hl U hInner _).1 hmark |>.trans
      (congrArg (compressionExit hπ.surj U) hπi)
  apply Subtype.ext
  rw [compress_outChan_val, ← he]
  apply Prod.ext
  · exact dite_eq_right i.property
  · exact expansionParent_at_exit T i.val i.property

def contractionTreeEquiv (hπ : PairFiber π a b) (hab : G a b) (hba : G b a)
    (hl : ∀ i, ¬ G i i) (hq : ∀ i j, G i j → π i ≠ π j → 0 < q i j)
    (hs : ∀ i j, ¬ G i j → q i j = 0) :
    LabelledRow (contractedDigraph π q) (π r) ≃
      {t : Row G r // ∃ i, i ≠ r ∧ π (t.parent i) = π i} :=
  ⟨fun t => ⟨expandContractedTree hπ hab hba hs t, expansion_has_innerArc hπ hab hba hs t⟩,
   fun t => compressContractedTree hπ hl hq t.val t.property,
   contraction_compress_expand hπ hab hba hl hq hs,
   fun t => Subtype.ext (contraction_expand_compress hπ hab hba hl hq hs t.val t.property)⟩

theorem contraction_innerTail_unique (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (T : Row G r) {x y : Fin N}
    (hx : x ≠ r ∧ π (T.parent x) = π x) (hy : y ≠ r ∧ π (T.parent y) = π y) :
    x = y := by
  have hpair (z : Fin N) (hz : z ≠ r ∧ π (T.parent z) = π z) : z = a ∨ z = b := by
    rcases hπ.cases hz.2.symm with h | h | h
    · exact (hl z (by simpa only [← h] using T.valid_edge z hz.1)).elim
    · exact Or.inl h.1
    · exact Or.inr h.1
  by_contra hne
  have hab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    rcases hpair x hx with h | h <;> rcases hpair y hy with h' | h'
    · exact (hne (h.trans h'.symm)).elim
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
    · exact (hne (h.trans h'.symm)).elim
  have hpx : π x = π a := (hpair x hx).elim (fun e => congrArg π e)
    (fun e => (congrArg π e).trans hπ.same.symm)
  obtain ⟨z, hz, hm⟩ := exists_contractionMark T hπ.surj (π a)
  rcases hπ.cases (hz.trans hpx.symm) with h | h | h
  · exact hm.elim (fun h' => hx.1 (h.symm.trans h')) (fun h' => h' (h.symm ▸ hx.2))
  · have he : z = y := hab.elim
      (fun h' => (hπ.distinct (h'.1.symm.trans h.2)).elim) (fun h' => h.1.trans h'.2.symm)
    exact hm.elim (fun h' => hy.1 (he.symm.trans h')) (fun h' => h' (he.symm ▸ hy.2))
  · have he : z = y := hab.elim
      (fun h' => h.1.trans h'.2.symm) (fun h' => (hπ.distinct (h.2.symm.trans h'.1)).elim)
    exact hm.elim (fun h' => hy.1 (he.symm.trans h')) (fun h' => h' (he.symm ▸ hy.2))

theorem contraction_treeWeight (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v) (T : Row G r)
    {z : Fin N} (hz : z ≠ r ∧ π (T.parent z) = π z)
    (w : Fin N → Fin N → ℝ) (w' : ContractedChannel π q → ℝ)
    (hw : ∀ c, w c.val.1 c.val.2 = w' c) :
    rowMass w T = w z (T.parent z) *
      labelMass w' (compressContractedTree hπ hl hq T ⟨z, hz⟩) := by
  classical
  let S := Finset.univ.erase r
  let Inner (x : Fin N) := π (T.parent x) = π x
  have hi : S.filter Inner = {z} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_singleton.mpr (contraction_innerTail_unique hπ hl T
        ⟨(Finset.mem_erase.mp hx).1, hx'⟩ hz)
    · intro hx
      obtain rfl := Finset.mem_singleton.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hz.1, Finset.mem_univ _⟩, hz.2⟩
  change (∏ x ∈ S, w x (T.parent x)) = _
  rw [← Finset.prod_filter_mul_prod_filter_not S Inner, hi, Finset.prod_singleton]
  congr 1
  unfold labelMass
  let D := S.filter fun x => ¬ Inner x
  have hMark (x : Fin N) (hx : x ∈ D) : contractionMark π T x :=
    Or.inr (Finset.mem_filter.mp hx).2
  have hp (x : Fin N) (hx : x ∈ D) : π x ≠ π r := by
    intro he
    have h := contractionMark_unique hπ hl T ⟨z, hz⟩ he (hMark x hx) (Or.inl rfl)
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1 h
  apply Finset.prod_bij (fun x hx => (⟨π x, hp x hx⟩ : {i // i ≠ π r}))
  · exact fun _ _ => Finset.mem_univ _
  · intro x hx y hy h
    exact contractionMark_unique hπ hl T ⟨z, hz⟩ (congrArg Subtype.val h) (hMark x hx) (hMark y hy)
  · intro i _
    let x := compressionExit hπ.surj T i.val
    have he := compressionExit_spec hπ.surj T i.val
    have hx : x ≠ r := fun h => i.property (he.1.symm.trans (congrArg π h))
    exact ⟨x, Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, he.2.resolve_left hx⟩, Subtype.ext he.1⟩
  · intro x hx
    have he := (compressionExit_eq_iff hπ hl T ⟨z, hz⟩ x).1 (hMark x hx)
    rw [← hw, compress_outChan_val, ← he]

end TreeContraction

end
end TreeReduction

end FormalChemResearch.FancherHorowitz.FiniteGraph
