import Conjectures.FancherHorowitz.FixedWDAndSI1.QAdaptive.Cycle

/-!
Fix the potential. Moving in the kernel of the divergence and adjoint observable
changes every family's energy by the same amount. A step to the boundary in
the cheaper direction removes an arc. Nonnegative kernel directions have zero
cost, so a one-sided feasible line never obstructs this reduction.
-/

open Finset Relation

namespace FancherHorowitz.FixedWDAndSI1

noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop}

def flowSupport (q : Fin N → Fin N → ℝ) : Finset (Fin N × Fin N) :=
  univ.filter fun e => 0 < q e.1 e.2

/-- On this support the divergence and the adjoint observable determine the
edge vector. Directions here may have either sign. -/
def IndependentFlowSupport (v : Fin N → ℝ) (q : Fin N → Fin N → ℝ) : Prop :=
  ∀ z : Fin N → Fin N → ℝ, (∀ a b, (a,b) ∉ flowSupport q → z a b = 0) →
    (∀ a, (∑ b, z a b) = ∑ b, z b a) → (∀ a, (∑ b, z a b * (v a - v b)) = 0) → z = 0

private def divAt (z : Fin N → Fin N → ℝ) (a : Fin N) :=
  (∑ b, z a b) - ∑ b, z b a

def flowObservable (v : Fin N → ℝ) (z : Fin N → Fin N → ℝ) (a : Fin N) :=
  ∑ b, z a b * (v a - v b)

private def extendFlow (s : Finset (Fin N × Fin N)) (x : ↥s → ℝ) (a b : Fin N) :=
  if h : (a,b) ∈ s then x ⟨(a,b),h⟩ else 0

private def constraints (s : Finset (Fin N × Fin N)) (v : Fin N → ℝ) (r : Fin N) :
    (↥s → ℝ) →ₗ[ℝ] (↥(univ.erase r) → ℝ × ℝ) where
  toFun x i := (divAt (extendFlow s x) i, flowObservable v (extendFlow s x) i)
  map_add' x y := by
    have he (a b) : extendFlow s (x + y) a b = extendFlow s x a b + extendFlow s y a b := by
      unfold extendFlow
      split <;> simp
    ext i <;> simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, divAt, flowObservable, he,
      add_mul, sum_add_distrib]
    ring
  map_smul' c x := by
    have he (a b) : extendFlow s (c • x) a b = c * extendFlow s x a b := by
      unfold extendFlow
      split <;> simp
    ext i <;> simp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, divAt, flowObservable, he, mul_assoc, ← mul_sum, ← mul_sub]

private theorem sum_obs_zero (v : Fin N → ℝ) (z : Fin N → Fin N → ℝ)
    (hb : ∀ a, divAt z a = 0) : ∑ a, flowObservable v z a = 0 := by
  simp only [flowObservable, mul_sub, sum_sub_distrib, sub_eq_zero]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun a _ => by rw [← sum_mul, ← sum_mul, sub_eq_zero.mp (hb a)]

private theorem zero_of_erase (r : Fin N) (f : Fin N → ℝ)
    (hs : ∑ a, f a = 0) (h : ∀ i : ↥(univ.erase r), f i = 0) : ∀ a, f a = 0 := by
  intro a
  by_cases ha : a = r
  · have he : ∑ i ∈ univ.erase r, f i = 0 := sum_eq_zero fun i hi => h ⟨i, hi⟩
    rw [← add_sum_erase _ _ (mem_univ r), he, add_zero] at hs
    exact ha.symm ▸ hs
  exact h ⟨a, mem_erase.mpr ⟨ha, mem_univ _⟩⟩

private theorem kernel_direction (hN : 2 ≤ N) (v : Fin N → ℝ)
    (s : Finset (Fin N × Fin N)) (hsize : 2 * N - 2 < s.card) :
    ∃ z : Fin N → Fin N → ℝ, (∀ a b, (a,b) ∉ s → z a b = 0) ∧
      (∀ a, divAt z a = 0) ∧ (∀ a, flowObservable v z a = 0) ∧ ∃ a b, 0 < z a b := by
  let r : Fin N := ⟨0, by omega⟩
  let L := constraints s v r
  have hn : ¬ Function.Injective L := by
    intro hi
    have hc := LinearMap.finrank_le_finrank_of_injective hi
    simp [Module.finrank_pi_fintype, Module.finrank_prod] at hc
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨x, y, he, hne⟩ := hn
  obtain ⟨i, hi⟩ := not_forall.mp (mt funext hne)
  have hrel : ∃ w, L w = 0 ∧ 0 < w i := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨y - x, by rw [map_sub, he, sub_self], sub_pos.mpr h⟩
    · exact ⟨x - y, by rw [map_sub, he, sub_self], sub_pos.mpr h⟩
  obtain ⟨w, hw, hwi⟩ := hrel
  let z := extendFlow s w
  have hb : ∀ a, divAt z a = 0 := by
    apply zero_of_erase r
    · simp only [divAt, sum_sub_distrib, sub_eq_zero]
      exact sum_comm
    · exact fun j => congrArg Prod.fst (congrFun hw j)
  refine ⟨z, fun a b h => by simp [z, extendFlow, h], hb,
    zero_of_erase r _ (sum_obs_zero v z hb) (fun j => congrArg Prod.snd (congrFun hw j)),
    i.val.1, i.val.2, ?_⟩
  simpa [z, extendFlow, i.property] using hwi

private def offset (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ) (z : Fin N → Fin N → ℝ) :=
  ∑ a, ∑ b, z a b * (v a - v b) * d (a,b)

theorem IndependentFlowSupport.card_le (hN : 2 ≤ N) {v : Fin N → ℝ}
    {q : Fin N → Fin N → ℝ} (h : IndependentFlowSupport v q) :
    (flowSupport q).card ≤ 2 * N - 2 := by
  by_contra! hsize
  obtain ⟨z, hs, hb, hu, a, b, hp⟩ := kernel_direction hN v _ hsize
  have hz := h z hs (fun a => sub_eq_zero.mp (hb a)) hu
  simp [hz] at hp

private theorem offset_zero (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ)
    (z : Fin N → Fin N → ℝ) (hb : ∀ a, divAt z a = 0)
    (hu : ∀ a, flowObservable v z a = 0) (hn : ∀ a b, 0 ≤ z a b) : offset v d z = 0 := by
  have hz : (∑ a, ∑ b, z a b * (v a - v b)^2) = 0 := by
    calc
      _ = (∑ a, 2 * v a * flowObservable v z a) - ∑ a, flowObservable (fun x => v x ^ 2) z a := by
        simp only [flowObservable, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
      _ = 0 := by simp [hu, sum_obs_zero _ z hb]
  have hnn (a b) := mul_nonneg (hn a b) (sq_nonneg (v a - v b))
  refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
  have h := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => hnn i j)).mp hz a ha
  have he := (sum_eq_zero_iff_of_nonneg (fun j _ => hnn a j)).mp h b hb
  rcases mul_eq_zero.mp he with he | he
  · rw [he, zero_mul, zero_mul]
  · rw [sq_eq_zero_iff.mp he, mul_zero, zero_mul]

private theorem choose_descent (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ)
    {q : Fin N → Fin N → ℝ} (hdep : ¬ IndependentFlowSupport v q) :
    ∃ z : Fin N → Fin N → ℝ, (∀ a b, (a,b) ∉ flowSupport q → z a b = 0) ∧
      (∀ a, divAt z a = 0) ∧ (∀ a, flowObservable v z a = 0) ∧
        0 ≤ offset v d z ∧ ∃ a b, 0 < z a b := by
  have hex : ∃ z : Fin N → Fin N → ℝ, (∀ a b, (a,b) ∉ flowSupport q → z a b = 0) ∧
      (∀ a, divAt z a = 0) ∧ (∀ a, flowObservable v z a = 0) ∧ ∃ a b, 0 < z a b := by
    unfold IndependentFlowSupport at hdep
    push Not at hdep
    obtain ⟨w, hw, hb, hu, hn⟩ := hdep
    obtain ⟨i, hi⟩ := not_forall.mp (mt funext hn)
    obtain ⟨j, hj⟩ := not_forall.mp (mt funext hi)
    rcases lt_or_gt_of_ne (show w i j ≠ 0 from hj) with h | h
    · refine ⟨-w, fun a b he => by simp [hw a b he], fun a => ?_, fun a => ?_, i, j, neg_pos.mpr h⟩
      · simp only [divAt, Pi.neg_apply, sum_neg_distrib, hb a, sub_self]
      · simpa [flowObservable] using hu a
    · exact ⟨w, hw, fun a => sub_eq_zero.mpr (hb a), hu, i, j, h⟩
  obtain ⟨z, hs, hb, hu, hp⟩ := hex
  rcases le_or_gt 0 (offset v d z) with h | h
  · exact ⟨z, hs, hb, hu, h, hp⟩
  have he : ∃ a b, z a b < 0 := by
    by_contra! hn
    exact h.ne (offset_zero v d z hb hu hn)
  obtain ⟨a, b, hab⟩ := he
  refine ⟨-z, fun i j hij => by simp [hs i j hij], ?_, ?_, ?_, a, b, neg_pos.mpr hab⟩
  · intro i
    simpa only [divAt, Pi.neg_apply, Finset.sum_neg_distrib, sub_eq_zero, neg_inj] using hb i
  · intro i
    simpa [flowObservable] using hu i
  · simpa [offset] using h.le

private theorem reduce_support (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ)
    {q : Fin N → Fin N → ℝ} (hq : Circulation G q) (hdep : ¬ IndependentFlowSupport v q) :
    ∃ p, Circulation G p ∧ flowSupport p ⊂ flowSupport q ∧
      flowObservable v p = flowObservable v q ∧
      ∀ α : TreeFamily G, circulationEnergy p v d α ≤ circulationEnergy q v d α := by
  obtain ⟨z, hs, hb, hu, hc, a, b, hp⟩ := choose_descent v d hdep
  have hsub (e) (he : e ∈ flowSupport z) : e ∈ flowSupport q :=
    by_contra fun hn => (mem_filter.mp he).2.ne' (hs _ _ hn)
  obtain ⟨e, he, hmin⟩ := (flowSupport z).exists_min_image (fun f => q f.1 f.2 / z f.1 f.2)
    ⟨(a,b), mem_filter.mpr ⟨mem_univ _, hp⟩⟩
  let t := q e.1 e.2 / z e.1 e.2
  have ht : 0 < t := div_pos (mem_filter.mp (hsub e he)).2 (mem_filter.mp he).2
  let p := fun i j => q i j - t * z i j
  have hvanish (i j) (h : q i j = 0) : p i j = 0 := by
    have hn : (i,j) ∉ flowSupport q := by simp [flowSupport, h]
    simp [p, hs i j hn, h]
  have hle (i j) : t * z i j ≤ q i j := by
    rcases le_or_gt (z i j) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le h).trans (hq.nonneg i j)
    exact (le_div_iff₀ h).mp (hmin (i,j) (mem_filter.mpr ⟨mem_univ _, h⟩))
  refine ⟨p, ⟨fun i j => sub_nonneg.mpr (hle i j), fun i j hij => hvanish i j
    (hq.support i j hij), fun i => ?_⟩, ⟨?_, ?_⟩, ?_, fun α => ?_⟩
  · have heq := sub_eq_zero.mp (hb i)
    simp only [p, sum_sub_distrib, ← mul_sum, heq, hq.balance i]
  · intro f hf
    refine mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne (hq.nonneg _ _) ?_⟩
    intro h
    exact (mem_filter.mp hf).2.ne' (hvanish _ _ h.symm)
  · intro h
    have hzero : p e.1 e.2 = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (mem_filter.mp he).2.ne').symm
    exact (mem_filter.mp (h (hsub e he))).2.ne' hzero
  · funext i
    have hz := hu i
    unfold flowObservable at hz ⊢
    simp only [p, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, hz, mul_zero, sub_zero]
  · have heq : circulationEnergy z v d α = offset v d z := by
      simp only [circulationEnergy, offset, ← mul_assoc, mul_add, sum_add_distrib]
      have hz (i) : (∑ j, z i j * (v i - v j) * G_factor d α i) = 0 := by
        rw [← sum_mul, show (∑ j, z i j * (v i - v j)) = 0 from hu i, zero_mul]
      simp [hz]
    have hp' : p + t • z = q := by ext; simp [p]
    have ha := circulationEnergy_add v d α p (t • z)
    rw [hp', circulationEnergy_smul, heq] at ha
    exact le_trans (le_add_of_nonneg_right (mul_nonneg ht.le hc)) ha.ge

/-- Without increasing *any* family gap one can pass to a subflow support of
size at most twice the number of non-root vertices. Mass may change. -/
theorem exists_sparse_circulation (hN : 2 ≤ N) (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ)
    {q : Fin N → Fin N → ℝ} (hq : Circulation G q) :
    ∃ p, Circulation G p ∧ flowSupport p ⊆ flowSupport q ∧ IndependentFlowSupport v p ∧
      (flowSupport p).card ≤ 2 * N - 2 ∧ flowObservable v p = flowObservable v q ∧
      ∀ α : TreeFamily G, circulationEnergy p v d α ≤ circulationEnergy q v d α := by
  generalize hcard : (flowSupport q).card = n
  induction n using Nat.strong_induction_on generalizing q with
  | ind n ih =>
    by_cases h : IndependentFlowSupport v q
    · exact ⟨q, hq, Subset.rfl, h, h.card_le hN, rfl, fun _ => le_rfl⟩
    obtain ⟨p, hp, hsub, hu, hle⟩ := reduce_support v d hq h
    obtain ⟨w, hw, hsub', hi, hc, hu', hle'⟩ := ih _ ((card_lt_card hsub).trans_eq hcard) hp rfl
    exact ⟨w, hw, hsub'.trans hsub.1, hi, hc, hu'.trans hu, fun α => (hle' α).trans (hle α)⟩

/-- The normalized test needs only circulations with at most `2 * N - 2`
positive arcs. A zero terminal flow is harmless because a unique family exists. -/
theorem adaptiveBound_iff_sparse (hN : 2 ≤ N) (hConn : ∀ a b, ReflTransGen G a b)
    (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ) :
    AdaptiveBound G v d ↔ ∀ q ∈ CirculationSimplex G, IndependentFlowSupport v q →
      (flowSupport q).card ≤ 2 * N - 2 →
      ∃ α : TreeFamily G, IsUniquelyConstructable G α ∧ 0 ≤ circulationEnergy q v d α := by
  classical
  refine ⟨fun h q hq _ _ => h q hq, fun h q hq => ?_⟩
  obtain ⟨p, hp, _, hind, hc, _, hle⟩ := exists_sparse_circulation hN v d hq.1
  by_cases hn : p = 0
  · obtain ⟨α, hα⟩ := (uniqueFamilies_finite_nonempty G hConn).2
    exact ⟨α, hα, by simpa [hn, circulationEnergy] using hle α⟩
  have hi := inv_pos.mpr (hp.mass_pos hn)
  have he : flowSupport ((∑ a, ∑ b, p a b)⁻¹ • p) = flowSupport p := by
    ext e
    simp only [flowSupport, mem_filter, Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hi]
  obtain ⟨α, hu, hw⟩ := h _ (hp.normalize hn)
    (by unfold IndependentFlowSupport; rw [he]; exact hind) (he ▸ hc)
  rw [circulationEnergy_smul] at hw
  exact ⟨α, hu, (nonneg_of_mul_nonneg_right hw hi).trans (hle α)⟩

end

end FancherHorowitz.FixedWDAndSI1
