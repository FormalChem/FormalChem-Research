module

public import FormalChemResearch.FancherHorowitz.ChannelLift

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph
noncomputable section
variable {N : ℕ} {G : Fin N → Fin N → Prop} {q : Fin N → Fin N → ℝ}

def cutTreeScore {r : Fin N} (t : Row G r) (price : Fin N × Fin N → ℝ) :=
  Finset.sum (Finset.univ.erase r) (fun i => price (i,t.parent i))

def treeIncidence {r : Fin N} (t : Row G r) := fun a => if t.usesEdge a then (1 : ℝ) else 0

def DominantMass (H : Fin N → Fin N → Prop) [DecidableRel H]
    (mass : (i : Fin N) → Row H i → ℝ) : Prop :=
  ∃ p : Profile H → ℝ, (∀ t, 0 ≤ p t) ∧ (∀ t, p t ≠ 0 → Strict H t) ∧
    (∀ i, ∑ row, mass i row = ∑ t, p t) ∧
    ∀ i a, ∑ row, mass i row * treeIncidence row a = ∑ t, p t * entry t i a

variable [DecidableRel G]

theorem dominantMass_of_indexed {I : Type} [Fintype I]
    {m : ∀ r, Row G r → ℝ} (F : I → Profile G) (w : I → ℝ)
    (hn : ∀ i, 0 ≤ w i) (hs : ∀ i, w i ≠ 0 → Strict G (F i))
    (ht : ∀ r, (∑ T, m r T) = ∑ i, w i)
    (hm : ∀ r e, (∑ T, m r T * treeIncidence T e) = ∑ i, w i * entry (F i) r e) :
    DominantMass G m := by
  classical
  let θ (α : Profile G) := ∑ i, if F i = α then w i else 0
  have hp (f : Profile G → ℝ) : (∑ α, θ α * f α) = ∑ i, w i * f (F i) := by
    simp only [θ, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by simp
  refine ⟨θ, fun α => Finset.sum_nonneg fun i _ => by split <;> simp [hn], ?_, ?_, ?_⟩
  · intro α hα
    by_contra hh
    apply hα
    apply Finset.sum_eq_zero
    intro i _
    split
    · rename_i he
      by_contra h
      exact hh (he ▸ hs i h)
    · rfl
  · intro r
    rw [ht]
    simpa only [mul_one] using (hp (fun _ => 1)).symm
  · intro r e
    rw [hm, hp]

theorem DominantMass.add {m₁ m₂ : ∀ r, Row G r → ℝ}
    (h₁ : DominantMass G m₁) (h₂ : DominantMass G m₂) :
    DominantMass G (fun r T => m₁ r T + m₂ r T) := by
  obtain ⟨θ₁, h₁n, h₁s, h₁t, h₁m⟩ := h₁
  obtain ⟨θ₂, h₂n, h₂s, h₂t, h₂m⟩ := h₂
  refine ⟨fun α => θ₁ α + θ₂ α, fun α => add_nonneg (h₁n α) (h₂n α), ?_, ?_, ?_⟩
  · intro α h
    by_cases h' : θ₁ α = 0
    · exact h₂s α (by simpa [h'] using h)
    · exact h₁s α h'
  · intro r
    simp [Finset.sum_add_distrib, h₁t r, h₂t r]
  · intro r e
    simp only [add_mul, Finset.sum_add_distrib, h₁m r e, h₂m r e]

theorem dominantMass_zero {m : ∀ r, Row G r → ℝ}
    (h : ∀ r T, m r T = 0) : DominantMass G m :=
  ⟨fun _ => 0, fun _ => le_rfl, fun _ hn => (hn rfl).elim,
    fun _ => by simp [h], fun _ _ => by simp [h]⟩

theorem DominantMass.normalize {W : Fin N → Fin N → ℝ}
    (h : DominantMass G fun _ T => rowMass W T) {r₀ : Fin N}
    (hr : 0 < partition G W r₀) : StrictHull G W := by
  obtain ⟨θ, hn, hs, ht, hm⟩ := h
  let Z := ∑ α, θ α
  have hZ : 0 < Z := by simpa only [Z, ← ht r₀, partition] using hr
  refine ⟨fun α => θ α / Z, fun α => div_nonneg (hn α) hZ.le, ?_, ?_, ?_⟩
  · intro α ha
    have he : θ α = 0 := Classical.byContradiction fun h => ha (hs α h)
    simp [he]
  · rw [← Finset.sum_div]
    exact div_self hZ.ne'
  · intro r e
    have hnum (T : Row G r) :
        (if T.usesEdge e then rowMass W T else 0) = rowMass W T * treeIncidence T e := by
      simp [treeIncidence, mul_ite]
    simp only [prob, partition, hnum, hm, ht, div_mul_eq_mul_div, Finset.sum_div, Z]

omit [DecidableRel G] in
theorem total_score (A B : Profile G) (h : edgeMultiset A = edgeMultiset B)
    (p : Fin N × Fin N → ℝ) :
    ∑ r, cutTreeScore (A r) p = ∑ r, cutTreeScore (B r) p := by
  let w (i j : Fin N) := Real.exp (p (i,j))
  have eq (T : Profile G) : Real.exp (∑ r, cutTreeScore (T r) p) =
      ∏ a : Fin N × Fin N, w a.1 a.2 ^ edgeMultiset T a := by
    rw [Real.exp_sum]
    simp only [cutTreeScore,Real.exp_sum]
    exact Exchange.product_counts w (fun i => (T i).parent)
  exact Real.exp_injective (by rw [eq,eq,h])

omit [DecidableRel G] in
theorem dominant_from_lexicographic (α : Profile G) (A B : Fin N × Fin N → ℝ)
    (hA : ∀ r (T : Row G r), cutTreeScore T A ≤ cutTreeScore (α r) A)
    (hB : ∀ r T, cutTreeScore T A = cutTreeScore (α r) A → T ≠ α r →
      cutTreeScore T B < cutTreeScore (α r) B) : Strict G α := by

  apply (profile_si1 α).mp
  intro β hm
  have ha := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ Finset.univ) =>
    hA i (β i))).mp (total_score β α hm A)
  have le (i) : cutTreeScore (β i) B ≤ cutTreeScore (α i) B := by
    by_cases h : β i = α i
    · rw [h]
    exact (hB _ _ (ha i (Finset.mem_univ _)) h).le
  have hb := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ Finset.univ) =>
    le i)).mp (total_score β α hm B)
  exact funext fun i => by_contra fun h =>
    (hB _ _ (ha i (Finset.mem_univ _)) h).ne (hb i (Finset.mem_univ _))

omit [DecidableRel G] in
theorem treeWeight_exp_score (W : Fin N → Fin N → ℝ)
    (hW : ∀ x y, G x y → 0 < W x y) {r : Fin N} (T : Row G r) :
    Real.exp (cutTreeScore T (fun e => Real.log (W e.1 e.2))) = rowMass W T := by
  rw [cutTreeScore, Real.exp_sum, rowMass, Exchange.productScore]
  apply Finset.prod_congr rfl
  intro x hx
  exact Real.exp_log (hW x _ (T.valid_edge x (Finset.mem_erase.mp hx).1))

theorem multi_observation_mixture {K : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {M : Network K C} {W : C → ℝ} {θ : LabelledProfile M → ℝ}
    (ht : ∑ β, θ β = 1) (hm : ∀ r c, labelProb M W r c = ∑ β, θ β * labelEntry β r c)
    {r : Fin K} (hZ : 0 < labelTotal M W r)
    (F : LabelledRow M r → ℝ)
    (hF : (∃ k, ∀ T, F T = k) ∨
      ∃ i : {i // i ≠ r}, ∃ g : C → ℝ, ∀ T, F T = g (T.outChan i)) :
    (∑ T, labelMass W T * F T) =
      labelTotal M W r * ∑ β, θ β * F (β r) := by
  classical
  rcases hF with ⟨k, hk⟩ | ⟨i, g, hg⟩
  · simp_rw [hk, ← Finset.sum_mul, ht, one_mul, labelTotal]
  · let φ (c : C) := if M.src c = i.val then g c else 0
    have hf (T : LabelledRow M r) :
        F T = ∑ c, if T.multiUsesChan c then φ c else 0 := by
      rw [hg, Finset.sum_eq_single (T.outChan i)]
      · simp [φ, T.src_outChan]
      · intro c _ hc
        by_cases he : T.multiUsesChan c = true
        · obtain ⟨j, rfl⟩ := LabelledRow.multiUsesChan_iff.mp he
          have hj : M.src (T.outChan j) ≠ i.val :=
            fun h => hc (congrArg T.outChan (Subtype.ext ((T.src_outChan j).symm.trans h)))
          simp [φ, hj]
        · simp [he]
      · simp
    have hnum (c : C) :
        (∑ T : LabelledRow M r, if T.multiUsesChan c then labelMass W T else 0) =
          labelTotal M W r * ∑ β, θ β * labelEntry β r c := by
      have he := (div_eq_iff hZ.ne').mp (hm r c)
      simpa only [labelProb, mul_comm] using he
    simp_rw [hf, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun β c =>
      labelTotal M W r * (θ β * (if (β r).multiUsesChan c then φ c else 0)))]
    apply Finset.sum_congr rfl
    intro c _
    have hleft (T : LabelledRow M r) :
        labelMass W T * (if T.multiUsesChan c then φ c else 0) =
          (if T.multiUsesChan c then labelMass W T else 0) * φ c := by
      split <;> simp
    have hright (β : LabelledProfile M) :
        θ β * (if (β r).multiUsesChan c then φ c else 0) =
          (θ β * labelEntry β r c) * φ c := by
      simp [labelEntry, mul_ite, ite_mul]
    simp_rw [hleft, hright]
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, hnum, mul_assoc]

def supportTree {H : Fin N → Fin N → Prop} (h : ∀ i j, H i j → G i j)
    (i : Fin N) : Row H i ↪ Row G i :=
  ⟨fun t => ⟨t.parent,t.legal.1,fun j hj => h _ _ (t.valid_edge j hj)⟩,
    fun _ _ e => Row.ext (congrArg (Row.parent : Row G i → _) e)⟩

omit [DecidableRel G] in
theorem supportFamily_dominant {H : Fin N → Fin N → Prop} [DecidableRel H]
    (hsub : ∀ x y, H x y → G x y) {α : Profile H} (ha : Strict H α) :
    Strict G (fun r => supportTree hsub r (α r)) := by
  classical
  obtain ⟨w, hw, hmax⟩ := ha
  let A (e : Fin N × Fin N) : ℝ := if H e.1 e.2 then 0 else -1
  let B (e : Fin N × Fin N) : ℝ := Real.log (w e.1 e.2)
  have ha0 (r : Fin N) : cutTreeScore (supportTree hsub r (α r)) A = 0 :=
    Finset.sum_eq_zero fun x hx => ite_eq_left ((α r).valid_edge x (Finset.mem_erase.mp hx).1)
  apply dominant_from_lexicographic _ A B
  · intro r T
    rw [ha0]
    exact Finset.sum_nonpos fun x _ => by unfold A; split <;> norm_num
  · intro r T hA hne
    rw [ha0] at hA
    have hneg (x : Fin N) (_ : x ∈ Finset.univ.erase r) : A (x, T.parent x) ≤ 0 := by
      unfold A
      split <;> norm_num
    have hzero := (Finset.sum_eq_zero_iff_of_nonpos hneg).mp hA
    let T' : Row H r := ⟨T.parent, T.legal.1, fun x hx => by
      have hc := hzero x (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩)
      by_contra hn
      simp [A, hn] at hc⟩
    have hn : T' ≠ α r := fun h => hne (congrArg (supportTree hsub r) h)
    have hlt := hmax r T' hn
    apply Real.exp_lt_exp.mp
    change Real.exp (cutTreeScore T' B) < Real.exp (cutTreeScore (α r) B)
    rw [treeWeight_exp_score w hw, treeWeight_exp_score w hw]
    exact hlt

theorem dominantMass_of_support {H : Fin N → Fin N → Prop} [DecidableRel H]
    (hsub : ∀ x y, H x y → G x y) (hs : ∀ x y, ¬ H x y → q x y = 0)
    (h : DominantMass H (fun _ T => rowMass q T)) :
    DominantMass G (fun _ T => rowMass q T) := by
  classical
  obtain ⟨θ, hn, hD, ht, hm⟩ := h
  have hsum (r : Fin N) (f : Row G r → ℝ) :
      (∑ T, rowMass q T * f T) =
        ∑ T : Row H r, rowMass q T * f (supportTree hsub r T) := by
    let E := supportTree hsub r
    have he : (∑ T ∈ Finset.univ.map E, rowMass q T * f T) =
        ∑ T : Row H r, rowMass q T * f (E T) := by rw [Finset.sum_map]; rfl
    rw [← he]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro T _ hT
    have hp : ¬ ∀ x, x ≠ r → H x (T.parent x) := fun hh =>
      hT (Finset.mem_map.mpr ⟨⟨T.parent, T.legal.1, hh⟩,
        Finset.mem_univ _, Row.ext rfl⟩)
    push Not at hp
    obtain ⟨x, hx, hx'⟩ := hp
    rw [show rowMass q T = 0 from Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩) (hs _ _ hx'), zero_mul]
  apply dominantMass_of_indexed (fun α r => supportTree hsub r (α r)) θ hn
    (fun α hα => supportFamily_dominant hsub (α := α) (hD α hα))
  · intro r
    simpa only [mul_one] using (hsum r (fun _ => 1)).trans (by simpa only [mul_one] using ht r)
  · intro r e
    exact (hsum r (fun T => treeIncidence T e)).trans (hm r e)

theorem dominantMass_of_tiny (hN : N ≤ 1) (q : Fin N → Fin N → ℝ) :
    DominantMass G (fun _ T => rowMass q T) := by
  classical
  let : Subsingleton (Fin N) := Fintype.card_le_one_iff_subsingleton.mp (by simpa using hN)
  let α (r : Fin N) : Row G r :=
    ⟨fun _ => r, ⟨rfl,fun i => ⟨1,rfl⟩⟩,fun x h => (h (Subsingleton.elim x r)).elim⟩
  have huniq (r : Fin N) (T : Row G r) : T = α r :=
    Row.ext (funext fun _ => Subsingleton.elim _ _)
  have hpos (r : Fin N) : rowMass q (α r) = 1 := by
    have he : (Finset.univ.erase r : Finset (Fin N)) = ∅ := by
      ext x
      simp [Subsingleton.elim x r]
    simp [rowMass, Exchange.productScore, he]
  apply dominantMass_of_indexed (fun _ : Unit => α) (fun _ => 1)
    (fun _ => zero_le_one)
    (fun _ _ => ⟨fun _ _ => 1, fun _ _ _ => zero_lt_one, fun r T h => (h (huniq r T)).elim⟩)
  · intro r
    rw [Finset.sum_eq_single (α r)]
    · simp [hpos r]
    · intro T _ h
      exact (h (huniq r T)).elim
    · simp
  · intro r e
    rw [Finset.sum_eq_single (α r)]
    · simp [hpos r, treeIncidence, entry]
    · intro T _ h
      exact (h (huniq r T)).elim
    · simp

end

end FormalChemResearch.FancherHorowitz.FiniteGraph
