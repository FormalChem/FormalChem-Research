module

public import FormalChemResearch.FancherHorowitz.MatrixFlow

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.Gibbs
open OrderFive Filter
noncomputable section
variable {N : ℕ} (G : Fin N → Fin N → Prop)

def familyWeight (w : Fin N → Fin N → ℝ) (A : Profile G) :=
  Finset.prod Finset.univ fun a => w a.1 a.2 ^ edgeMultiset A a

theorem familyWeight_eq_prod_treeSum (W : Fin N → Fin N → ℝ) (σ : Profile G) :
    familyWeight G W σ = ∏ r, rowMass W (σ r) := by
  let f (r : Fin N) (e : Fin N × Fin N) := if (σ r).usesEdge e then W e.1 e.2 else 1
  have ht (r : Fin N) : rowMass W (σ r) = ∏ e, f r e := by
    have he : Finset.univ.erase r = Finset.univ.filter (fun v => v ≠ r) := by ext; simp
    rw [Fintype.prod_prod_type, rowMass, Exchange.productScore, he, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro v _
    by_cases hv : v = r <;> simp [f, Row.usesEdge, hv]
  simp_rw [ht]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro e _
  unfold edgeMultiset Exchange.frequencies
  rw [← Finset.prod_const, Finset.prod_filter]
  rfl

theorem familyWeight_eq_of_edgeMultiset_eq (W : Fin N → Fin N → ℝ) {σ τ : Profile G}
    (h : edgeMultiset σ = edgeMultiset τ) : familyWeight G W σ = familyWeight G W τ := by
  simp only [familyWeight, h]

variable [DecidableRel G] (W : Fin N → Fin N → ℝ)

theorem sum_familyWeight : ∑ σ, familyWeight G W σ = ∏ r, partition G W r := by
  simp_rw [familyWeight_eq_prod_treeSum]
  exact (Fintype.prod_sum fun _ T => rowMass W T).symm

def familyProb (A : Profile G) := familyWeight G W A / (Finset.univ.prod (partition G W))

def mean (d : Fin N × Fin N → ℝ) := fun r => ∑ a, prob G W r a * d a

theorem F_vec_eq_avg_G (d : Fin N × Fin N → ℝ) (r : Fin N) :
    mean G W d r = (∑ t : Row G r, rowMass W t *
      ∑ a, (if t.usesEdge a then (1 : ℝ) else 0) * d a) / partition G W r := by
  simp only [mean,prob,div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [ite_mul,mul_ite]

theorem familyProb_eq_of_edgeMultiset_eq {σ τ : Profile G}
    (h : edgeMultiset σ = edgeMultiset τ) : familyProb G W σ = familyProb G W τ := by
  rw [familyProb, familyProb, familyWeight_eq_of_edgeMultiset_eq G W h]

theorem sum_familyProb (hZ : ∀ r, 0 < partition G W r) : ∑ σ, familyProb G W σ = 1 := by
  unfold familyProb
  rw [← Finset.sum_div, sum_familyWeight]
  exact div_self (Finset.prod_pos (fun i _ => hZ i)).ne'

theorem familyProb_nonneg (hW : ∀ u v, G u v → 0 < W u v) (σ : Profile G) :
    0 ≤ familyProb G W σ := by
  have ht (r : Fin N) (T : Row G r) : 0 ≤ rowMass W T :=
    by unfold rowMass Exchange.productScore; exact Finset.prod_nonneg fun _ hv => (hW _ _ (T.valid_edge _ (Finset.mem_erase.mp hv).1)).le
  rw [familyProb, familyWeight_eq_prod_treeSum]
  exact div_nonneg (Finset.prod_nonneg fun r _ => ht r _)
    (Finset.prod_nonneg fun r _ => Finset.sum_nonneg fun T _ => ht r T)

theorem treeSum_pos (hW : ∀ u v, G u v → 0 < W u v) (hG : Nonempty (Profile G))
    (r : Fin N) : 0 < partition G W r := by
  obtain ⟨σ⟩ := hG
  unfold partition rowMass Exchange.productScore
  exact Finset.sum_pos (fun T _ =>
    Finset.prod_pos fun _ hv => hW _ _ (T.valid_edge _ (Finset.mem_erase.mp hv).1))
    ⟨σ r, Finset.mem_univ _⟩

/-- Insert a single score factor at the distinguished root in the product of tree sums. -/
theorem F_vec_eq_sum_familyProb (hZ : ∀ r, 0 < partition G W r)
    (d : Fin N × Fin N → ℝ) (r : Fin N) :
    mean G W d r = ∑ σ, familyProb G W σ * totalData d σ r := by
  let f (k : Fin N) (T : Row G k) : ℝ :=
    (rowMass W T / partition G W k) *
      (if k = r then ∑ e, (if T.usesEdge e then (1 : ℝ) else 0) * d e else 1)
  have hsum (k : Fin N) : (∑ T, f k T) = if k = r then mean G W d r else 1 := by
    by_cases hk : k = r
    · subst k
      simp only [f, ite_true, div_mul_eq_mul_div, ← Finset.sum_div, F_vec_eq_avg_G]
    · simp only [f, ite_eq_right hk, mul_one, ← Finset.sum_div]
      exact div_self (hZ k).ne'
  have hprod (σ : Profile G) : ∏ k, f k (σ k) = familyProb G W σ * totalData d σ r := by
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
      familyProb, familyWeight_eq_prod_treeSum, Finset.prod_div_distrib, totalData, entry]
  simpa only [hsum, hprod, Finset.prod_ite_eq', Finset.mem_univ, ite_true] using Fintype.prod_sum f

def classOf (m : Fin N × Fin N → ℕ) := Finset.filter (fun A : Profile G => edgeMultiset A = m) Finset.univ

@[simp] theorem mem_classOf {m : Fin N × Fin N → ℕ} {σ : Profile G} :
    σ ∈ classOf G m ↔ edgeMultiset σ = m := by simp [classOf]

def classes := Finset.image (fun A : Profile G => edgeMultiset A) Finset.univ

theorem sum_classes (f : Profile G → ℝ) :
    ∑ m ∈ classes G, ∑ σ ∈ classOf G m, f σ = ∑ σ, f σ :=
  Finset.sum_fiberwise_of_maps_to (fun _ h => Finset.mem_image_of_mem edgeMultiset h) f

def classMass (m : Fin N × Fin N → ℕ) := Finset.sum (classOf G m) (familyProb G W)
def classAvg (m : Fin N × Fin N → ℕ) (d : Fin N × Fin N → ℝ) :=
  fun i => (∑ A ∈ classOf G m, totalData d A i) / (classOf G m).card

theorem classMass_nonneg (hW : ∀ u v, G u v → 0 < W u v) (m : Fin N × Fin N → ℕ) :
    0 ≤ classMass G W m := Finset.sum_nonneg fun σ _ => familyProb_nonneg G W hW σ

theorem sum_classMass (hZ : ∀ r, 0 < partition G W r) :
    ∑ m ∈ classes G, classMass G W m = 1 :=
  (sum_classes G (familyProb G W)).trans (sum_familyProb G W hZ)

theorem classMass_eq (σ : Profile G) :
    classMass G W (edgeMultiset σ) =
      (classOf G (edgeMultiset σ)).card * familyProb G W σ := by
  unfold classMass
  rw [Finset.sum_congr rfl (fun τ hτ =>
    familyProb_eq_of_edgeMultiset_eq G W ((mem_classOf G).mp hτ)), Finset.sum_const, nsmul_eq_mul]

/-- Proposition 1, grouped by the fibers of the multiset map. -/
theorem F_vec_eq_sum_classMass (hZ : ∀ r, 0 < partition G W r)
    (d : Fin N × Fin N → ℝ) (r : Fin N) :
    mean G W d r = ∑ m ∈ classes G, classMass G W m * classAvg G m d r := by
  rw [F_vec_eq_sum_familyProb G W hZ, ← sum_classes G]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hm
  have hc : (↑(classOf G (edgeMultiset σ)).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨σ, (mem_classOf G).mpr rfl⟩).ne'
  rw [classMass_eq, classAvg, mul_comm _ (familyProb G W σ), mul_assoc,
    mul_div_cancel₀ _ hc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ hτ => congrArg (· * totalData d τ r)
    (familyProb_eq_of_edgeMultiset_eq G W ((mem_classOf G).mp hτ))

end

noncomputable section
variable {N : ℕ} {G : Fin N → Fin N → Prop}
def swapFamily (A B : Profile G) := fun i => Function.update A i (B i)
def incidence {r : Fin N} (t : Row G r) := fun a => if t.usesEdge a then (1 : ℕ) else 0

theorem edgeMultiset_update (σ : Profile G) (s : Fin N) (T : Row G s)
    (e : Fin N × Fin N) :
    edgeMultiset (Function.update σ s T) e + incidence (σ s) e =
      edgeMultiset σ e + incidence T e := by
  have splitRoot (τ : Profile G) :
      edgeMultiset τ e = incidence (τ s) e +
        ∑ i ∈ Finset.univ.erase s, incidence (τ i) e := by
    rw [Finset.add_sum_erase _ (fun i => incidence (τ i) e) (Finset.mem_univ s),
      edgeMultiset, Exchange.frequencies, Finset.card_filter]
    rfl
  have he : (∑ i ∈ Finset.univ.erase s, incidence (Function.update σ s T i) e) =
      ∑ i ∈ Finset.univ.erase s, incidence (σ i) e :=
    Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [splitRoot, splitRoot σ, he, Function.update_self]
  omega

theorem edgeMultiset_swapFamily_ne {σ τ : Profile G} {s : Fin N} (hs : σ s ≠ τ s) :
    edgeMultiset (swapFamily σ τ s) ≠ edgeMultiset σ := by
  intro h
  apply hs
  apply Row.ext
  funext v
  by_cases hv : v = s
  · subst v
    rw [(σ s).root_fixed, (τ s).root_fixed]
  have he := edgeMultiset_update σ s (τ s) (v, (τ s).parent v)
  rw [← show swapFamily σ τ s = Function.update σ s (τ s) from rfl, h] at he
  simpa [incidence, Row.usesEdge, hv] using Nat.add_left_cancel he

variable (G) [DecidableRel G]

/-- Both endpoints are family multisets different from the original multiset. -/
theorem exists_swap_midpoint (m : Fin N × Fin N → ℕ) (h : 2 ≤ (classOf G m).card) :
    ∃ α β : Profile G, edgeMultiset α ≠ m ∧ edgeMultiset β ≠ m ∧
      ∀ e, edgeMultiset α e + edgeMultiset β e = m e + m e := by
  obtain ⟨σ, hσ, τ, hτ, hne⟩ := Finset.one_lt_card.mp h
  rw [mem_classOf] at hσ hτ
  obtain ⟨s, hs⟩ : ∃ s, σ s ≠ τ s := by
    exact not_forall.mp fun he => hne (funext he)
  refine ⟨swapFamily σ τ s, swapFamily τ σ s,
    fun he => edgeMultiset_swapFamily_ne hs (he.trans hσ.symm),
    fun he => edgeMultiset_swapFamily_ne hs.symm (he.trans hτ.symm), ?_⟩
  intro e
  have ha := edgeMultiset_update σ s (τ s) e
  have hb := edgeMultiset_update τ s (σ s) e
  rw [hσ] at ha
  rw [hτ] at hb
  unfold swapFamily
  omega

def realMultiset (m : Fin N × Fin N → ℕ) := fun a => (m a : ℝ)

/-- Proposition 2 in the convex-geometric sense. -/
theorem not_mem_extremePoints_of_class_card_ge_two (m : Fin N × Fin N → ℕ)
    (h : 2 ≤ (classOf G m).card) :
    realMultiset m ∉ (convexHull ℝ
      (Set.range fun σ : Profile G => realMultiset (edgeMultiset σ))).extremePoints ℝ := by
  obtain ⟨α, β, ha, _, he⟩ := exists_swap_midpoint G m h
  intro hv
  have hm : realMultiset m ∈ openSegment ℝ (realMultiset (edgeMultiset α))
      (realMultiset (edgeMultiset β)) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext e
    have hc : (edgeMultiset α e : ℝ) + edgeMultiset β e = (m e : ℝ) + m e := by
      exact_mod_cast he e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, realMultiset]
    linarith
  have heq := hv.2 (subset_convexHull ℝ _ ⟨α, rfl⟩) (subset_convexHull ℝ _ ⟨β, rfl⟩) hm
  exact ha (funext fun e => Nat.cast_injective (R := ℝ) (congrFun heq e))

def score (w : Fin N × Fin N → ℝ) (m : Fin N × Fin N → ℕ) := ∑ a, w a * (m a : ℝ)

/-- Proposition 2 in the strict supporting-functional formulation. -/
theorem not_isVertex_of_class_card_ge_two (m : Fin N × Fin N → ℕ)
    (h : 2 ≤ (classOf G m).card) :
    ¬ ∃ ℓ : Fin N × Fin N → ℝ, ∀ σ : Profile G,
      edgeMultiset σ ≠ m → score ℓ (edgeMultiset σ) < score ℓ m := by
  obtain ⟨α, β, ha, hb, he⟩ := exists_swap_midpoint G m h
  rintro ⟨ℓ, hℓ⟩
  have heq : score ℓ (edgeMultiset α) + score ℓ (edgeMultiset β) = score ℓ m + score ℓ m := by
    unfold score
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [← mul_add, ← mul_add, ← Nat.cast_add, ← Nat.cast_add, he]
  exact (add_lt_add (hℓ α ha) (hℓ β hb)).ne heq

theorem unique_of_exposed_class (σ : Profile G) (ℓ : Fin N × Fin N → ℝ)
    (h : ∀ τ : Profile G, edgeMultiset τ ≠ edgeMultiset σ →
      score ℓ (edgeMultiset τ) < score ℓ (edgeMultiset σ)) : Identifiable G σ := by
  intro τ he
  by_contra hne
  exact not_isVertex_of_class_card_ge_two G _ (Finset.one_lt_card.mpr
    ⟨τ, (mem_classOf G).mpr he, σ, (mem_classOf G).mpr rfl, hne⟩) ⟨ℓ, h⟩

end

noncomputable section

variable {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]
    (ℓ d : Fin N × Fin N → ℝ)

def faceFamilies := Finset.filter (fun A : Profile G =>
  ∀ B : Profile G, score ℓ (edgeMultiset B) ≤ score ℓ (edgeMultiset A)) Finset.univ

@[simp] theorem mem_faceFamilies {σ : Profile G} : σ ∈ faceFamilies G ℓ ↔
    ∀ τ : Profile G, score ℓ (edgeMultiset τ) ≤ score ℓ (edgeMultiset σ) := by
  simp [faceFamilies]

omit [DecidableRel G] in
theorem familyWeight_exp (t : ℝ) (σ : Profile G) :
    familyWeight G (fun a b => Real.exp (t * ℓ (a,b))) σ =
      Real.exp (t * score ℓ (edgeMultiset σ)) := by
  rw [score, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro e _
  rw [← Real.exp_nat_mul, mul_comm (edgeMultiset σ e : ℝ), mul_assoc]

private theorem tendsto_weighted_sum {α : Profile G} (ha : α ∈ faceFamilies G ℓ)
    (f : Profile G → ℝ) :
    Tendsto (fun t : ℝ => ∑ σ : Profile G,
      Real.exp (t * (score ℓ (edgeMultiset σ) - score ℓ (edgeMultiset α))) * f σ)
      atTop (nhds (∑ σ ∈ faceFamilies G ℓ, f σ)) := by
  have hm := (mem_faceFamilies G ℓ).mp ha
  rw [faceFamilies, Finset.sum_filter]
  refine tendsto_finsetSum _ fun σ _ => ?_
  split
  · rename_i h
    simpa only [le_antisymm (hm σ) (h α), sub_self, mul_zero, Real.exp_zero, one_mul]
      using (show Tendsto (fun _ : ℝ => f σ) atTop (nhds (f σ)) from tendsto_const_nhds)
  · rename_i h
    have hlt : score ℓ (edgeMultiset σ) - score ℓ (edgeMultiset α) < 0 :=
      sub_neg.mpr (lt_of_not_ge fun hge => h fun τ => (hm τ).trans hge)
    simpa only [Function.comp_def, id_eq, zero_mul] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hlt)).mul_const (f σ)

/-- Proposition 3. Subtraction of the maximum makes every summand bounded. -/
theorem tendsto_F_vec_faceAverage (hG : Nonempty (Profile G)) :
    Tendsto (fun t : ℝ => mean G (fun a b => Real.exp (t * ℓ (a,b))) d)
      atTop (nhds (fun r => (∑ σ ∈ faceFamilies G ℓ, totalData d σ r) /
        (faceFamilies G ℓ).card)) := by
  obtain ⟨α, _, hα⟩ := Finset.exists_max_image Finset.univ
    (fun σ : Profile G => score ℓ (edgeMultiset σ)) Finset.univ_nonempty
  have ha := (mem_faceFamilies G ℓ).mpr fun τ => hα τ (Finset.mem_univ _)
  have hc : (↑(faceFamilies G ℓ).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨α, ha⟩).ne'
  have hden := tendsto_weighted_sum G ℓ ha (fun _ => 1)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hden
  apply tendsto_pi_nhds.mpr
  intro r
  have hnum := tendsto_weighted_sum G ℓ ha (fun σ => totalData d σ r)
  refine (hnum.div hden hc).congr' (Eventually.of_forall fun t => ?_)
  let W (a b : Fin N) := Real.exp (t * ℓ (a,b))
  have hZ := treeSum_pos G W (fun _ _ _ => Real.exp_pos _) hG
  dsimp only [Pi.div_apply]
  rw [F_vec_eq_sum_familyProb G _ hZ]
  simp only [mul_sub, Real.exp_sub, W, familyWeight_exp, div_mul_eq_mul_div, ← Finset.sum_div,
    familyProb, ← sum_familyWeight]
  exact div_div_div_cancel_right₀ (Real.exp_pos _).ne' _ _

/-- A face containing only one multiset contains only one family. -/
theorem face_singleton_of_one_class {σ : Profile G} (hσ : σ ∈ faceFamilies G ℓ)
    (h : ∀ τ ∈ faceFamilies G ℓ, edgeMultiset τ = edgeMultiset σ) :
    faceFamilies G ℓ = {σ} ∧ Identifiable G σ := by
  have hu : Identifiable G σ := by
    apply unique_of_exposed_class G σ ℓ
    intro τ hne
    exact lt_of_not_ge fun hge => hne (h τ ((mem_faceFamilies G ℓ).mpr fun β =>
      ((mem_faceFamilies G ℓ).mp hσ β).trans hge))
  exact ⟨Finset.eq_singleton_iff_unique_mem.mpr ⟨hσ, fun τ ht => hu τ (h τ ht)⟩, hu⟩

theorem tendsto_F_vec_singleton {σ : Profile G} (h : faceFamilies G ℓ = {σ}) :
    Identifiable G σ ∧
    Tendsto (fun t : ℝ => mean G (fun a b => Real.exp (t * ℓ (a,b))) d)
      atTop (nhds (totalData d σ)) := by
  have hs : σ ∈ faceFamilies G ℓ := by simp [h]
  refine ⟨(face_singleton_of_one_class G ℓ hs ?_).2, ?_⟩
  · simp [h]
  · simpa [h] using tendsto_F_vec_faceAverage G ℓ d ⟨σ⟩

/-- When the exposed face meets just one class, its limit belongs to the
uncentered hull of the unique-family scores. -/
theorem faceAverage_mem_convexHull_of_one_class {σ : Profile G}
    (hs : σ ∈ faceFamilies G ℓ)
    (h : ∀ τ ∈ faceFamilies G ℓ, edgeMultiset τ = edgeMultiset σ) :
    (fun r => (∑ τ ∈ faceFamilies G ℓ, totalData d τ r) / (faceFamilies G ℓ).card) ∈
      convexHull ℝ (totalData d '' {τ : Profile G | Identifiable G τ}) := by
  obtain ⟨he, hu⟩ := face_singleton_of_one_class G ℓ hs h
  exact subset_convexHull ℝ _ ⟨σ, hu, by simp [he]⟩

end

noncomputable section
variable {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]
def ClassBound (W : Fin N → Fin N → ℝ) (d : Fin N × Fin N → ℝ) :=
  ∃ θ, UniqueWeights G θ ∧ ∀ r s, mean G W d r - mean G W d s =
    ∑ A, θ A * (totalData d A r - totalData d A s)
variable (d : Fin N × Fin N → ℝ)

/-- Theorem 4. Each occupied class may have its own additive constant.
The rates are only constrained on edges. -/
theorem conjectureC_of_classwise_mod_const (hG : Nonempty (Profile G))
    (h : ∀ m ∈ classes G, ∃ (θ : Profile G → ℝ) (c : ℝ),
      UniqueWeights G θ ∧ ∀ r, classAvg G m d r = (∑ σ, θ σ * totalData d σ r) + c)
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, G u v → 0 < W u v) : ClassBound G W d := by
  choose! θ c hθ havg using h
  have hZ := treeSum_pos G W hW hG
  let p := classMass G W
  let w (σ : Profile G) := ∑ m ∈ classes G, p m * θ m σ
  have mix (f : Profile G → ℝ) :
      ∑ σ, w σ * f σ = ∑ m ∈ classes G, p m * ∑ σ, θ m σ * f σ := by
    simp only [w, Finset.sum_mul, mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hu : UniqueWeights G w := by
    refine ⟨fun σ => Finset.sum_nonneg fun m hm =>
      mul_nonneg (classMass_nonneg G W hW m) ((hθ m hm).1 σ), ?_, ?_⟩
    · intro σ hn
      exact Finset.sum_eq_zero fun m hm => by rw [(hθ m hm).2.1 σ hn, mul_zero]
    · have ht := mix (fun _ => 1)
      simp only [mul_one] at ht
      rw [ht, ← sum_classMass G W hZ]
      exact Finset.sum_congr rfl fun m hm => by rw [(hθ m hm).2.2, mul_one]
  have hf (r : Fin N) : mean G W d r =
      (∑ σ, w σ * totalData d σ r) + ∑ m ∈ classes G, p m * c m := by
    rw [F_vec_eq_sum_classMass G W hZ, mix, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m hm => by rw [havg m hm r, mul_add]
  refine ⟨w, hu, fun r s => ?_⟩
  rw [hf, hf, add_sub_add_right_eq_sub]
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- The uncentered class-hull criterion. -/
theorem conjectureC_of_classwise (hG : Nonempty (Profile G))
    (h : ∀ m ∈ classes G, ∃ θ, UniqueWeights G θ ∧
      ∀ r, classAvg G m d r = ∑ σ, θ σ * totalData d σ r)
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, G u v → 0 < W u v) : ClassBound G W d := by
  refine conjectureC_of_classwise_mod_const G d hG (fun m hm => ?_) W hW
  obtain ⟨θ, hu, he⟩ := h m hm
  exact ⟨θ, 0, hu, fun r => by rw [he, add_zero]⟩

/-- Corollary 5. If all families are unique the Gibbs distribution itself suffices. -/
theorem conjectureC_of_all_unique (hG : Nonempty (Profile G))
    (h : ∀ σ, Identifiable G σ)
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, G u v → 0 < W u v) : ClassBound G W d := by
  have hZ := treeSum_pos G W hW hG
  refine ⟨familyProb G W,
    ⟨familyProb_nonneg G W hW, fun σ hn => (hn (h σ)).elim, sum_familyProb G W hZ⟩, fun r s => ?_⟩
  simp only [F_vec_eq_sum_familyProb G W hZ, mul_sub, Finset.sum_sub_distrib]

end

end FormalChemResearch.FancherHorowitz.FiniteGraph.Gibbs
