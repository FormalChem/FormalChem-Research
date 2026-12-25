module

public import FormalChemResearch.CoupledCluster.SD.GenericPoint
public import FormalChemResearch.CoupledCluster.SD.Shift

@[expose] public section


noncomputable section
open MvPolynomial

namespace FormalChemResearch.CCSD

variable {ι E F : Type} [Field E] [Field F] [Algebra E F]

theorem linear_extend {W : Type} [AddCommGroup W] [Module E W] {y : ι → W} (hy : LinearIndependent E y) (w : ι → F) :
    ∃ f : W →ₗ[E] F, ∀ i, f (y i) = w i := by
  obtain ⟨f,hf⟩ := ((Finsupp.linearCombination E w).comp hy.repr).exists_extend
  refine ⟨f, fun i => ?_⟩
  let u : Submodule.span E (Set.range y) := ⟨y i, Submodule.subset_span (Set.mem_range_self i)⟩
  change (f.comp (Submodule.span E (Set.range y)).subtype) u = _
  rw [hf, LinearMap.comp_apply, hy.repr_eq_single i u rfl, Finsupp.linearCombination_single,
    one_smul]

theorem trdeg_linear_bound [Fintype ι] (y : ι → F)
    (hg : IntermediateField.adjoin E (Set.range y) = ⊤)
    (V : Submodule F (ι → F)) (hy : ∀ f : F →ₗ[E] F, f ∘ y ∈ V) :
    Algebra.trdeg E F ≤ (Module.finrank F V : Cardinal) ∧
    (Algebra.trdeg E F = (Module.finrank F V : Cardinal) →
      ∀ P : MvPolynomial ι E, aeval y P = 0 → ∀ z ∈ V, aeval z P = 0) := by
  classical
  obtain ⟨κ, a, ha, he, hi⟩ := exists_linearIndependent' E y
  let := Fintype.ofInjective a ha
  let u : V →ₗ[F] (κ → F) := LinearMap.pi fun i => (LinearMap.proj (a i)).comp V.subtype
  have hu : Function.Surjective u := by
    intro w
    obtain ⟨f,hf⟩ := linear_extend hi w
    exact ⟨⟨f ∘ y, hy f⟩, funext hf⟩
  have hc := LinearMap.finrank_le_finrank_of_surjective hu
  rw [Module.finrank_pi] at hc
  have hrep (i : ι) : ∃ c : κ → E, ∑ t, c t • (y ∘ a) t = y i := by
    rw [← Submodule.mem_span_range_iff_exists_fun, he]
    exact Submodule.subset_span (Set.mem_range_self i)
  choose c hr using hrep
  have hgen : IntermediateField.adjoin E (Set.range (y ∘ a)) = ⊤ := by
    apply top_unique
    rw [← hg]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    rw [← hr]
    apply IntermediateField.sum_mem
    intro t _
    exact Subalgebra.smul_mem (IntermediateField.adjoin E (Set.range (y ∘ a))).toSubalgebra
      (IntermediateField.subset_adjoin _ _ (Set.mem_range_self t)) _
  have ht := trdeg_of_generates _ hgen
  refine ⟨ht.trans (by exact_mod_cast hc), ?_⟩
  intro heq P hP z hz
  rw [heq] at ht
  have hec : Fintype.card κ = Module.finrank F V := le_antisymm hc (by exact_mod_cast ht)
  have hinj : Function.Injective u :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_pi, hec])).mpr hu
  have := algebraic_of_generates _ hgen
  have hAlg := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite E (y ∘ a)
    (by rw [Cardinal.mk_fintype, hec, heq])).1
  let p : ι → MvPolynomial κ E := fun i => ∑ t, C (c i t) * X t
  have hp : (aeval (R := E) (y ∘ a)).comp (aeval p) = aeval y := by
    ext i
    simp only [AlgHom.comp_apply, aeval_X, p, map_sum, map_mul, aeval_C]
    simpa only [Algebra.smul_def] using hr i
  have hzero : aeval p P = 0 := hAlg (by rw [← AlgHom.comp_apply, hp, hP, map_zero])
  obtain ⟨f,hf⟩ := linear_extend hi (z ∘ a)
  have hzf : f ∘ y = z := congrArg Subtype.val (hinj
    (show u ⟨f ∘ y, hy f⟩ = u ⟨z,hz⟩ from funext hf))
  have hpz : (aeval (R := E) (z ∘ a)).comp (aeval p) = aeval z := by
    ext i
    simp only [AlgHom.comp_apply, aeval_X, p, map_sum, map_mul, aeval_C]
    have e := congrArg f (hr i)
    rw [map_sum] at e
    simp only [map_smul, hf] at e
    simp only [Algebra.smul_def] at e
    exact e.trans (congrFun hzf i)
  rw [← hpz, AlgHom.comp_apply, hzero, map_zero]

variable {d v : ℕ}

def singleMatrix (s : Exc d v 1 → F) : Matrix (Occ d 1) (Occ v 1) F :=
  Matrix.of (Function.curry s)

def multiplySingle (s : Exc d v 1 → F) : (Exc d v 2 → F) →ₗ[F] (Exc d v 3 → F) where
  toFun := wedge (p := 1) rfl s
  map_add' y z := by
    funext i
    simp only [wedge, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp [mul_add]
  map_smul' c y := by
    funext i
    simp only [wedge, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    split <;> ring

variable {K : Type} [Field K] [Algebra K F] [CharZero K]

def centeredValue (x : Var d v → F) := Function.comp (aeval (R := K) x) (centered K (d := d) (v := v))

theorem trdeg_ccsd {x : Var d v → F}
    (hx : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hp : ∀ p ∈ ccsdIdeal K d v, aeval x p = 0) :
    let s := x ∘ Sum.inl
    let r := (singleMatrix s).rank
    let V := LinearMap.ker (multiplySingle s)
    let L := IntermediateField.adjoin K (Set.range s)
    Algebra.trdeg K L ≤ ((r*v + (d-r)*r : ℕ) : Cardinal) ∧
    Algebra.trdeg L F ≤ (Module.finrank F V : Cardinal) ∧
    (Algebra.trdeg L F = (Module.finrank F V : Cardinal) →
      ∀ P : MvPolynomial (Exc d v 2) L, aeval (centeredValue (K := K) x) P = 0 →
        ∀ z ∈ V, aeval z P = 0) := by
  intro s r V L
  have hr := trdeg_matrix K (singleMatrix s)
  simp only [Occ, Fintype.card_finset_len, Fintype.card_fin, Nat.choose_one_right] at hr
  refine ⟨hr, ?_⟩
  let y := centeredValue (K := K) x
  have hS (a : Exc d v 1) : s a ∈ L :=
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)
  have hgen : IntermediateField.adjoin L (Set.range y) = ⊤ := by
    let M := IntermediateField.adjoin L (Set.range y)
    have hs (a : Exc d v 1) : x (Sum.inl a) ∈ M := M.algebraMap_mem ⟨s a,hS a⟩
    have he : IntermediateField.adjoin K (Set.range x) ≤ M.restrictScalars K := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨a,rfl⟩
      change x a ∈ M
      cases a with
      | inl a => exact hs a
      | inr b =>
        have hy : y b ∈ M := IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)
        have hY : y b = algebraMap K F (3 : K)⁻¹ *
            (algebraMap K F (2 : K)⁻¹ * wedge rfl s s b) - x (.inr b) := by
          simp only [y, centeredValue, Function.comp_apply, centered, dividedSquare, map_sub,
            map_mul, aeval_C, D, aeval_X]
          rw [← AlgHom.coe_toRingHom, map_wedge]
          simp [Function.comp_def, S, s]
        rw [← sub_sub_cancel (algebraMap K F (3 : K)⁻¹ *
          (algebraMap K F (2 : K)⁻¹ * wedge rfl s s b)) (x (.inr b)), ← hY]
        apply M.sub_mem _ hy
        apply M.mul_mem ((M.restrictScalars K).algebraMap_mem _)
        apply M.mul_mem ((M.restrictScalars K).algebraMap_mem _)
        apply M.sum_mem
        intro a _
        split
        · exact M.mul_mem (M.toSubalgebra.pow_mem (M.neg_mem M.one_mem) _) (M.mul_mem (hs _) (hs _))
        · exact M.zero_mem
    rw [hx] at he
    exact top_unique (fun a _ => he (show a ∈ (⊤ : IntermediateField K F) from trivial))
  apply trdeg_linear_bound y hgen
  intro f
  rw [LinearMap.mem_ker]
  funext z
  have h3 : wedge rfl s y z = 0 := by
    have hd := Finset.card_le_univ z.1.val
    have hv := Finset.card_le_univ z.2.val
    rw [z.1.property, Fintype.card_fin] at hd
    rw [z.2.property, Fintype.card_fin] at hv
    let i : EqIndex d v := ⟨⟨3, Finset.mem_Icc.mpr ⟨le_rfl, le_min hd hv⟩⟩, z⟩
    have h := hp _ (Ideal.subset_span (Set.mem_range_self i))
    change aeval x (C ((-1 : K)^phase z) * exterior K d v 3 z) = 0 at h
    rw [map_mul, aeval_C, map_pow, map_neg, map_one, exterior_three,
      mul_eq_zero, or_iff_right (pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))),
      ← AlgHom.coe_toRingHom, map_wedge] at h
    simpa [Function.comp_def, S, y, centeredValue, s] using h
  change wedge rfl s (f ∘ y) z = 0
  rw [← map_zero f, ← h3]
  unfold wedge
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  split
  ·
    have he (t : F) (ht : t ∈ L) (u : F) : f (t*u) = t * f u := f.map_smul (⟨t,ht⟩ : L) u
    rw [he _ (L.toSubalgebra.pow_mem (L.neg_mem L.one_mem) _), he _ (hS a)]
    rfl
  · exact (map_zero f).symm

end FormalChemResearch.CCSD
