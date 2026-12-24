import Conjectures.CoupledCluster.Stage13CCdegProof
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.Nilpotent.Exp

set_option autoImplicit false
set_option relaxedAutoImplicit false

open W4_CoupledCluster.CCResolventDegree W4_CoupledCluster.CCGlobalCIAndExcess
open W4_CoupledCluster.CCGeneralCCDBreakdown W4_CoupledCluster.CCGeneralClassificationComplete
open W4_CoupledCluster.CCZ412KrullTools W4_CoupledCluster.Stage13CCdegProof
open W4_CoupledCluster.CCZ412CoordBridge (krullDim krullDim_zeroLocus_lower krullDim_le_ambient)
open MvPolynomial

namespace W4_CoupledCluster.Stage13TruncationBridge
noncomputable section

/-! The excitation space retains ranks zero, two and four. Higher even
ranks cannot occur when either orbital block has fewer than six elements.
The coordinates of rank four use the signed bisections of Stage 10. -/

variable {d v m s : ℕ}

abbrev Amplitudes (d v : ℕ) := Fin (d.choose 2 * v.choose 2) → ℂ
abbrev State (d v : ℕ) := ℂ × Amplitudes d v × (Fin (ccdQuads d v) → ℂ)

def quadIndex (d v : ℕ) : Fin (ccdQuads d v) ≃ QuadExc d v :=
  (Fintype.equivFinOfCardEq (card_quadExc d v)).symm

def family (d v : ℕ) (j : Fin (ccdQuads d v)) : Poly (ccdVars d v) :=
  ccdPoly d v (quadIndex d v j)

theorem family_four (v : ℕ) : family 4 v = ccdFamily v := rfl

theorem family_quadratic (j : Fin (ccdQuads d v)) : (family d v j).IsHomogeneous 2 :=
  (ccdQuad_isHomogeneous_two ℂ d v _).rename_isHomogeneous

private theorem signed_sum {A : Type} [AddCommGroup A] (q : QuadExc d v)
    (f : DoubleExc d v → DoubleExc d v → A) :
    quadSum q f = ∑ a : Fin 3, ∑ b : Fin 3,
      let term := fun c : Bool =>
        let e := quadFactors (q.1.val.orderEmbOfFin q.1.property)
          (q.2.val.orderEmbOfFin q.2.property) a b c
        f e.1 e.2
      if decide (a = 1) ^^ decide (b = 1) then -(term false + term true)
      else term false + term true := by
  simp only [Fin.sum_univ_three]
  rfl

private theorem map_signed_sum {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (g : A →+ B) (q : QuadExc d v) (f : DoubleExc d v → DoubleExc d v → A) :
    g (quadSum q f) = quadSum q (fun i k => g (f i k)) := by
  simp only [signed_sum, map_sum, apply_ite g, map_add, map_neg]

/-- Each unordered splitting contributes both orders of the two excitations. -/
def doublesProduct (t u : Amplitudes d v) (j : Fin (ccdQuads d v)) : ℂ :=
  let e := excIndexEquiv d v
  quadSum (quadIndex d v j) fun i k => t (e i) * u (e k) + t (e k) * u (e i)

theorem doublesProduct_comm (t u : Amplitudes d v) :
    doublesProduct t u = doublesProduct u t := by
  funext j
  dsimp only [doublesProduct]
  congr 1
  funext i k
  ring

theorem doublesProduct_add (t u w : Amplitudes d v) :
    doublesProduct t (u + w) = doublesProduct t u + doublesProduct t w := by
  funext j
  simp only [doublesProduct, signed_sum, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split <;> ring

theorem doublesProduct_smul (t u : Amplitudes d v) (c : ℂ) :
    doublesProduct t (c • u) = c • doublesProduct t u := by
  funext j
  simp only [doublesProduct, signed_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split <;> ring

theorem doublesProduct_self (t : Amplitudes d v) (j : Fin (ccdQuads d v)) :
    doublesProduct t t j = 2 * eval t (family d v j) := by
  change doublesProduct t t j =
    2 * eval (σ := Fin (d.choose 2 * v.choose 2)) t (ccdPoly d v (quadIndex d v j))
  rw [ccdPoly, eval_rename, ccdQuad_eq_quadSum]
  let g := (AddMonoidHom.mulLeft (2 : ℂ)).comp (eval (t ∘ excIndexEquiv d v)).toAddMonoidHom
  change _ = g _
  rw [map_signed_sum]
  dsimp only [doublesProduct]
  congr 1
  funext i k
  simp [g]
  ring

/-- Raising operator on the retained determinant sectors. -/
def T₂ (t : Amplitudes d v) : Module.End ℂ (State d v) where
  toFun x := (0, x.1 • t, doublesProduct t x.2.1)
  map_add' x y := by simp [add_smul, doublesProduct_add]
  map_smul' c x := by simp [doublesProduct_smul, smul_smul]

theorem T₂_cubed (t : Amplitudes d v) : T₂ t ^ 3 = 0 := by
  have hz : doublesProduct t 0 = 0 := by simpa using doublesProduct_smul t t 0
  apply LinearMap.ext
  intro x
  simp [pow_succ, T₂, hz]

def reference (d v : ℕ) : State d v := (1, 0, 0)

/-- The exponential on the rank ≤ 4 quotient, evaluated at the reference. -/
def psi (t : Amplitudes d v) : State d v :=
  (1 + T₂ t + (2 : ℂ)⁻¹ • (T₂ t ^ 2) : Module.End ℂ (State d v)) (reference d v)

theorem psi_eq_exp (t : Amplitudes d v) :
    psi t = IsNilpotent.exp (T₂ t) (reference d v) := by
  rw [IsNilpotent.exp_eq_sum (T₂_cubed t)]
  norm_num [psi, Finset.sum_range_succ, Nat.factorial]
  rw [← Rat.cast_smul_eq_qsmul ℂ]
  norm_num

theorem psi_coordinates (t : Amplitudes d v) :
    psi t = (1, t, fun j => eval t (family d v j)) := by
  have hz : doublesProduct t 0 = 0 := by simpa using doublesProduct_smul t t 0
  simp [psi, reference, pow_two, T₂, hz]
  funext j
  simp [doublesProduct_self]

theorem psi_linear (h : d < 4 ∨ v < 4) (t : Amplitudes d v) :
    psi t = (1, t, 0) := by
  have hq : ccdQuads d v = 0 := by
    rcases h with h | h <;> simp [ccdQuads, Nat.choose_eq_zero_of_lt h]
  rw [psi_coordinates]
  congr 2
  funext j
  exact (Nat.not_lt_zero j.val (hq ▸ j.isLt)).elim

theorem small_systems :
    (∀ t : Amplitudes 2 2, psi t = (1, t, 0)) ∧
    (∀ t : Amplitudes 2 3, psi t = (1, t, 0)) ∧
    (∀ t : Amplitudes 3 3, psi t = (1, t, 0)) :=
  ⟨psi_linear (.inl (by decide)), psi_linear (.inl (by decide)), psi_linear (.inl (by decide))⟩

theorem family_locus (d v : ℕ) :
    zeroLocus ℂ (Ideal.span (Set.range (family d v))) = ccdZeroLocus d v := by
  rw [ccdZeroLocus_eq_zeroLocus]
  have hr : Set.range (family d v) = Set.range (ccdPoly d v) :=
    (quadIndex d v).surjective.range_comp (ccdPoly d v)
  rw [hr]
  rfl

theorem psi_zero_locus (d v : ℕ) :
    {t : Amplitudes d v | (psi t).2.2 = 0} = ccdZeroLocus d v := by
  rw [← family_locus, zeroLocus_span]
  ext t
  exact (_root_.funext_iff.trans (by simp [psi_coordinates, aeval_eq_eval]; rfl))

theorem psi_classification (hd : 4 ≤ d) (hv : d ≤ v) :
    krullDim (ccdVars d v) {t : Amplitudes d v | (psi t).2.2 = 0} =
      ccdVars d v - ccdQuads d v ↔ (d, v) ∈ ciPairsOrdered := by
  unfold ccdVars
  rw [psi_zero_locus]
  exact ccd_complete_intersection_iff_in_six d v hd hv

/-- In homogeneous coordinates the source is [z₀ : x], the image is
[z₀² : z₀x : Q(x)]. This proves the graph equations on the reference chart
in both directions, independently of saturation at infinity. -/
theorem psi_graph_iff (t : Amplitudes d v) (y : Fin (ccdQuads d v) → ℂ) :
    Sum.elim (Fin.cons 1 t) y ∈ zeroLocus ℂ (graphIdeal (family d v)) ↔
      (psi t).2.2 = y := by
  rw [psi_coordinates]
  suffices ∀ (m s : ℕ) (P : Fin s → Poly m) (x : Fin m → ℂ) (w : Fin s → ℂ),
      Sum.elim (Fin.cons 1 x) w ∈ zeroLocus ℂ (graphIdeal P) ↔
        (fun j => eval x (P j)) = w from this _ _ (family d v) t y
  intro m s P x w
  rw [graphIdeal, quadricIdeal, zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_range, aeval_eq_eval, map_sub, map_mul,
    eval_X, eval_rename, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, one_mul,
    liftQuadrics, sub_eq_zero, _root_.funext_iff]
  have h : ((Sum.elim (Fin.cons 1 x) w ∘ Sum.inl) ∘ Fin.succ) = x := by
    funext i
    simp
  rw [h]

theorem psi_image_chart (t : Amplitudes d v) :
    imageChart (m := ccdVars d v) (Fin.cons 1 t)
      (fun j => eval (Fin.cons 1 t) (liftQuadrics (family d v) j)) =
      Sum.elim (psi t).2.1 (psi t).2.2 := by
  rw [psi_coordinates]
  suffices ∀ (m s : ℕ) (P : Fin s → Poly m) (x : Fin m → ℂ),
      imageChart (m := m) (Fin.cons 1 x) (fun j => eval (Fin.cons 1 x) (liftQuadrics P j)) =
        Sum.elim x (fun j => eval x (P j)) from this _ _ (family d v) t
  intro m s P x
  have h : (Fin.cons (α := fun _ => ℂ) 1 x ∘ Fin.succ) = x := by funext i; simp
  funext i
  cases i <;> simp [imageChart, liftQuadrics, eval_rename, h]

/-- No algebraic extension is needed to recover the amplitude parameters. -/
theorem psi_field_degree (d v : ℕ) :
    Module.finrank (IntermediateField.adjoin ℂ (Set.range (imageChart
      (genericPoint ℂ (ccdVars d v)) (genericValues (liftQuadrics (family d v))))))
      (ChartField ℂ (ccdVars d v)) = 1 := map_degree_one _

section Regularity

private theorem mem_coeff_extension {A σ : Type} [CommRing A] (I : Ideal A)
    (p : MvPolynomial σ A) : p ∈ I.map C ↔ ∀ k, p.coeff k ∈ I := by
  constructor
  · intro hp k
    have h : I.map C ≤ RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk I) (σ := σ)) := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker, map_C, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have e := congrArg (fun p : MvPolynomial σ (A ⧸ I) => p.coeff k) (RingHom.mem_ker.mp (h hp))
    rw [coeff_map] at e
    exact Ideal.Quotient.eq_zero_iff_mem.mp e
  · intro h
    rw [p.as_sum]
    apply Ideal.sum_mem
    intro k _
    simpa only [C_mul_monomial, mul_one] using
      Ideal.mul_mem_right (monomial k (1 : A)) _ (Ideal.mem_map_of_mem C (h k))

/-- Adding the graph variables preserves each regularity test, coefficient by coefficient. -/
private theorem extend_regular (I : Ideal (Poly (m+1))) (q : Poly (m+1))
    (hr : ∀ p, p * q ∈ I → p ∈ I) (f : GraphRing m s)
    (hf : f * rename Sum.inl q ∈ I.map (rename Sum.inl)) :
    f ∈ I.map (rename Sum.inl) := by
  let e := ((renameEquiv ℂ (Equiv.sumComm (Fin (m+1)) (Fin s))).trans
    (sumAlgEquiv ℂ (Fin s) (Fin (m+1)))).toRingEquiv
  let r : Poly (m+1) →+* GraphRing m s := (rename Sum.inl).toRingHom
  have ec : e.toRingHom.comp r = C := by
    ext i <;> simp [r, e, renameEquiv_apply]
  have he (p : GraphRing m s) : p ∈ I.map (rename Sum.inl) ↔ e p ∈ I.map C := by
    change p ∈ I.map r ↔ _
    rw [← Ideal.apply_mem_of_equiv_iff (f := e)]
    change _ ∈ Ideal.map e.toRingHom (I.map r) ↔ _
    rw [Ideal.map_map, ec]
  rw [he, mem_coeff_extension] at hf ⊢
  intro k
  apply hr
  have hq : e (rename Sum.inl q) = C q := DFunLike.congr_fun ec q
  specialize hf k
  rw [map_mul, hq, mul_comm, coeff_C_mul, mul_comm] at hf
  exact hf

private theorem swap_regular {A : Type} [CommRing A] (S : Set A) (z q : A)
    (hz : ∀ p, z * p ∈ Ideal.span S → p ∈ Ideal.span S)
    (hq : ∀ p, p * q ∈ Ideal.span (insert z S) → p ∈ Ideal.span (insert z S)) :
    ∀ p, z * p ∈ Ideal.span (insert q S) → p ∈ Ideal.span (insert q S) := by
  intro p hp
  obtain ⟨a, b, hb, he⟩ := Ideal.mem_span_insert.mp hp
  have ha := hq a (Ideal.mem_span_insert.mpr ⟨p, -b, (Ideal.span S).neg_mem hb, by
    rw [mul_comm p, he]; ring⟩)
  obtain ⟨c, d, hd, rfl⟩ := Ideal.mem_span_insert.mp ha
  refine Ideal.mem_span_insert.mpr ⟨c, p - c * q, hz _ ?_, by ring⟩
  rw [mul_sub, he, show (c * z + d) * q + b - z * (c * q) = d * q + b by ring]
  exact Ideal.add_mem _ (Ideal.mul_mem_right q _ hd) hb

private theorem previous_center (P : Fin s → Poly m) (j : Fin s)
    (hr : IsRegularSeq (Fin.cons (X 0) (liftQuadrics P))) :
    ∀ f : GraphRing m s, f * rename Sum.inl (liftQuadrics P j) ∈
      centerIdeal (X (.inl 0)) (fun i : {i : Fin s // i < j} =>
        rename Sum.inl (liftQuadrics P i.val)) →
      f ∈ centerIdeal (X (.inl 0)) (fun i : {i : Fin s // i < j} =>
        rename Sum.inl (liftQuadrics P i.val)) := by
  let L : Fin (s+1) → Poly (m+1) := Fin.cons (X 0) (liftQuadrics P)
  let I := Ideal.span (Set.range fun i : {i : Fin (s+1) // i < j.succ} => L i.val)
  have he : I.map (rename (Sum.inl : Fin (m+1) → Fin (m+1) ⊕ Fin s)) =
      centerIdeal (X (.inl 0)) (fun i : {i : Fin s // i < j} =>
        rename Sum.inl (liftQuadrics P i.val)) := by
    unfold I
    rw [Ideal.map_span, centerIdeal]
    apply congrArg Ideal.span
    ext p
    constructor
    · rintro ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl (by simp [L])
      | succ i => exact Or.inr ⟨⟨i, Fin.succ_lt_succ_iff.mp hi⟩, by simp [L]⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨_, ⟨⟨0, Fin.succ_pos _⟩, rfl⟩, by simp [L]⟩
      · exact ⟨_, ⟨⟨i.val.succ, Fin.succ_lt_succ_iff.mpr i.property⟩, rfl⟩, by simp [L]⟩
  rw [← he]
  apply extend_regular I
  intro p hp
  apply hr j.succ p
  rwa [Fin.cons_succ]

/-- A regular center suffices for saturation of the homogenized equations.
At each step reduce modulo z₀, use the next regular quadric, then exchange
the two cancellation tests. No height or dimension hypothesis is used here. -/
theorem graph_regular_of_center (P : Fin s → Poly m)
    (hr : IsRegularSeq (Fin.cons (X 0) (liftQuadrics P))) :
    IsSMulRegular (GraphRing m s ⧸ graphIdeal P) (X (.inl 0) : GraphRing m s) := by
  let z : GraphRing m s := X (.inl 0)
  let Q : Fin s → GraphRing m s := fun i => rename Sum.inl (liftQuadrics P i)
  let y : Fin s → GraphRing m s := fun i => X (.inr i)
  let S (n : ℕ) := Set.range fun i : {i : Fin s // i.val < n} => Q i.val - z * y i.val
  have step (n : ℕ) (hn : n ≤ s) : ∀ f, z * f ∈ Ideal.span (S n) → f ∈ Ideal.span (S n) := by
    induction n with
    | zero =>
      have h : S 0 = ∅ := Set.eq_empty_of_forall_notMem (by
        rintro _ ⟨i, _⟩; exact Nat.not_lt_zero _ i.property)
      simp [h, z, X_ne_zero]
    | succ n ih =>
      let j : Fin s := ⟨n, hn⟩
      have hi : S (n+1) = insert (Q j - z * y j) (S n) := by
        ext p
        constructor
        · rintro ⟨⟨i, hi⟩, rfl⟩
          by_cases he : i = j
          · exact Or.inl (by subst i; rfl)
          · have hn' : i.val ≠ n := fun h => he (Fin.ext h)
            exact Or.inr ⟨⟨i, by omega⟩, rfl⟩
        · rintro (rfl | ⟨i, rfl⟩)
          · exact ⟨⟨j, Nat.lt_succ_self _⟩, rfl⟩
          · exact ⟨⟨i.val, Nat.lt_succ_of_lt i.property⟩, rfl⟩
      rw [hi]
      apply swap_regular _ _ _ (ih (by omega))
      intro f hf
      have hc : Ideal.span (insert z (S n)) =
          centerIdeal z (fun i : {i : Fin s // i < j} => Q i.val) :=
        center_quadric_eq z (fun i : {i : Fin s // i < j} => Q i.val)
          (fun i => y i.val)
      have hz : z ∈ Ideal.span (insert z (S n)) := Ideal.subset_span (Set.mem_insert _ _)
      have hp : f * Q j ∈ Ideal.span (insert z (S n)) := by
        rw [show f * Q j = f * (Q j - z * y j) + (f * y j) * z by ring]
        exact Ideal.add_mem _ hf (Ideal.mul_mem_left _ _ hz)
      rw [hc] at hp ⊢
      exact previous_center P j hr f hp
  have hs : graphIdeal P = Ideal.span (S s) := by
    unfold graphIdeal quadricIdeal
    apply congrArg Ideal.span
    exact Set.ext fun _ => ⟨by rintro ⟨i, rfl⟩; exact ⟨⟨i, i.isLt⟩, rfl⟩,
      by rintro ⟨i, rfl⟩; exact ⟨i.val, rfl⟩⟩
  rw [hs]
  exact (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr (step s le_rfl)

theorem regularity_of_center (P : Fin s → Poly m)
    (hr : IsRegularSeq (Fin.cons (X 0) (liftQuadrics P))) : RegularityBridge P :=
  fun _ _ _ => ⟨hr, graph_regular_of_center P hr⟩

private theorem first_regular {r : ℕ} (P : Fin (r+1) → Poly (m+1))
    (hp : P 0 = X 0) (p : Poly (m+1)) :
    p * P 0 ∈ Ideal.span (Set.range fun j : {j : Fin (r+1) // j < 0} => P j.val) →
    p ∈ Ideal.span (Set.range fun j : {j : Fin (r+1) // j < 0} => P j.val) := by
  have he : Set.range (fun j : {j : Fin (r+1) // j < 0} => P j.val) = ∅ := by
    exact Set.eq_empty_of_forall_notMem (by rintro _ ⟨j, _⟩; exact Fin.not_lt_zero j.1 j.2)
  simp [he, hp, X_ne_zero]

/-- Reducing modulo the first variable recovers precisely the original
amplitude polynomial ring, including all preceding equations. -/
private theorem center_prefix (P : Fin s → Poly m) (j : Fin s) :
    Ideal.span (Set.range fun i : {i : Fin (s+1) // i < j.succ} =>
      (Fin.cons (α := fun _ => Poly (m+1)) (X 0) (liftQuadrics P)) i.val) =
      (Ideal.span (Set.range fun i : {i : Fin s // i < j} => P i.val)).comap
        (aeval (R := ℂ) (Fin.cons (α := fun _ => Poly m) 0 X)) := by
  let π : Poly (m+1) →ₐ[ℂ] Poly m := aeval (Fin.cons (α := fun _ => Poly m) 0 X)
  let ι : Poly m →ₐ[ℂ] Poly (m+1) := rename Fin.succ
  let L : Fin (s+1) → Poly (m+1) := Fin.cons (X 0) (liftQuadrics P)
  let I := Ideal.span (Set.range fun i : {i : Fin (s+1) // i < j.succ} => L i.val)
  let J := Ideal.span (Set.range fun i : {i : Fin s // i < j} => P i.val)
  have hπι : π.comp ι = AlgHom.id ℂ (Poly m) := by ext; simp [π, ι]
  have hz : (X 0 : Poly (m+1)) ∈ I := Ideal.subset_span ⟨⟨0, Fin.succ_pos _⟩, rfl⟩
  change I = J.comap π
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    cases i using Fin.cases with
    | zero => simp [L, π]
    | succ i =>
      change π.comp ι (P i) ∈ J
      rw [hπι, AlgHom.id_apply]
      exact Ideal.subset_span ⟨⟨i, Fin.succ_lt_succ_iff.mp hi⟩, rfl⟩
  · have hι : J ≤ I.comap ι := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨⟨i.val.succ, Fin.succ_lt_succ_iff.mpr i.property⟩,
        by simp [L, liftQuadrics, ι]⟩
    let φ := Ideal.Quotient.mkₐ ℂ I
    have he : (φ.comp ι).comp π = φ := by
      ext i
      cases i using Fin.cases with
      | zero =>
        simp only [AlgHom.comp_apply, π, aeval_X, Fin.cons_zero, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr hz).symm
      | succ i => simp [π, ι]
    intro f hf
    have hf' : ι (π f) ∈ I := hι (Ideal.mem_comap.mp hf)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change φ f = 0
    rw [← he]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hf'

theorem center_regular_of_family (P : Fin s → Poly m) (hr : IsRegularSeq P) :
    IsRegularSeq (Fin.cons (X 0) (liftQuadrics P)) := by
  intro i p
  cases i using Fin.cases with
  | zero => exact first_regular _ (Fin.cons_zero _ _) p
  | succ j =>
    rw [center_prefix, Ideal.mem_comap, Ideal.mem_comap, map_mul, Fin.cons_succ,
      liftQuadrics, aeval_rename]
    have e : (Fin.cons (α := fun _ => Poly m) 0 X ∘ Fin.succ) = X := by funext i; simp
    rw [e, aeval_X_left_apply]
    exact hr j _

theorem saturated_of_family (P : Fin s → Poly m) (hr : IsRegularSeq P) :
    ProjectivelySaturated P :=
  projective_bridge _ (graph_regular_of_center _ (center_regular_of_family _ hr))

theorem regularity_of_family (P : Fin s → Poly m) (hr : IsRegularSeq P) :
    RegularityBridge P :=
  regularity_of_center _ (center_regular_of_family _ hr)

theorem linear_regularity (P : Fin 0 → Poly m) : RegularityBridge P :=
  regularity_of_family P (fun i => Fin.elim0 i)

theorem linear_dimension (P : Fin 0 → Poly m) :
    krullDim m (zeroLocus ℂ (Ideal.span (Set.range P))) = m - 0 :=
  le_antisymm (krullDim_le_ambient _ _) (krullDim_zeroLocus_lower P (fun i => Fin.elim0 i))

private theorem one_quadric_witness (P : Fin 1 → Poly m) (hm : 1 < m)
    (hd : krullDim m (zeroLocus ℂ (Ideal.span (Set.range P))) = m - 1) :
    ∃ t, eval t (P 0) ≠ 0 := by
  by_contra! h
  let F : Fin 0 → Poly m := Fin.elim0
  have he : zeroLocus ℂ (Ideal.span (Set.range P)) =
      zeroLocus ℂ (Ideal.span (Set.range F)) := by
    ext t
    simp [zeroLocus_span, aeval_eq_eval, h]
  rw [he, linear_dimension] at hd
  omega

/-- In codimension one the dimension drop alone guarantees regularity:
if the quadric vanished identically, the zero locus would be the whole space. -/
theorem single_regularity (P : Fin 1 → Poly m) : RegularityBridge P := by
  intro hm hq hd
  obtain ⟨t, ht⟩ := one_quadric_witness P hm hd
  have hn : P 0 ≠ 0 := fun h => ht (by rw [h, map_zero])
  refine regularity_of_family P ?_ hm hq hd
  intro i p
  rw [show i = 0 from Subsingleton.elim _ _]
  have he : Set.range (fun j : {j : Fin 1 // j < 0} => P j.val) = ∅ :=
    Set.eq_empty_of_forall_notMem (by rintro _ ⟨j, _⟩; exact Fin.not_lt_zero j.1 j.2)
  simp [he, hn]

theorem four_eight_regular : RegularityBridge (ccdFamily 4) :=
  single_regularity (m := 36) (ccdFamily 4)

theorem four_eight_saturated : ProjectivelySaturated (ccdFamily 4) :=
  projective_bridge _ (four_eight_regular (by decide) (family_quadratic (d := 4) (v := 4))
    (four_electron_dimension le_rfl (by decide))).2

/-- Lift the reference chart to the cone by retaining its arbitrary
nonzero homogeneous coordinate. -/
def conePoint (P : Fin s → Poly m) (z : Fin (m+1) → ℂ) : Fin (m+1) ⊕ Fin s → ℂ :=
  Sum.elim z fun j => eval z (liftQuadrics P j) / z 0

def chartCone (P : Fin s → Poly m) : Set (Fin (m+1) ⊕ Fin s → ℂ) :=
  {x | ∃ z, z 0 ≠ 0 ∧ x = conePoint P z}

theorem psi_cone (t : Amplitudes d v) {a : ℂ} (ha : a ≠ 0) :
    conePoint (family d v) (a • Fin.cons 1 t) =
      a • Sum.elim (Fin.cons (psi t).1 (psi t).2.1) (psi t).2.2 := by
  rw [psi_coordinates]
  suffices ∀ (m s : ℕ) (P : Fin s → Poly m) (hq : ∀ j, (P j).IsHomogeneous 2)
      (x : Fin m → ℂ), conePoint P (a • Fin.cons 1 x) =
        a • Sum.elim (Fin.cons 1 x) (fun j => eval x (P j)) from
    this _ _ _ family_quadratic t
  intro m s P hq x
  funext i
  cases i with
  | inl i => rfl
  | inr j =>
    have e : ((a • Fin.cons (α := fun _ => ℂ) 1 x) ∘ Fin.succ) = a • x := by funext i; simp
    simp only [conePoint, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Fin.cons_zero, mul_one,
      liftQuadrics, eval_rename, e, (hq j).eval_smul]
    field_simp

theorem chartCone_eq_psi (d v : ℕ) :
    chartCone (family d v) =
      {x | ∃ (a : ℂ) (t : Amplitudes d v), a ≠ 0 ∧
        x = a • Sum.elim (Fin.cons (psi t).1 (psi t).2.1) (psi t).2.2} := by
  have norm (m : ℕ) (z : Fin (m+1) → ℂ) (hz : z 0 ≠ 0) :
      ∃ t : Fin m → ℂ, z = z 0 • Fin.cons 1 t := by
    refine ⟨fun i => z i.succ / z 0, ?_⟩
    funext i
    cases i using Fin.cases <;> simp
    field_simp
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨t, he⟩ := norm _ z hz
    refine ⟨z 0, t, hz, ?_⟩
    exact (congrArg (conePoint (family d v)) he).trans (psi_cone t hz)
  · rintro ⟨a, t, ha, rfl⟩
    refine ⟨a • Fin.cons 1 t, ?_, (psi_cone t ha).symm⟩
    change a * (Fin.cons (α := fun _ => ℂ) 1 t) 0 ≠ 0
    simpa using ha

/-- Clear denominators in the graph quotient. For every polynomial in
source and target variables a power of z₀ reduces it to source variables. -/
private theorem clear_graph (P : Fin s → Poly m) (f : GraphRing m s) :
    ∃ k : ℕ, ∃ g : Poly (m+1),
      X (.inl 0) ^ k * f - rename Sum.inl g ∈ graphIdeal P := by
  let φ := Ideal.Quotient.mk (graphIdeal P)
  let z := φ (X (.inl 0))
  let r : Poly (m+1) →+* (GraphRing m s ⧸ graphIdeal P) :=
    φ.comp (rename Sum.inl).toRingHom
  have hz : r (X 0) = z := by simp [r, z]
  suffices ∃ k : ℕ, ∃ g, z ^ k * φ f = r g by
    obtain ⟨k, g, h⟩ := this
    refine ⟨k, g, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    rw [map_sub, map_mul, map_pow, sub_eq_zero]
    exact h
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp [r]⟩
  | add p q hp hq =>
    obtain ⟨k, g, hk⟩ := hp
    obtain ⟨l, h, hl⟩ := hq
    refine ⟨k+l, X 0 ^ l * g + X 0 ^ k * h, ?_⟩
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, hz, ← hk, ← hl, pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨k, g, hk⟩ := hp
    cases i with
    | inl i =>
      refine ⟨k, g * X i, ?_⟩
      rw [map_mul, ← mul_assoc, hk, map_mul]
      simp [r]
    | inr j =>
      have h : rename Sum.inl (liftQuadrics P j) - (X (.inl 0) : GraphRing m s) * X (.inr j)
          ∈ graphIdeal P := Ideal.subset_span ⟨j, rfl⟩
      have he : r (liftQuadrics P j) = z * φ (X (.inr j)) := by
        have h' := Ideal.Quotient.eq_zero_iff_mem.mpr h
        rw [map_sub, map_mul, sub_eq_zero] at h'
        exact h'
      refine ⟨k+1, g * liftQuadrics P j, ?_⟩
      rw [map_mul, map_mul, he, ← hk, pow_succ]
      ring

theorem chartCone_subset (P : Fin s → Poly m) :
    chartCone P ⊆ zeroLocus ℂ (graphIdeal P) := by
  rintro _ ⟨z, hz, rfl⟩
  rw [graphIdeal, quadricIdeal, zeroLocus_span]
  rintro _ ⟨j, rfl⟩
  rw [aeval_eq_eval, map_sub, eval_rename, map_mul, eval_X, eval_X,
    show conePoint P z ∘ Sum.inl = z from rfl]
  change eval z (liftQuadrics P j) - z 0 * (eval z (liftQuadrics P j) / z 0) = 0
  field_simp
  ring

/-- The scheme equations after saturation give exactly the vanishing
ideal of the cone over the reference chart, for any family. -/
theorem graph_saturation_eq_vanishing (P : Fin s → Poly m) :
    {f : GraphRing m s | ∃ k : ℕ, X (.inl 0) ^ k * f ∈ graphIdeal P} =
      (vanishingIdeal ℂ (chartCone P) : Set _) := by
  ext f
  constructor
  · rintro ⟨k, hk⟩
    apply mem_vanishingIdeal_iff.mpr
    rintro _ ⟨z, hz, rfl⟩
    have h := mem_zeroLocus_iff.mp (chartCone_subset P ⟨z, hz, rfl⟩) _ hk
    rw [map_mul, map_pow, aeval_X] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hz)
  · intro hf
    obtain ⟨k, g, hg⟩ := clear_graph P f
    have he : (X 0 : Poly (m+1)) * g = 0 := by
      apply MvPolynomial.funext
      intro z
      rw [map_mul, eval_X, map_zero]
      by_cases hz : z 0 = 0
      · rw [hz, zero_mul]
      have hx : conePoint P z ∈ chartCone P := ⟨z, hz, rfl⟩
      have h0 := chartCone_subset P hx
      have hf' := mem_vanishingIdeal_iff.mp hf _ hx
      have hg' := mem_zeroLocus_iff.mp h0 _ hg
      rw [map_sub, map_mul, hf', mul_zero, zero_sub, neg_eq_zero, aeval_rename,
        show conePoint P z ∘ Sum.inl = z from rfl, aeval_eq_eval] at hg'
      rw [hg', mul_zero]
    have hz := (mul_eq_zero.mp he).resolve_left (X_ne_zero _)
    rw [hz, map_zero, sub_zero] at hg
    exact ⟨k, hg⟩

theorem graph_ideal_of_saturated (P : Fin s → Poly m) (hs : ProjectivelySaturated P) :
    graphIdeal P = vanishingIdeal ℂ (chartCone P) :=
  SetLike.coe_injective (hs.symm.trans (graph_saturation_eq_vanishing P))

theorem four_eight_closure :
    graphIdeal (ccdFamily 4) = vanishingIdeal ℂ (chartCone (ccdFamily 4)) :=
  graph_ideal_of_saturated _ four_eight_saturated

end Regularity

/-- Rows of the Hamiltonian retained by CCD. The domain includes quadruples
even though the eigenvalue equations retain only the reference and doubles. -/
abbrev ProjectedHamiltonian (d v : ℕ) := State d v →ₗ[ℂ] (ℂ × Amplitudes d v)

def solutions (H : ProjectedHamiltonian d v) : Set (Amplitudes d v) :=
  {t | (H (psi t)).2 = (H (psi t)).1 • t}

theorem projected_eigenpair_iff (H : ProjectedHamiltonian d v) (t : Amplitudes d v) :
    t ∈ solutions H ↔ ∃ E : ℂ, H (psi t) = E • ((psi t).1, (psi t).2.1) := by
  simp [solutions, psi_coordinates, Prod.ext_iff, eq_comm (a := (H _).1)]

section LinearTruncation

/-- Restriction to the reference and doubles columns. -/
def retained (H : ProjectedHamiltonian d v) : Module.End ℂ (ℂ × Amplitudes d v) where
  toFun x := H (x.1, x.2, 0)
  map_add' x y := by
    simpa using H.map_add (x.1, x.2, 0) (y.1, y.2, 0)
  map_smul' c x := by
    simpa using H.map_smul c (x.1, x.2, 0)

/-- There is no eigenline in the excluded reference hyperplane. -/
def Visible (H : ProjectedHamiltonian d v) : Prop :=
  ∀ (E : ℂ) (x : ℂ × Amplitudes d v), retained H x = E • x → x.1 = 0 → x = 0

open Module.End

theorem linear_energy_bijection (H : ProjectedHamiltonian d v) (h : d < 4 ∨ v < 4)
    (hv : Visible H) :
    Set.BijOn (fun t => (H (psi t)).1) (solutions H)
      {E | (retained H).HasEigenvalue E} := by
  have eq (t : Amplitudes d v) (ht : t ∈ solutions H) :
      retained H (1, t) = (H (psi t)).1 • ((1 : ℂ), t) := by
    change (H (psi t)).2 = (H (psi t)).1 • t at ht
    rw [psi_linear h] at ht ⊢
    exact Prod.ext (by simp [retained]) ht
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    apply hasEigenvalue_of_hasEigenvector (x := ((1 : ℂ), t))
    exact ⟨mem_eigenspace_iff.mpr (eq t ht), by simp⟩
  · intro t ht u hu he
    change (H (psi t)).1 = (H (psi u)).1 at he
    have htu : ((1 : ℂ), t) - (1, u) = 0 := by
      apply hv (H (psi u)).1 _ _ (by simp)
      rw [map_sub, eq t ht, eq u hu, he, smul_sub]
    exact congrArg Prod.snd (sub_eq_zero.mp htu)
  · intro E hE
    obtain ⟨x, hx⟩ := HasEigenvalue.exists_hasEigenvector hE
    have hx₀ : x.1 ≠ 0 := fun he => hx.2 (hv E x hx.apply_eq_smul he)
    let t := x.1⁻¹ • x.2
    have he : H (psi t) = E • ((1 : ℂ), t) := by
      rw [psi_linear h]
      change retained H (1, t) = _
      rw [show ((1 : ℂ), t) = x.1⁻¹ • x from Prod.ext (inv_mul_cancel₀ hx₀).symm rfl,
        map_smul, hx.apply_eq_smul, smul_comm]
    refine ⟨t, (projected_eigenpair_iff H t).mpr ⟨E, ?_⟩, by simp [he]⟩
    simpa only [psi_linear h t] using he

theorem linear_count (H : ProjectedHamiltonian d v) (h : d < 4 ∨ v < 4)
    (hv : Visible H) (hs : (retained H).charpoly.Separable) :
    (solutions H).ncard = ccdVars d v + 1 := by
  classical
  let M := retained H
  have he : {E | M.HasEigenvalue E} = (M.charpoly.roots.toFinset : Set ℂ) := by
    ext E
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots M.charpoly_monic.ne_zero, hasEigenvalue_iff_isRoot_charpoly]
  rw [(linear_energy_bijection H h hv).ncard_eq, he, Set.ncard_coe_finset,
    Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, LinearMap.charpoly_natDegree,
    Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_fin, Nat.add_comm]
  rfl

theorem linear_FS (H : ProjectedHamiltonian d v) (h : d < 4 ∨ v < 4)
    (hv : Visible H) (hs : (retained H).charpoly.Separable) :
    ((solutions H).ncard : ℤ) = ∑ i ∈ Finset.range (ccdVars d v + 1),
      fultonDelta (completeIntersectionSegre (ccdQuads d v)) i := by
  have hz : ccdQuads d v = 0 := by
    rcases h with h | h <;> simp [ccdQuads, Nat.choose_eq_zero_of_lt h]
  rw [hz, linear_count H h hv hs]
  simpa only [graphSum, binomialDegree_eq_fulton, Nat.cast_add, Nat.cast_one] using
    (graphSum_zero (ccdVars d v)).symm

theorem two_five_count (H : ProjectedHamiltonian 2 3) (hv : Visible H)
    (hs : (retained H).charpoly.Separable) : (solutions H).ncard = 4 :=
  linear_count H (.inl (by decide)) hv hs

theorem three_six_count (H : ProjectedHamiltonian 3 3) (hv : Visible H)
    (hs : (retained H).charpoly.Separable) : (solutions H).ncard = 10 :=
  linear_count H (.inl (by decide)) hv hs

/-- A concrete block with first row (0,1,…,1) and doubles diagonal
1,…,N. This witnesses both spectral hypotheses in every dimension. -/
def triangularBlock (d v : ℕ) : ProjectedHamiltonian d v where
  toFun x := (∑ i, x.2.1 i, fun i => ((i.val + 1 : ℕ) : ℂ) * x.2.1 i)
  map_add' x y := by ext <;> simp [Finset.sum_add_distrib, mul_add]
  map_smul' c x := by ext <;> simp [Finset.mul_sum, mul_left_comm]

theorem triangular_visible (d v : ℕ) : Visible (triangularBlock d v) := by
  intro E x hx h0
  have hsum : ∑ i, x.2 i = 0 := by
    simpa [retained, triangularBlock, h0] using congrArg Prod.fst hx
  have he (i) (hi : x.2 i ≠ 0) : ((i.val + 1 : ℕ) : ℂ) = E :=
    mul_right_cancel₀ hi (congrFun (congrArg Prod.snd hx) i)
  refine Prod.ext h0 (funext fun i => ?_)
  change x.2 i = 0
  by_contra hi
  have hz (j) (_ : j ∈ Finset.univ) (hne : j ≠ i) : x.2 j = 0 := by
    by_contra hj
    have h := (he j hj).trans (he i hi).symm
    exact hne (Fin.ext (Nat.add_right_cancel (Nat.cast_injective (R := ℂ) h)))
  exact hi ((Finset.sum_eq_single i hz (by simp)).symm.trans hsum)

theorem triangular_separable (d v : ℕ) : (retained (triangularBlock d v)).charpoly.Separable := by
  classical
  let n := d.choose 2 * v.choose 2
  let M := retained (triangularBlock d v)
  have eig (i : Fin (n+1)) : M.HasEigenvalue (i.val : ℂ) := by
    cases i using Fin.cases with
    | zero =>
      apply hasEigenvalue_of_hasEigenvector (x := ((1 : ℂ), (0 : Amplitudes d v)))
      exact ⟨mem_eigenspace_iff.mpr (by simp [M, retained, triangularBlock]; rfl), by simp⟩
    | succ i =>
      let t : Amplitudes d v := Pi.single i ((i.val + 1 : ℕ) : ℂ)
      apply hasEigenvalue_of_hasEigenvector (x := ((1 : ℂ), t))
      refine ⟨mem_eigenspace_iff.mpr ?_, by simp⟩
      apply Prod.ext
      · simp [M, retained, triangularBlock, t, Pi.single_apply]
      · funext j
        by_cases h : j = i <;> simp [M, retained, triangularBlock, t, Pi.single_apply, h]
  change M.charpoly.Separable
  rw [← Polynomial.nodup_roots_iff_of_splits M.charpoly_monic.ne_zero (IsAlgClosed.splits _),
    ← Multiset.toFinset_card_eq_card_iff_nodup]
  apply le_antisymm (Multiset.toFinset_card_le _)
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, LinearMap.charpoly_natDegree,
    Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_fin, Nat.add_comm]
  change n + 1 ≤ _
  rw [← Fintype.card_fin (n+1), ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (fun i => (i.val : ℂ))
  · intro i _
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots M.charpoly_monic.ne_zero).mpr
      ((hasEigenvalue_iff_isRoot_charpoly _ _).mp (eig i)))
  · intro i _ j _ he
    exact Fin.ext (Nat.cast_injective (R := ℂ) he)

theorem small_counts :
    (solutions (triangularBlock 2 3)).ncard = 4 ∧
    (solutions (triangularBlock 3 3)).ncard = 10 :=
  ⟨two_five_count _ (triangular_visible _ _) (triangular_separable _ _),
   three_six_count _ (triangular_visible _ _) (triangular_separable _ _)⟩

end LinearTruncation

/-- For the six dimension cases this separates the remaining geometric
hypotheses from the algebra of the graph. For (5,5) the last hypothesis
would be an additional identification beyond the four-electron conjecture. -/
theorem count_of_regular_family (H : ProjectedHamiltonian d v)
    (hpair : (d,v) ∈ ciPairsOrdered) (hr : IsRegularSeq (family d v))
    {g : ℤ} (hf : FultonBridge (liftQuadrics (family d v)) g)
    (hc : ProjectivelySaturated (family d v) → ((solutions H).ncard : ℤ) = g) :
    ProjectivelySaturated (family d v) ∧
      ((solutions H).ncard : ℤ) = ∑ i ∈ Finset.range (ccdVars d v + 1),
        fultonDelta (completeIntersectionSegre (ccdQuads d v)) i := by
  have bounds : 4 ≤ d ∧ d ≤ v ∧ ccdQuads d v < ccdVars d v := by
    simp only [ciPairsOrdered, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      <;> decide
  have hd : krullDim (ccdVars d v) (zeroLocus ℂ (Ideal.span (Set.range (family d v)))) =
      ccdVars d v - ccdQuads d v := by
    rw [family_locus]
    exact (ccd_complete_intersection_iff_in_six d v bounds.1 bounds.2.1).mpr hpair
  have G : CCGeometry (family d v) ((solutions H).ncard : ℤ) :=
    ⟨regularity_of_family _ hr, g, hf, hc⟩
  simpa only [graphSum, binomialDegree_eq_fulton] using
    cc_of_dimension _ bounds.2.2 family_quadratic hd G

/-- The one-quadric case needs no regularity hypothesis. The two remaining
inputs concern actual mixed intersections and the generic root count. -/
def fourEightGeometry (H : ProjectedHamiltonian 4 4) {g : ℤ}
    (hf : FultonBridge (liftQuadrics (ccdFamily 4)) g)
    (hc : ProjectivelySaturated (ccdFamily 4) → ((solutions H).ncard : ℤ) = g) :
    CCGeometry (ccdFamily 4) ((solutions H).ncard : ℤ) :=
  ⟨four_eight_regular, g, hf, hc⟩

theorem four_eight_count (H : ProjectedHamiltonian 4 4) {g : ℤ}
    (hf : FultonBridge (liftQuadrics (ccdFamily 4)) g)
    (hc : ProjectivelySaturated (ccdFamily 4) → ((solutions H).ncard : ℤ) = g) :
    ((solutions H).ncard : ℤ) = 73 :=
  (conjecture_4_3 (n := 8) le_rfl (by decide) (fourEightGeometry H hf hc)).2.trans ccdSum_exact.1

section TwoElectrons

/-- For two electrons in four orbitals the reference and the unique
double select a 2 × 2 block. All other columns multiply zero coefficients. -/
abbrev Block := Matrix (Fin 2) (Fin 2) ℂ

def onlyDouble : Fin ((2 : ℕ).choose 2 * (2 : ℕ).choose 2) := ⟨0, by decide⟩

private theorem onlyDouble_unique (i : Fin ((2 : ℕ).choose 2 * (2 : ℕ).choose 2)) :
    i = onlyDouble := by
  exact Subsingleton.elim (α := Fin 1) i onlyDouble

def projectedBlock (B : Block) : ProjectedHamiltonian 2 2 where
  toFun x := (B 0 0 * x.1 + B 0 1 * x.2.1 onlyDouble, fun _ => B 1 0 * x.1 + B 1 1 * x.2.1 onlyDouble)
  map_add' x y := by
    ext <;> simp <;> ring
  map_smul' c x := by
    ext <;> simp <;> ring

def amplitude (x : ℂ) : Amplitudes 2 2 := fun _ => x

theorem amplitude_eq (t : Amplitudes 2 2) : amplitude (t onlyDouble) = t := by
  funext i
  exact congrArg t (onlyDouble_unique i |>.symm)

theorem residual_iff (B : Block) (t : Amplitudes 2 2) :
    t ∈ solutions (projectedBlock B) ↔
      B 0 1 * (t onlyDouble * t onlyDouble) + (B 0 0 - B 1 1) * t onlyDouble + -B 1 0 = 0 := by
  change (projectedBlock B (psi t)).2 = (projectedBlock B (psi t)).1 • t ↔ _
  rw [small_systems.1 t, _root_.funext_iff]
  simp only [projectedBlock, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, mul_one]
  constructor
  · intro h
    linear_combination -h onlyDouble
  · intro h i
    rw [onlyDouble_unique i]
    linear_combination -h

/-- Nonvanishing of a single polynomial describes the open set of blocks
with no solution at infinity and two distinct affine solutions. -/
def blockOpen : MvPolynomial (Fin 2 × Fin 2) ℂ :=
  X (0, 1) * discrim (X (0, 1)) (X (0, 0) - X (1, 1)) (-X (1, 0))

def GenericBlock (B : Block) : Prop := eval (Function.uncurry B) blockOpen ≠ 0

theorem genericBlock_iff (B : Block) :
    GenericBlock B ↔ B 0 1 ≠ 0 ∧ discrim (B 0 1) (B 0 0 - B 1 1) (-B 1 0) ≠ 0 := by
  simp [GenericBlock, blockOpen, discrim, Function.uncurry]

theorem swap_generic : GenericBlock !![(0 : ℂ), 1; 1, 0] := by
  norm_num [genericBlock_iff, discrim]

theorem blockOpen_ne_zero : blockOpen ≠ 0 := by
  intro h
  exact swap_generic (by rw [h, map_zero])

theorem explicit_solutions (B : Block) (hb : B 0 1 ≠ 0) (r : ℂ)
    (hr : r ^ 2 = discrim (B 0 1) (B 0 0 - B 1 1) (-B 1 0)) :
    solutions (projectedBlock B) =
      {amplitude ((-(B 0 0 - B 1 1) + r) / (2 * B 0 1)),
       amplitude ((-(B 0 0 - B 1 1) - r) / (2 * B 0 1))} := by
  ext t
  have he (x : ℂ) : t = amplitude x ↔ t onlyDouble = x :=
    ⟨fun h => congrFun h onlyDouble, fun h => by rw [← h, amplitude_eq]⟩
  rw [residual_iff, quadratic_eq_zero_iff hb (hr.symm.trans (pow_two r))]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, he]

theorem two_four_count (B : Block) (h : GenericBlock B) :
    (solutions (projectedBlock B)).ncard = 2 := by
  obtain ⟨hb, hd⟩ := (genericBlock_iff B).mp h
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (by decide : 0 < 2)
    (k := ℂ) (x := discrim (B 0 1) (B 0 0 - B 1 1) (-B 1 0))
  rw [explicit_solutions B hb r hr]
  apply Set.ncard_pair
  intro he
  have hh := (div_left_inj₀ (mul_ne_zero two_ne_zero hb)).mp (congrFun he onlyDouble)
  have hz : r = 0 := by linear_combination hh / 2
  exact hd (by rw [← hr, hz]; norm_num)

/-- Normalized projective representatives. The point at infinity is `none`. -/
def linePoint : Option ℂ → ℂ × ℂ
  | some x => (1, x)
  | none => (0, 1)

/-- Cancel the common factor z₀ in [z₀² : z₀t] to extend across infinity. -/
def lineImage : Option ℂ → ℂ × ℂ
  | some x => ((psi (amplitude x)).1, (psi (amplitude x)).2.1 onlyDouble)
  | none => (0, 1)

theorem lineImage_eq (x : Option ℂ) : lineImage x = linePoint x := by
  cases x with
  | none => rfl
  | some x => simp [lineImage, linePoint, small_systems.1, amplitude]

theorem line_graph_iff (x y : Option ℂ) :
    (linePoint x).1 * (linePoint y).2 - (linePoint x).2 * (linePoint y).1 = 0 ↔
      lineImage x = linePoint y := by
  rw [lineImage_eq]
  cases x <;> cases y <;> simp [linePoint, sub_eq_zero, eq_comm]

/-- No additional polynomial on the affine graph cone cuts out the
diagonal point at infinity. The two projective factors scale independently. -/
theorem line_graph_infinity (p : Poly 4)
    (h : ∀ a b t : ℂ, eval ![a, a*t, b*(lineImage (some t)).1, b*(lineImage (some t)).2] p = 0)
    (a b : ℂ) : eval ![0, a, 0, b] p = 0 := by
  let q : Poly 1 := aeval ![C a * X 0, C a, C b * X 0, C b] p
  have he (z : Fin 1 → ℂ) :
      eval z q = eval ![a * z 0, a, b * z 0, b] p := by
    have e : (aeval z).comp (aeval ![C a * X 0, C a, C b * X 0, C b]) =
        (aeval ![a * z 0, a, b * z 0, b] : Poly 4 →ₐ[ℂ] ℂ) := by
      ext i
      fin_cases i <;> simp
    simpa [q, aeval_eq_eval] using DFunLike.congr_fun e p
  have hz : (X 0 : Poly 1) * q = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_mul, eval_X, he, map_zero]
    by_cases h0 : z 0 = 0
    · rw [h0, zero_mul]
    · have ha := h (a * z 0) (b * z 0) (z 0)⁻¹
      simp only [lineImage_eq, linePoint, mul_one, mul_inv_cancel_right₀ h0] at ha
      rw [ha, mul_zero]
  have hq := (mul_eq_zero.mp hz).resolve_left (X_ne_zero _)
  simpa [hq] using (he 0).symm

/-- The bicone over the affine graph, with independent source and target scalars. -/
def lineGraphCone : Set (Fin 4 → ℂ) :=
  {z | ∃ a b t : ℂ, z = ![a, a*t, b*(lineImage (some t)).1, b*(lineImage (some t)).2]}

/-- On normalized representatives the Zariski closure of the bicone
is precisely the diagonal graph, including its point at infinity. -/
theorem line_graph_closure (x y : Option ℂ) :
    ![(linePoint x).1, (linePoint x).2, (linePoint y).1, (linePoint y).2] ∈
      zeroLocus ℂ (vanishingIdeal ℂ lineGraphCone) ↔ lineImage x = linePoint y := by
  simp only [mem_zeroLocus_iff, mem_vanishingIdeal_iff, aeval_eq_eval]
  constructor
  · intro h
    apply (line_graph_iff x y).mp
    let p : Poly 4 := X 0 * X 3 - X 1 * X 2
    have hp : ∀ z ∈ lineGraphCone, eval z p = 0 := by
      rintro _ ⟨a, b, t, rfl⟩
      simp [p, lineImage_eq, linePoint]
      ring
    simpa [p] using h p hp
  · intro h p hp
    rw [← h]
    cases x with
    | none =>
      exact line_graph_infinity p (fun a b t => hp _ ⟨a, b, t, rfl⟩) 1 1
    | some t =>
      exact hp _ ⟨1, 1, t, by simp [linePoint]⟩

/-- Pull back a source or target hyperplane to the projective graph. -/
def lineSlice (f : Option ℂ → ℂ × ℂ) (a b : ℂ) : Set (Option ℂ) :=
  {x | a * (f x).1 + b * (f x).2 = 0}

theorem lineSlice_eq (a b : ℂ) (hb : b ≠ 0) :
    lineSlice linePoint a b = {some (-a / b)} ∧
    lineSlice lineImage a b = {some (-a / b)} := by
  have he : lineSlice linePoint a b = {some (-a / b)} := by
    ext x
    cases x with
    | none => simp [lineSlice, linePoint, hb]
    | some x =>
      simp only [lineSlice, Set.mem_ofPred_eq, linePoint, mul_one, Set.mem_singleton_iff,
        Option.some.injEq, eq_div_iff hb]
      constructor <;> intro h <;> linear_combination h
  rw [show lineImage = linePoint from funext lineImage_eq]
  exact ⟨he, he⟩

def lineGraphDegree (a b c e : ℂ) : ℤ :=
  ((lineSlice linePoint a b).ncard : ℤ) + (lineSlice lineImage c e).ncard

theorem lineGraphDegree_eq (a b c e : ℂ) (hb : b ≠ 0) (he : e ≠ 0) :
    lineGraphDegree a b c e = 2 := by
  rw [lineGraphDegree, (lineSlice_eq a b hb).1, (lineSlice_eq c e he).2]
  simp

/-- The ring ℤ[h]/(h²) for the projective line with degree the h-coefficient.
The base divisor z₀ = 0 is one point, so E = H. Both mixed products
are evaluated against the separate hyperplane sections above. -/
def lineIntersections (a b c e : ℂ) (hb : b ≠ 0) (he : e ≠ 0) :
    IntersectionModel 1 0 (lineGraphDegree a b c e) (DualNumber ℤ) where
  H := DualNumber.eps
  E := DualNumber.eps
  D := (TrivSqZeroExt.sndHom ℤ ℤ).toAddMonoidHom
  normalized := by rw [pow_one]; rfl
  S := linearInv * PowerSeries.X
  normal_bundle := by
    intro _
    rw [pow_zero, mul_one, mul_right_comm, linearInv_mul]
    simp
  exceptional := by
    intro j hj
    obtain rfl : j = 0 := by omega
    simp only [ite_eq_left (by decide : 0 < 1), zero_add, pow_zero, one_mul, pow_one, Nat.sub_self, mul_one]
    change (1 : ℤ) = PowerSeries.coeff 1 (linearInv * PowerSeries.X)
    simp [linearInv, PowerSeries.coeff_mk]
  graph := by
    rw [lineGraphDegree_eq _ _ _ _ hb he, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, pow_one, pow_zero, mul_one, Nat.sub_self, one_mul, two_mul,
      add_sub_cancel_right]
    change (2 : ℤ) = 1 + 1
    norm_num

theorem line_fulton (a b c e : ℂ) (hb : b ≠ 0) (he : e ≠ 0) :
    FultonBridge (liftQuadrics (family 2 2)) (lineGraphDegree a b c e) := by
  intro _ _ _ _
  exact ⟨DualNumber ℤ, inferInstance, ⟨lineIntersections a b c e hb he⟩⟩

/-- Both sides come from finite loci, with arbitrary transverse cuts.
The CC solutions use the Hamiltonian block, the graph cuts do not. -/
def twoFourGeometry (B : Block) (h : GenericBlock B)
    (a b c e : ℂ) (hb : b ≠ 0) (he : e ≠ 0) :
    CCGeometry (family 2 2) ((solutions (projectedBlock B)).ncard : ℤ) where
  regularity := linear_regularity (m := 1) (family 2 2)
  graphDegree := lineGraphDegree a b c e
  fulton := line_fulton a b c e hb he
  cc_eq_graph := by
    intro _
    rw [lineGraphDegree_eq _ _ _ _ hb he, two_four_count B h]
    norm_num

theorem two_four_FS (B : Block) (h : GenericBlock B) :
    ProjectivelySaturated (family 2 2) ∧
    ((solutions (projectedBlock B)).ncard : ℤ) =
      ∑ i ∈ Finset.range 2, fultonDelta (completeIntersectionSegre 0) i ∧
    (solutions (projectedBlock B)).ncard = 2 := by
  obtain ⟨hs, hc⟩ := cc_of_dimension (family 2 2) (by decide) family_quadratic
    (linear_dimension (m := 1) (family 2 2)) (twoFourGeometry B h 0 1 0 1 one_ne_zero one_ne_zero)
  refine ⟨hs, hc.trans ?_, two_four_count B h⟩
  change graphSum 1 0 = _
  simp only [graphSum, binomialDegree_eq_fulton]

end TwoElectrons
end
end W4_CoupledCluster.Stage13TruncationBridge
