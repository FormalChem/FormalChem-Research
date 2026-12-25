module

public import FormalChemResearch.CoupledCluster.Exterior.Components

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix MvPolynomial
open FormalChemResearch.CoupledCluster.Ordered
open FormalChemResearch.CoupledCluster.Ordered.Incidence
open FormalChemResearch.CCSD (krullDim krullDim_le_iff krullDim_mono ringKrullDim_eq_of_isIntegral_inj)
namespace FormalChemResearch.CoupledCluster.Exterior.Reduction
open Cartan Chart Certificates Cone
noncomputable section
abbrev Mat8 (R : Type) := Matrix (Fin 8) (Fin 8) R

abbrev wedgeLin := Cartan.wedgeLinear ℂ
theorem wedge_symm (x : Z412Alpha) : (wedgeMatrix48 x)ᵀ = wedgeMatrix48 x := by
  rw [wedgeMatrix48_eq_bridgeWedge]
  have h : ∀ i j : Fin 28, wedgeCode i j = wedgeCode j i := by decide +kernel
  ext i j
  exact congrArg (Certificates.coefficient x) (h j i)

/-! ## The action in the lexicographically ordered pair and four-subset bases -/

def lo (p : Fin 28) : Fin 8 := Fin.ofNat 8 (0xd6c91b6d2491249200000 >>> (3*p.val))
def hi (p : Fin 28) : Fin 8 := Fin.ofNat 8 (0xff7d7eb3eb1fd635f58d1 >>> (3*p.val))

private theorem sum_pairs (f : Fin 8 → Fin 8 → ℂ) (hf : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = ∑ p, (f (lo p) (hi p) + f (hi p) (lo p)) := by
  let e (p : Fin 28) := (lo p,hi p)
  have hinj : Function.Injective e := by unfold Function.Injective; decide +kernel
  have hlt : ∀ p, lo p < hi p := by decide +kernel
  have hall : ∀ i j, i < j → ∃ p, e p = (i,j) := by decide +kernel
  let F (i j : Fin 8) := if i < j then f i j + f j i else 0
  have h : (∑ p, (f (lo p) (hi p) + f (hi p) (lo p))) =
      ∑ p : Fin 8 × Fin 8, F p.1 p.2 := by
    apply Fintype.sum_of_injective e hinj
    · rintro ⟨i,j⟩ hn
      exact ite_eq_right fun hij => hn (hall i j hij)
    · intro p
      exact (ite_eq_left (hlt p)).symm
  rw [h, Fintype.sum_prod_type]
  have he (i j : Fin 8) : F i j + F j i = f i j + f j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [F,h,h.not_gt]
    · simp [F,hf]
    · simp [F,h,h.not_gt,add_comm]
  apply (mul_left_cancel₀ (show (2 : ℂ) ≠ 0 from by norm_num))
  rw [two_mul,two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  conv_rhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib, he]

def wedge2 {R : Type} [CommRing R] (g : Mat8 R) : Matrix (Fin 28) (Fin 28) R :=
  .of fun p q => g (lo p) (lo q) * g (hi p) (hi q) - g (lo p) (hi q) * g (hi p) (lo q)

theorem wedge2_one : wedge2 (1 : Mat8 ℂ) = 1 := by
  have h : ∀ p q, ((lo p = lo q ∧ hi p = hi q) ↔ p = q) ∧
      ¬(lo p = hi q ∧ hi p = lo q) := by decide +kernel
  ext p q
  obtain ⟨h1,h2⟩ := h p q
  simp only [wedge2, of_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, ite_and,
    ← h1]
  by_cases he : lo p = hi q
  · simp [he, show hi p ≠ lo q from fun hh => h2 ⟨he,hh⟩]
  · simp [he]

theorem wedge2_mul (g h : Mat8 ℂ) : wedge2 (g*h) = wedge2 g * wedge2 h := by
  ext p q
  let f (i j : Fin 8) := g (lo p) i * g (hi p) j *
    (h i (lo q) * h j (hi q) - h i (hi q) * h j (lo q))
  calc
    _ = ∑ i, ∑ j, f i j := by
      simp only [wedge2, of_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold f
      ring
    _ = _ := by
      rw [sum_pairs f (by intro i; unfold f; ring), Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp only [wedge2, of_apply, f]
      ring

private def form (α : Z412Alpha) (g : Mat8 ℂ) (i j k l : Fin 8) :=
  let p (a b : Fin 8) (s : Fin 28) := g (lo s) a * g (hi s) b - g (lo s) b * g (hi s) a
  dotProduct (p i j) (wedgeMatrix48 α *ᵥ p k l)

private theorem form_flip (α : Z412Alpha) (g : Mat8 ℂ) (i j k l : Fin 8) :
    form α g j i k l = -form α g i j k l := by
  let p (a b : Fin 8) (s : Fin 28) := g (lo s) a * g (hi s) b - g (lo s) b * g (hi s) a
  have he : p j i = -p i j := by funext t; simp [p]
  change dotProduct (p j i) _ = -dotProduct (p i j) _
  rw [he, neg_dotProduct]

private theorem form_swap (α : Z412Alpha) (g : Mat8 ℂ) (i j k l : Fin 8) :
    form α g k l i j = form α g i j k l := by
  unfold form
  exact (dotProduct_transpose_mulVec (wedgeMatrix48 α) _ _).symm.trans
    (by rw [wedge_symm])

private theorem slots : ∀ (q : Fin 70) (u : Fin 6),
    lo (bridgeSlot q u) = bridgeRowDigit q (![0,0,0,1,1,2] u) ∧
    hi (bridgeSlot q u) = bridgeRowDigit q (![1,2,3,2,3,3] u) := by decide +kernel

private theorem six_terms (f : Fin 6 → Fin 6 → ℂ) :
    (∑ u, oriented u (f u u.rev)) =
      f 0 5 - f 1 4 + f 2 3 + f 3 2 - f 4 1 + f 5 0 := by
  rw [show (∑ u, oriented u (f u u.rev)) = f 0 5 + (-f 1 4 + (f 2 3 + (f 3 2 +
      (-f 4 1 + (f 5 0 + 0))))) from by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]; rfl]
  ring

private theorem middle_aux (g : Mat8 ℂ) (i j k l : Fin 8) (q : Fin 70) :
    let p (a b : Fin 8) (u : Fin 6) :=
      let s := bridgeSlot q u
      g (lo s) a * g (hi s) b - g (lo s) b * g (hi s) a
    (∑ u, oriented u (p i j u * p k l u.rev)) =
      -(∑ u, oriented u (p i k u * p j l u.rev)) := by
  intro p
  rw [six_terms (fun a b => p i j a * p k l b),six_terms (fun a b => p i k a * p j l b)]
  simp only [p, (slots _ _).1, (slots _ _).2]
  norm_num [Matrix.cons_val]
  ring

private theorem form_middle (α : Z412Alpha) (g : Mat8 ℂ) (i j k l : Fin 8) :
    form α g i j k l = -form α g i k j l := by
  simp only [form, wedge_pair_sum, ← Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [← mul_neg, middle_aux g i j k l q]

private theorem form_cols (α : Z412Alpha) (g : Mat8 ℂ) (p q : Fin 28) :
    ((wedge2 g)ᵀ * wedgeMatrix48 α * wedge2 g) p q =
      form α g (lo p) (hi p) (lo q) (hi q) := by
  rw [Matrix.mul_assoc]
  rfl

private theorem form_degenerate (α : Z412Alpha) (g : Mat8 ℂ) (i j k l : Fin 8)
    (h : i = k ∨ i = l ∨ j = k ∨ j = l) : form α g i j k l = 0 := by
  have h1 (a b c : Fin 8) : form α g a b b c = 0 := by
    have hh := form_middle α g a b b c
    exact (mul_eq_zero.mp (show 2 * form α g a b b c = 0 by
      rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hh)).resolve_left (by norm_num)
  rcases h with rfl | rfl | rfl | rfl
  · rw [form_flip α g j i, h1, neg_zero]
  · rw [form_swap α g k i, h1]
  · exact h1 _ _ _
  · rw [form_swap α g k j, form_flip α g j k, form_swap α g i j, h1, neg_zero]

private theorem form_order (α : Z412Alpha) (g : Mat8 ℂ) (a b c d : Fin 8) (u : Fin 6) :
    let i := ![a,a,a,b,b,c]
    let j := ![b,c,d,c,d,d]
    form α g (i u) (j u) (i u.rev) (j u.rev) = oriented u (form α g a b c d) := by
  have h : form α g a d b c = form α g a b c d := by
    rw [form_middle α g a d b c, form_swap α g d c, form_flip α g c d,
      form_swap α g a b, neg_neg]
  fin_cases u
  · rfl
  · exact form_middle α g a c b d
  · exact h
  · exact (form_swap α g a d b c).trans h
  · exact (form_swap α g a c b d).trans (form_middle α g a c b d)
  · exact form_swap α g a b c d

private theorem form_slots (α : Z412Alpha) (g : Mat8 ℂ) (q : Fin 70) (u : Fin 6) :
    let T := (wedge2 g)ᵀ * wedgeMatrix48 α * wedge2 g
    T (bridgeSlot q u) (bridgeSlot q u.rev) =
      oriented u (T (bridgeSlot q 0) (bridgeSlot q 5)) := by
  intro T
  simp only [T, form_cols, (slots _ _).1, (slots _ _).2]
  have he (i : Fin 6) : bridgeRowDigit q (![0,0,0,1,1,2] i) =
      ![bridgeRowDigit q 0,bridgeRowDigit q 0,bridgeRowDigit q 0,
        bridgeRowDigit q 1,bridgeRowDigit q 1,bridgeRowDigit q 2] i := by fin_cases i <;> rfl
  have hf (i : Fin 6) : bridgeRowDigit q (![1,2,3,2,3,3] i) =
      ![bridgeRowDigit q 1,bridgeRowDigit q 2,bridgeRowDigit q 3,
        bridgeRowDigit q 2,bridgeRowDigit q 3,bridgeRowDigit q 3] i := by fin_cases i <;> rfl
  rw [he u,hf u,he u.rev,hf u.rev]
  exact form_order α g (bridgeRowDigit q 0) (bridgeRowDigit q 1)
    (bridgeRowDigit q 2) (bridgeRowDigit q 3) u

/-- Pull back the alternating four-form corresponding to α by the volume pairing.
The complementary four-subset has the reversed lexicographic index. -/
def pull4 {R : Type} [CommRing R] (g : Mat8 R) (α : Fin 70 → R) (q : Fin 70) :=
  epsilon R q.rev * ((wedge2 g)ᵀ * wedgeMatrix48 α * wedge2 g)
    (bridgeSlot q.rev 0) (bridgeSlot q.rev 5)

private theorem wedge_slot (α : Z412Alpha) (i : Fin 70) (u : Fin 6) :
    wedgeMatrix48 α (bridgeSlot i u) (bridgeSlot i u.rev) =
      oriented u (epsilon ℂ i * α i.rev) := by
  obtain ⟨hn,hi,hs⟩ := wedgeCode_pair i u
  rw [wedgeMatrix48_eq_bridgeWedge]
  simp only [bridgeWedge, Matrix.of_apply, Certificates.coefficient, ite_eq_right hn, hi,hs,epsilon,oriented]
  cases complementNegative i <;> by_cases h : u.val = 1 ∨ u.val = 4 <;> simp [h]

private theorem wedge_injective : Function.Injective (wedgeMatrix48 (K := ℂ)) := by
  intro α β h
  funext q
  have he := congrArg (fun M : Matrix (Fin 28) (Fin 28) ℂ =>
    M (bridgeSlot q.rev 0) (bridgeSlot q.rev (0 : Fin 6).rev)) h
  rw [wedge_slot,wedge_slot,Fin.rev_rev] at he
  have hh : epsilon ℂ q.rev ≠ 0 := by unfold epsilon; split <;> simp
  exact mul_left_cancel₀ hh he

theorem wedge_pull4 (g : Mat8 ℂ) (α : Z412Alpha) :
    wedgeMatrix48 (pull4 g α) = (wedge2 g)ᵀ * wedgeMatrix48 α * wedge2 g := by
  ext p q
  by_cases h : wedgeCode p q = 0
  · have ho : ∀ p q : Fin 28, wedgeCode p q = 0 →
        lo p = lo q ∨ lo p = hi q ∨ hi p = lo q ∨ hi p = hi q := by decide +kernel
    rw [form_cols, form_degenerate _ _ _ _ _ _ (ho p q h), wedgeMatrix48_eq_bridgeWedge]
    simp [bridgeWedge,Certificates.coefficient,h]
  · obtain ⟨u,hu⟩ := wedgeCode_support p q h
    generalize (Fin.ofNat 70 (wedgeCode p q % 128 - 1)).rev = i at hu
    change (bridgeSlot i u, bridgeSlot i u.rev) = (p,q) at hu
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hu
    rw [wedge_slot,form_slots, pull4, Fin.rev_rev]
    congr 1
    unfold epsilon
    split <;> simp

/-- On invertible matrices the volume pairing identifies Λ⁴g with the pullback
by the inverse multiplied by the determinant. Orbits below use determinant one. -/
def sl8Wedge4Action (g : Mat8 ℂ) (α : Z412Alpha) : Z412Alpha := g.det • pull4 g⁻¹ α

def sl8Orbit (i : Fin 94) : Set Z412Alpha :=
  {x | ∃ g : Mat8 ℂ, g.det = 1 ∧ sl8Wedge4Action g (z412Rep i) = x}

theorem wedge_action (g : Mat8 ℂ) (α : Z412Alpha) :
    (wedge2 g)ᵀ * wedgeMatrix48 (sl8Wedge4Action g α) * wedge2 g =
      g.det • wedgeMatrix48 α := by
  have he : wedgeMatrix48 (sl8Wedge4Action g α) =
      g.det • wedgeMatrix48 (pull4 g⁻¹ α) := wedgeLin.map_smul _ _
  rw [he, Matrix.mul_smul, Matrix.smul_mul]
  by_cases hg : g.det = 0
  · rw [hg,zero_smul,zero_smul]
  have h : wedge2 g⁻¹ * wedge2 g = 1 := by
    rw [← wedge2_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg),wedge2_one]
  rw [wedge_pull4, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, h,
    transpose_one, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one]

theorem sl8Wedge4Action_one (α : Z412Alpha) : sl8Wedge4Action 1 α = α := by
  apply wedge_injective
  simpa [wedge2_one] using wedge_action 1 α

theorem sl8Wedge4Action_mul (g h : Mat8 ℂ) (α : Z412Alpha) :
    sl8Wedge4Action (g*h) α = sl8Wedge4Action g (sl8Wedge4Action h α) := by
  have he (a : Mat8 ℂ) (x : Z412Alpha) :
      wedgeMatrix48 (sl8Wedge4Action a x) =
        a.det • ((wedge2 a⁻¹)ᵀ * wedgeMatrix48 x * wedge2 a⁻¹) := by
    rw [← wedge_pull4]
    exact wedgeLin.map_smul _ _
  apply wedge_injective
  rw [he,he,he,Matrix.mul_inv_rev,wedge2_mul,Matrix.transpose_mul,Matrix.det_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  simp only [Matrix.mul_assoc]

theorem z412RankLocus_pull (k : Fin 29) (g : Mat8 ℂ) (α : Z412Alpha)
    (h : α ∈ z412RankLocus ℂ k) : pull4 g α ∈ z412RankLocus ℂ k := by
  change (wedgeMatrix48 _).rank ≤ k.val
  rw [wedge_pull4]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans h)

theorem z412RankLocus_smul (k : Fin 29) (a : ℂ) (α : Z412Alpha)
    (h : α ∈ z412RankLocus ℂ k) : a • α ∈ z412RankLocus ℂ k := by
  change (wedgeLin (a • α)).rank ≤ k.val
  rw [map_smul]
  by_cases ha : a = 0
  · simp [ha]
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr ha)]
  exact h

theorem z412RankLocus_action_iff (k : Fin 29) (g : Mat8 ℂ) (hg : g.det = 1)
    (α : Z412Alpha) : sl8Wedge4Action g α ∈ z412RankLocus ℂ k ↔ α ∈ z412RankLocus ℂ k := by
  constructor
  · intro h
    have he : pull4 g (sl8Wedge4Action g α) = α := by
      apply wedge_injective
      rw [wedge_pull4,wedge_action,hg,one_smul]
    exact he ▸ z412RankLocus_pull k g _ h
  · exact fun h => z412RankLocus_smul k _ _ (z412RankLocus_pull k _ _ h)

/-! ## Polynomial families preserve each irreducible component -/

private theorem map_wedge {R : Type} [CommRing R] (f : R →+* ℂ) (α : Fin 70 → R) :
    (wedgeMatrix48 α).map f = wedgeMatrix48 (f ∘ α) := by
  ext i j
  simp only [wedgeMatrix48, Matrix.of_apply, Matrix.map_apply, Certificates.coefficient]
  split_ifs <;> simp

private theorem map_pull {R : Type} [CommRing R] (f : R →+* ℂ) (g : Mat8 R)
    (α : Fin 70 → R) : f ∘ pull4 g α = pull4 (g.map f) (f ∘ α) := by
  have hg : (wedge2 g).map f = wedge2 (g.map f) := by
    ext; simp [wedge2]
  have he (q : Fin 70) : f (epsilon R q) = epsilon ℂ q := by
    unfold epsilon; split <;> simp
  funext q
  simp only [Function.comp_apply, pull4, map_mul, he]
  congr 1
  change (((wedge2 g)ᵀ * wedgeMatrix48 α * wedge2 g).map f) _ _ = _
  rw [Matrix.map_mul,Matrix.map_mul,transpose_map,hg,map_wedge]

private theorem component_path (k : Fin 29) (S : Set Z412Alpha) (hs : component k S)
    (H : Point 1 → Z412Alpha → Z412Alpha)
    (h0 : ∀ x, H 0 x = x)
    (hr : ∀ t x, x ∈ z412RankLocus ℂ k → H t x ∈ z412RankLocus ℂ k)
    (hp : ∀ t, ∃ f : Fin 70 → Ordered.Poly 70, polyMap f = H t)
    (ht : ∀ x, ∃ f : Fin 70 → Ordered.Poly 1, ∀ t, polyMap f t = H t x) :
    ∀ t x, x ∈ S → H t x ∈ S := by
  obtain ⟨P,hP,rfl⟩ := hs
  have : P.IsPrime := hP.1.1
  let U : Set Z412Alpha := {z | ∃ t, ∃ x ∈ zeroLocus ℂ P, H t x = z}
  let Q := vanishingIdeal ℂ U
  have hq : Q ≤ P := by
    nth_rw 1 [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P]
    exact vanishingIdeal_anti_mono fun x hx => ⟨0,x,hx,h0 x⟩
  have hQ : Q.IsPrime := by
    refine ⟨ne_top_of_le_ne_top (Ideal.IsPrime.ne_top inferInstance) hq, ?_⟩
    intro a b hab
    by_cases ha : a ∈ Q
    · exact Or.inl ha
    right
    unfold Q at ha
    rw [mem_vanishingIdeal_iff] at ha
    push Not at ha
    obtain ⟨_,⟨t,x,hx,rfl⟩,ha⟩ := ha
    rintro _ ⟨s,y,hy,rfl⟩
    obtain ⟨f,hf⟩ := ht x
    obtain ⟨g,hg⟩ := ht y
    have hz : aeval f a * aeval g b = 0 := by
      apply MvPolynomial.funext
      intro u
      obtain ⟨p,hp⟩ := hp u
      have hu : aeval p (a*b) ∈ P := by
        rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P]
        intro z hz
        rw [eval_comp,hp]
        exact hab _ ⟨u,z,hz,rfl⟩
      rw [map_mul] at hu
      rw [map_mul,map_zero,← aeval_eq_eval,eval_comp,eval_comp,hf,hg,← hp,← eval_comp,← eval_comp]
      rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hu with hl | hr
      · rw [hx _ hl, zero_mul]
      · rw [hy _ hr, mul_zero]
    have hne : aeval f a ≠ 0 := by
      intro h
      apply ha
      rw [← hf, ← eval_comp,h,map_zero]
    rw [← hg, ← eval_comp,(mul_eq_zero.mp hz).resolve_left hne,map_zero]
  have hi : vanishingIdeal ℂ (z412RankLocus ℂ k) ≤ Q := by
    apply vanishingIdeal_anti_mono
    rintro _ ⟨t,x,hx,rfl⟩
    exact hr _ _ (component_subset _ _ ⟨P,hP,rfl⟩ hx)
  have he : P ≤ Q := hP.2 ⟨hQ,hi⟩ hq
  exact fun t x hx a ha => he ha _ ⟨t,x,hx,rfl⟩

theorem component_smul (k : Fin 29) (S : Set Z412Alpha) (hs : component k S)
    (a : ℂ) (x : Z412Alpha) (hx : x ∈ S) : a • x ∈ S := by
  let H (t : Point 1) (x : Z412Alpha) := (1 - t 0) • x
  have hm := component_path k S hs H (by simp [H])
    (fun _ _ => z412RankLocus_smul _ _ _) (by
      intro t
      exact ⟨fun i => C (1 - t 0) * X i, by funext x i; simp [polyMap,H]⟩)
    (by intro x; exact ⟨fun i => (1-X 0) * C (x i), by intro t; funext i; simp [polyMap,H]⟩)
  simpa [H] using hm (fun _ => 1-a) x hx

theorem component_zero (k : Fin 29) (S : Set Z412Alpha) (hs : component k S) : 0 ∈ S := by
  have hn : S.Nonempty := by
    obtain ⟨P,hP,rfl⟩ := hs
    have : P.IsPrime := hP.1.1
    by_contra he
    apply Ideal.IsPrime.ne_top ‹P.IsPrime›
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P,
      Set.not_nonempty_iff_eq_empty.mp he, vanishingIdeal_empty]
  obtain ⟨x,hx⟩ := hn
  simpa using component_smul k S hs 0 x hx

theorem component_pull (k : Fin 29) (S : Set Z412Alpha) (hs : component k S)
    (g : Mat8 ℂ) (α : Z412Alpha) (hα : α ∈ S) : pull4 g α ∈ S := by
  let G (t : Point 1) : Mat8 ℂ := 1 + t 0 • (g-1)
  let H (t : Point 1) := pull4 (G t)
  have h0 (x : Z412Alpha) : H 0 x = x := by
    apply wedge_injective
    simp [H,G,wedge_pull4,wedge2_one]
  have hp (t : Point 1) : ∃ f : Fin 70 → Ordered.Poly 70, polyMap f = H t := by
    refine ⟨pull4 ((G t).map C) X, ?_⟩
    funext x
    have he : ((G t).map C).map (eval x) = G t := by ext; simp
    change (eval x) ∘ _ = _
    rw [map_pull,he]
    simp [H,Function.comp_def]
  have ht (x : Z412Alpha) : ∃ f : Fin 70 → Ordered.Poly 1, ∀ t, polyMap f t = H t x := by
    let T : Mat8 (Ordered.Poly 1) := 1 + (X 0 : Ordered.Poly 1) • (g-1).map C
    refine ⟨pull4 T (C ∘ x), fun t => ?_⟩
    have he : T.map (eval t) = G t := by
      ext; simp [T,G, Matrix.one_apply]
    change eval t ∘ _ = _
    rw [map_pull,he]
    simp [H,Function.comp_def]
  have hm := component_path k S hs H h0 (fun t => z412RankLocus_pull _ (G t)) hp ht
  simpa [H,G,add_comm] using hm 1 α hα

theorem component_invariant (k : Fin 29) (S : Set Z412Alpha) (i : Fin 94)
    (hs : component k S) (hi : (S ∩ sl8Orbit i).Nonempty) : z412Rep i ∈ S := by
  obtain ⟨_,hx,g,hg,rfl⟩ := hi
  have he : pull4 g (sl8Wedge4Action g (z412Rep i)) = z412Rep i := by
    apply wedge_injective
    rw [wedge_pull4,wedge_action,hg,one_smul]
  exact he ▸ component_pull k S hs g _ hx

/-! ## Independent border rows and columns at orbit 17 -/

private theorem part_sum {ι : Type} {n : ℕ} (s : Finset ι) (x : Point n) (f : ι → Ordered.Poly n) :
    linearPartAt x (∑ i ∈ s, f i) = ∑ i ∈ s, linearPartAt x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linearPartAt]
  | insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, linearPartAt_add, ih]

private theorem linear_jet {n : ℕ} (L : Point n →ₗ[ℂ] ℂ) :
    ∃ f : Ordered.Poly n, (∀ x, eval x f = L x) ∧ ∀ x v, linearPartAt x f v = L v := by
  let b := Pi.basisFun ℂ (Fin n)
  have he (x : Point n) : (∑ i, L (b i) * x i) = L x := by
    conv_rhs => rw [← b.sum_repr x, map_sum]
    simp only [map_smul, Pi.basisFun_repr, b, smul_eq_mul, mul_comm]
  refine ⟨∑ i, C (L (b i)) * X i, fun x => ?_, fun x v => ?_⟩
  · simpa only [map_sum,map_mul,eval_C,eval_X] using he x
  · rw [part_sum,LinearMap.sum_apply]
    simp only [linearPartAt_mul,linearPartAt_X,linearPartAt_C,smul_zero,add_zero,
      LinearMap.smul_apply, aeval_C, Algebra.algebraMap_self_apply, LinearMap.proj_apply,
      smul_eq_mul]
    exact he v

/-- In the expansion along the border row, all terms except the corner
have two factors vanishing at the chosen point. -/
private theorem border_jet {n r : ℕ} (F : Matrix (Fin (r+1)) (Fin (r+1)) (Ordered.Poly n))
    (x v : Point n) (hr : ∀ j, eval x (F 0 j) = 0) (hc : ∀ i, eval x (F i 0) = 0) :
    linearPartAt x F.det v =
      ((F.map (eval x)).submatrix Fin.succ Fin.succ).det * linearPartAt x (F 0 0) v := by
  rw [Matrix.det_succ_row_zero, part_sum,LinearMap.sum_apply,Finset.sum_eq_single (0 : Fin (r+1))]
  · simp only [Fin.val_zero,pow_zero,one_mul,linearPartAt_mul,aeval_eq_eval,hr,
      zero_smul,zero_add,LinearMap.smul_apply,smul_eq_mul,RingHom.map_det,Fin.succAbove_zero]
    rfl
  · intro j _ hj
    have he : eval x (F.submatrix Fin.succ j.succAbove).det = 0 := by
      rw [RingHom.map_det]
      change ((F.submatrix Fin.succ j.succAbove).map (eval x)).det = 0
      obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq hj.symm
      apply Matrix.det_eq_zero_of_column_eq_zero i
      intro k
      rw [Matrix.map_apply, Matrix.submatrix_apply, hi, hc]
    rw [linearPartAt_mul, aeval_eq_eval, map_mul, hr, he, mul_zero, zero_smul,zero_smul,
      zero_add, LinearMap.zero_apply]
  · simp

private def border (K : Matrix (Fin 28) (Fin 14) ℂ) (a : Fin 14 → Fin 28) (i : Fin 14) :
    Matrix (Fin 15) (Fin 28) ℂ :=
  .of (Fin.cons (fun t => K t i) (fun j => Pi.single (a j) 1))

private theorem border_pivot (K : Matrix (Fin 28) (Fin 14) ℂ)
    (a b : Fin 14 → Fin 28) (i j : Fin 14) (W : Matrix (Fin 28) (Fin 28) ℂ) :
    (border K a i * W * (border K b j)ᵀ).submatrix Fin.succ Fin.succ = W.submatrix a b := by
  ext s t
  simp [Matrix.mul_apply, border, Function.swap, Pi.single_apply]

private theorem border_entry (K : Matrix (Fin 28) (Fin 14) ℂ)
    (a b : Fin 14 → Fin 28) (i j : Fin 14) (W : Matrix (Fin 28) (Fin 28) ℂ) :
    (border K a i * W * (border K b j)ᵀ) 0 0 = (Kᵀ * W * K) i j := by
  simp [Matrix.mul_apply,border, Function.swap]

theorem bordered_minor_differential (P : Ideal (Ordered.Poly 70)) [P.IsPrime]
    (hs : zeroLocus ℂ P ⊆ z412RankLocus ℂ 14)
    (a b : Fin 14 → Fin 28) (i j : Fin 14)
    (hk : wedgeMatrix48 (z412Rep orbit17Idx) * z412Orbit17Kernel.map (Int.cast : ℤ → ℂ) = 0) :
    ∃ F ∈ P, ∀ v, linearPartAt (z412Rep orbit17Idx) F v =
      ((wedgeMatrix48 (z412Rep orbit17Idx)).submatrix a b).det * orbit17TangentMap ℂ v i j := by
  let K := z412Orbit17Kernel.map (Int.cast : ℤ → ℂ)
  let A := border K a i
  let B := border K b j
  let p := z412Rep orbit17Idx
  let T (x : Z412Alpha) := A * wedgeMatrix48 x * Bᵀ
  let L (s t : Fin 15) : Z412Alpha →ₗ[ℂ] ℂ := {
    toFun := fun x => (A * wedgeLin x * Bᵀ) s t
    map_add' := by intros; rw [map_add, Matrix.mul_add,Matrix.add_mul, Matrix.add_apply]
    map_smul' := by intros; rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]; rfl }
  choose f hf hd using fun s t => linear_jet (L s t)
  let F := Matrix.of f
  have he (x : Z412Alpha) : F.map (eval x) = T x := Matrix.ext fun s t => hf s t x
  have hcol (u : Fin 28) : (wedgeMatrix48 p * Bᵀ) u 0 = 0 := by
    have h := Matrix.ext_iff.mpr hk u j
    simpa [B,border, Function.swap, Matrix.mul_apply, K, p] using h
  have hrow (u : Fin 28) : (A * wedgeMatrix48 p) 0 u = 0 := by
    have h := Matrix.ext_iff.mpr (congrArg Matrix.transpose hk) i u
    rw [Matrix.transpose_mul,wedge_symm] at h
    simpa [A,border, Matrix.mul_apply,K,p] using h
  refine ⟨F.det, ?_, fun v => ?_⟩
  · rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P]
    intro x hx
    rw [aeval_eq_eval,RingHom.map_det]
    change (F.map (eval x)).det = 0
    rw [he]
    by_contra hn
    have hl : (T x).rank ≤ 14 := (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_right _ _).trans (hs hx))
    rw [Matrix.rank_of_det_ne_zero hn,Fintype.card_fin] at hl
    omega
  · rw [border_jet F p v,he, show (T p).submatrix Fin.succ Fin.succ = _ from border_pivot K a b i j (wedgeMatrix48 p),
      show linearPartAt p (F 0 0) v = T v 0 0 from hd _ _ _ _]
    · exact congrArg (_ * ·) (border_entry K a b i j (wedgeMatrix48 v))
    · intro t
      change F.map (eval p) 0 t = 0
      rw [he]
      unfold T
      rw [Matrix.mul_apply]
      simp [hrow]
    · intro s
      change F.map (eval p) s 0 = 0
      rw [he]
      unfold T
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp [hcol]

theorem bordered_minors (S : Set Z412Alpha) (hs : component 14 S)
    (hp : z412Rep orbit17Idx ∈ S) (hr : (wedgeMatrix48 (z412Rep orbit17Idx)).rank = 14)
    (hk : wedgeMatrix48 (z412Rep orbit17Idx) * z412Orbit17Kernel.map (Int.cast : ℤ → ℂ) = 0) :
    krullDim S ≤ Module.finrank ℂ (LinearMap.ker (orbit17TangentMap ℂ)) := by
  obtain ⟨P,hP,rfl⟩ := hs
  have : P.IsPrime := hP.1.1
  obtain ⟨a,b,_,hab⟩ := exists_minor _ hr.ge
  apply (krullDim_le_zariski_tangent_dim P _ hp).trans
  apply Submodule.finrank_mono
  intro v hv
  rw [LinearMap.mem_ker]
  ext i j
  obtain ⟨F,hF,he⟩ := bordered_minor_differential P
    (component_subset 14 _ ⟨P,hP,rfl⟩) a b i j hk
  exact (mul_eq_zero.mp ((he v).symm.trans (hv F hF))).resolve_left hab


end
end FormalChemResearch.CoupledCluster.Exterior.Reduction
