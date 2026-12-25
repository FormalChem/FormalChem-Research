module

public import FormalChemResearch.CoupledCluster.Exterior.Blocks

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix
namespace FormalChemResearch.CoupledCluster.Exterior.Lie
open Cartan Chart Certificates Reduction Orbit Invariants

noncomputable section
theorem W4_perm (α : Z412Alpha) (u : Fin 4 → Fin 8) (σ : Equiv.Perm (Fin 4)) :
    W4 α (u (σ 0)) (u (σ 1)) (u (σ 2)) (u (σ 3)) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * W4 α (u 0) (u 1) (u 2) (u 3) := by
  have hswap (i j : Fin 4) (hij : i ≠ j) (v : Fin 4 → Fin 8) :
      W4 α (v (Equiv.swap i j 0)) (v (Equiv.swap i j 1)) (v (Equiv.swap i j 2)) (v (Equiv.swap i j 3)) =
        -W4 α (v 0) (v 1) (v 2) (v 3) := by
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    · simpa [Equiv.swap_apply_def] using W4_swap12 α (v 0) (v 1) (v 2) (v 3)
    · calc
        W4 α (v 2) (v 1) (v 0) (v 3) = -W4 α (v 1) (v 2) (v 0) (v 3) := W4_swap12 α _ _ _ _
        _ = W4 α (v 1) (v 0) (v 2) (v 3) := by rw [W4_swap23, neg_neg]
        _ = -W4 α (v 0) (v 1) (v 2) (v 3) := W4_swap12 α _ _ _ _
    · calc
        W4 α (v 3) (v 1) (v 2) (v 0) = -W4 α (v 3) (v 1) (v 0) (v 2) := W4_swap34 α _ _ _ _
        _ = -W4 α (v 0) (v 2) (v 3) (v 1) := by rw [W4_swap_pairs]
        _ = W4 α (v 0) (v 2) (v 1) (v 3) := by rw [W4_swap34, neg_neg]
        _ = -W4 α (v 0) (v 1) (v 2) (v 3) := W4_swap23 α _ _ _ _
    · simpa [Equiv.swap_apply_def] using W4_swap12 α (v 0) (v 1) (v 2) (v 3)
    · simpa [Equiv.swap_apply_def] using W4_swap23 α (v 0) (v 1) (v 2) (v 3)
    · calc
        W4 α (v 0) (v 3) (v 2) (v 1) = -W4 α (v 0) (v 3) (v 1) (v 2) := W4_swap34 α _ _ _ _
        _ = W4 α (v 0) (v 1) (v 3) (v 2) := by rw [W4_swap23, neg_neg]
        _ = -W4 α (v 0) (v 1) (v 2) (v 3) := W4_swap34 α _ _ _ _
    · calc
        W4 α (v 2) (v 1) (v 0) (v 3) = -W4 α (v 1) (v 2) (v 0) (v 3) := W4_swap12 α _ _ _ _
        _ = W4 α (v 1) (v 0) (v 2) (v 3) := by rw [W4_swap23, neg_neg]
        _ = -W4 α (v 0) (v 1) (v 2) (v 3) := W4_swap12 α _ _ _ _
    · simpa [Equiv.swap_apply_def] using W4_swap23 α (v 0) (v 1) (v 2) (v 3)
    · simpa [Equiv.swap_apply_def] using W4_swap34 α (v 0) (v 1) (v 2) (v 3)
    · calc
        W4 α (v 3) (v 1) (v 2) (v 0) = -W4 α (v 3) (v 1) (v 0) (v 2) := W4_swap34 α _ _ _ _
        _ = -W4 α (v 0) (v 2) (v 3) (v 1) := by rw [W4_swap_pairs]
        _ = W4 α (v 0) (v 2) (v 1) (v 3) := by rw [W4_swap34, neg_neg]
        _ = -W4 α (v 0) (v 1) (v 2) (v 3) := W4_swap23 α _ _ _ _
    · calc
        W4 α (v 0) (v 3) (v 2) (v 1) = -W4 α (v 0) (v 3) (v 1) (v 2) := W4_swap34 α _ _ _ _
        _ = W4 α (v 0) (v 1) (v 3) (v 2) := by rw [W4_swap23, neg_neg]
        _ = -W4 α (v 0) (v 1) (v 2) (v 3) := W4_swap34 α _ _ _ _
    · simpa [Equiv.swap_apply_def] using W4_swap34 α (v 0) (v 1) (v 2) (v 3)
  induction σ using Equiv.Perm.swap_induction_on generalizing u with
  | one => simp
  | swap_mul τ i j hij ih =>
    have h1 := ih (u ∘ Equiv.swap i j)
    have h2 := hswap i j hij u
    simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap hij, Units.val_mul, Int.cast_mul,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1 ⊢
    rw [h1, h2]
    ring

def sgn8 (f : Fin 8 → Fin 8) : ℂ :=
  if h : Function.Bijective f then ((Equiv.Perm.sign (Equiv.ofBijective f h) : ℤ) : ℂ) else 0

theorem sgn8_comp_perm (f : Fin 8 → Fin 8) (τ : Equiv.Perm (Fin 8)) :
    sgn8 (f ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) * sgn8 f := by
  unfold sgn8
  by_cases hf : Function.Bijective f
  · have hft : Function.Bijective (f ∘ τ) := hf.comp τ.bijective
    rw [dite_eq_left hft, dite_eq_left hf]
    have heq : Equiv.ofBijective (f ∘ τ) hft = τ.trans (Equiv.ofBijective f hf) := by
      ext i; rfl
    rw [heq]
    change ((Equiv.Perm.sign ((Equiv.ofBijective f hf) * τ) : ℤ) : ℂ) = _
    rw [map_mul, Units.val_mul, Int.cast_mul, mul_comm]
  · have hft : ¬Function.Bijective (f ∘ τ) := fun h => by
      have : f = (f ∘ τ) ∘ τ.symm := by funext i; simp
      exact hf (this ▸ h.comp τ.symm.bijective)
    rw [dite_eq_right hft, dite_eq_right hf, mul_zero]

theorem vandermonde_eq_prod28 (f : Fin 8 → ℤ) :
    (∏ i : Fin 8, ∏ j ∈ Finset.Ioi i, (f j - f i)) =
      ∏ p : Fin 28, (f (hi p) - f (lo p)) := by
  have h1 : (∏ i : Fin 8, ∏ j ∈ Finset.Ioi i, (f j - f i)) =
      ∏ ij ∈ Finset.univ.filter (fun ij : Fin 8 × Fin 8 => ij.1 < ij.2), (f ij.2 - f ij.1) := by
    rw [Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
    congr 1; ext j; simp
  rw [h1]
  symm
  refine Finset.prod_bij (fun p _ => (lo p, hi p)) ?_ ?_ ?_ ?_
  · intro p _; simp [lo_lt_hi p]
  · intro p1 _ p2 _ h
    obtain ⟨hlo, hhi⟩ := Prod.mk.inj h
    rw [← pairIdx28_lo_hi p1, ← pairIdx28_lo_hi p2, hlo, hhi]
  · rintro ⟨i, j⟩ hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    exact ⟨pairIdx28 i j, Finset.mem_univ _, Prod.ext (lo_hi_pairIdx28 i j hij).1 (lo_hi_pairIdx28 i j hij).2⟩
  · intro _ _; rfl

theorem perm_sign_eq_inv_prod (σ : Equiv.Perm (Fin 8)) :
    (Equiv.Perm.sign σ : ℤ) =
      ∏ p : Fin 28, if σ (lo p) < σ (hi p) then (1 : ℤ) else -1 := by
  let v0 : Fin 8 → ℤ := fun i => (i.val : ℤ)
  have hv_sub : Matrix.vandermonde (v0 ∘ σ) = (Matrix.vandermonde v0).submatrix σ id := by
    ext i j; simp [Matrix.vandermonde]
  have hdet_eq : (Matrix.vandermonde (v0 ∘ σ)).det =
      (Equiv.Perm.sign σ : ℤ) * (Matrix.vandermonde v0).det := by
    rw [hv_sub, Matrix.det_permute]; rfl
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, vandermonde_eq_prod28, vandermonde_eq_prod28] at hdet_eq
  let imgPair (p : Fin 28) : Fin 28 :=
    if σ (lo p) < σ (hi p) then pairIdx28 (σ (lo p)) (σ (hi p))
    else pairIdx28 (σ (hi p)) (σ (lo p))
  have himg_lo_hi (p : Fin 28) :
      (σ (lo p) < σ (hi p) → lo (imgPair p) = σ (lo p) ∧ hi (imgPair p) = σ (hi p)) ∧
      (¬σ (lo p) < σ (hi p) → lo (imgPair p) = σ (hi p) ∧ hi (imgPair p) = σ (lo p)) := by
    constructor
    · intro hlt; simpa [imgPair, hlt] using lo_hi_pairIdx28 (σ (lo p)) (σ (hi p)) hlt
    · intro hnot
      have hgt : σ (hi p) < σ (lo p) :=
        lt_of_le_of_ne (not_lt.mp hnot) (fun h => lo_ne_hi p (σ.injective h.symm))
      simpa [imgPair, hnot] using lo_hi_pairIdx28 (σ (hi p)) (σ (lo p)) hgt
  have himg_bij : Function.Bijective imgPair := by
    apply Finite.injective_iff_bijective.mp
    intro p1 p2 heq
    have hset (p : Fin 28) : ({lo (imgPair p), hi (imgPair p)} : Set (Fin 8)) = {σ (lo p), σ (hi p)} := by
      by_cases h : σ (lo p) < σ (hi p)
      · rw [(himg_lo_hi p).1 h |>.1, (himg_lo_hi p).1 h |>.2]
      · rw [(himg_lo_hi p).2 h |>.1, (himg_lo_hi p).2 h |>.2, Set.pair_comm]
    have hset_eq : ({σ (lo p1), σ (hi p1)} : Set (Fin 8)) = {σ (lo p2), σ (hi p2)} := by
      rw [← hset p1, ← hset p2, heq]
    have hmem1 : σ (lo p1) = σ (lo p2) ∨ σ (lo p1) = σ (hi p2) := by
      have := Set.mem_insert (σ (lo p1)) {σ (hi p1)}; rw [hset_eq] at this; exact this
    have hmem2 : σ (hi p1) = σ (lo p2) ∨ σ (hi p1) = σ (hi p2) := by
      have := Set.mem_insert_of_mem (σ (lo p1)) (Set.mem_singleton (σ (hi p1))); rw [hset_eq] at this; exact this
    have h1 : lo p1 = lo p2 ∨ lo p1 = hi p2 := hmem1.imp (fun h => σ.injective h) (fun h => σ.injective h)
    have h2 : hi p1 = lo p2 ∨ hi p1 = hi p2 := hmem2.imp (fun h => σ.injective h) (fun h => σ.injective h)
    have hlt1 := lo_lt_hi p1
    have hlt2 := lo_lt_hi p2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) (lo_ne_hi p1)
    · rw [← pairIdx28_lo_hi p1, ← pairIdx28_lo_hi p2, h1, h2]
    · exact absurd (lt_trans hlt1 (h2 ▸ hlt2)) (not_lt.mpr (le_of_eq h1.symm))
    · exact absurd (h1.trans h2.symm) (lo_ne_hi p1)
  have hfactor : (∏ p : Fin 28, (v0 (σ (hi p)) - v0 (σ (lo p)))) =
      (∏ p : Fin 28, if σ (lo p) < σ (hi p) then (1 : ℤ) else -1) *
        ∏ p : Fin 28, (v0 (hi p) - v0 (lo p)) := by
    have hrew : (∏ p : Fin 28, (v0 (hi p) - v0 (lo p))) =
        ∏ p : Fin 28, (v0 (hi (imgPair p)) - v0 (lo (imgPair p))) := by
      symm
      exact Equiv.prod_comp (Equiv.ofBijective imgPair himg_bij) (fun p => v0 (hi p) - v0 (lo p))
    rw [hrew, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases hlt : σ (lo p) < σ (hi p)
    · rw [ite_eq_left hlt, one_mul, (himg_lo_hi p).1 hlt |>.1, (himg_lo_hi p).1 hlt |>.2]
    · rw [ite_eq_right hlt, (himg_lo_hi p).2 hlt |>.1, (himg_lo_hi p).2 hlt |>.2]; ring
  have hpos : (0 : ℤ) < ∏ p : Fin 28, (v0 (hi p) - v0 (lo p)) := by
    apply Finset.prod_pos
    intro p _
    have hlt : (lo p).val < (hi p).val := lo_lt_hi p
    change (0 : ℤ) < ((hi p).val : ℤ) - ((lo p).val : ℤ)
    omega
  apply mul_right_cancel₀ (ne_of_gt hpos)
  exact hdet_eq.symm.trans hfactor

theorem sgn8_quadDigits (q : Fin 70) : sgn8 (quadDigits q) = epsilon ℂ q := by
  have hbij : ∀ q : Fin 70, Function.Bijective (quadDigits q) := fun q =>
    Finite.injective_iff_bijective.mp ((by unfold Function.Injective; decide +kernel :
      ∀ r : Fin 70, Function.Injective (quadDigits r)) q)
  let σ : Equiv.Perm (Fin 8) := Equiv.ofBijective (quadDigits q) (hbij q)
  have hcheck : ∀ q : Fin 70,
      (List.ofFn fun p : Fin 28 =>
        if quadDigits q (lo p) < quadDigits q (hi p) then (1 : ℤ) else -1).prod = epsilon ℤ q := by
    decide +kernel
  have hZ : (Equiv.Perm.sign σ : ℤ) = epsilon ℤ q := by
    rw [perm_sign_eq_inv_prod σ, ← List.prod_ofFn]
    exact hcheck q
  rw [sgn8, dite_eq_left (hbij q)]
  change ((Equiv.Perm.sign σ : ℤ) : ℂ) = epsilon ℂ q
  rw [hZ]
  unfold epsilon; split <;> simp

theorem bijective_append4 {a0 a1 a2 a3 b0 b1 b2 b3 : Fin 8}
    (h : ([a0, a1, a2, a3, b0, b1, b2, b3] : List (Fin 8)).Nodup) :
    Function.Bijective (Fin.append ![a0, a1, a2, a3] ![b0, b1, b2, b3]) := by
  apply Finite.injective_iff_bijective.mp
  let L : List (Fin 8) := [a0, a1, a2, a3, b0, b1, b2, b3]
  have hget (i : Fin 8) :
      Fin.append ![a0, a1, a2, a3] ![b0, b1, b2, b3] i = L.get ⟨i.val, by simp [L]⟩ := by
    fin_cases i <;> rfl
  intro i j hij
  rw [hget i, hget j, List.Nodup.get_inj_iff h] at hij
  exact Fin.ext (congrArg Fin.val hij)

/-- **Hodge duality on 8-tuples**: for any bijection `Fin.append u v : Fin 8 → Fin 8`,
`W4 β u = sgn8 (Fin.append u v) * C4 β v`. -/
theorem W4_hodge_dual (β : Z412Alpha) (u v : Fin 4 → Fin 8)
    (hbij : Function.Bijective (Fin.append u v)) :
    W4 β (u 0) (u 1) (u 2) (u 3) =
      sgn8 (Fin.append u v) * C4 β (v 0) (v 1) (v 2) (v 3) := by
  let σu : Equiv.Perm (Fin 4) := Tuple.sort u
  let σv : Equiv.Perm (Fin 4) := Tuple.sort v
  have hu_inj : Function.Injective u := fun i j h => by
    have := hbij.1 (show Fin.append u v (Fin.castAdd 4 i) = Fin.append u v (Fin.castAdd 4 j) by
      simpa using h)
    exact Fin.castAdd_injective 4 4 this
  have hv_inj : Function.Injective v := fun i j h => by
    have := hbij.1 (show Fin.append u v (Fin.natAdd 4 i) = Fin.append u v (Fin.natAdd 4 j) by
      rw [Fin.append_right, Fin.append_right]; exact h)
    exact Fin.natAdd_injective 4 4 this
  have hu_strict : StrictMono (u ∘ σu) :=
    (Tuple.monotone_sort u).strictMono_of_injective (hu_inj.comp σu.injective)
  have hv_strict : StrictMono (v ∘ σv) :=
    (Tuple.monotone_sort v).strictMono_of_injective (hv_inj.comp σv.injective)
  -- Identify `u ∘ σu` with `bridgeRowDigit q` for a unique `q : Fin 70`!
  let eu : Fin 4 ↪o Fin 8 := OrderEmbedding.ofStrictMono (u ∘ σu) hu_strict
  obtain ⟨q,hq⟩ := Ordered.Projection.cover (Ordered.quadOfEmb (RelEmbedding.refl _), Ordered.quadOfEmb eu)
  have hqu : u ∘ σu = bridgeRowDigit q := by
    have h1 : Ordered.quadOfEmb (Ordered.Projection.rowEmbedding q) = Ordered.quadOfEmb eu := congrArg Prod.snd hq
    have h2 := congrArg Ordered.quadEmb h1
    rw [Ordered.quadEmb_ofEmb, Ordered.quadEmb_ofEmb] at h2
    funext k
    exact (DFunLike.congr_fun h2 k).symm
  have hqv : v ∘ σv = bridgeRowDigit q.rev := by
    have hdisj : ∀ i j : Fin 4, (u ∘ σu) i ≠ (v ∘ σv) j := fun i j h => by
      have := hbij.1 (show Fin.append u v (Fin.castAdd 4 (σu i)) =
          Fin.append u v (Fin.natAdd 4 (σv j)) by
        rw [Fin.append_left, Fin.append_right]; exact h)
      have : (Fin.castAdd 4 (σu i)).val = (Fin.natAdd 4 (σv j)).val := congrArg Fin.val this
      simp at this; omega
    have hquad_inj : ∀ r : Fin 70, Function.Injective (quadDigits r) := by
      unfold Function.Injective; decide +kernel
    have hset : Finset.univ.image (v ∘ σv) = Finset.univ.image (bridgeRowDigit q.rev) := by
      ext a
      have hcov : ∀ a : Fin 8, (∃ i : Fin 4, bridgeRowDigit q i = a) ∨
          (∃ j : Fin 4, bridgeRowDigit q.rev j = a) := by
        intro a
        obtain ⟨k, hk⟩ := (Finite.injective_iff_bijective.mp (hquad_inj q)).2 a
        revert hk
        refine Fin.addCases (m := 4) (n := 4) (fun i hk => Or.inl ⟨i, ?_⟩) (fun j hk => Or.inr ⟨j, ?_⟩) k
        · simpa [quadDigits] using hk
        · rw [quadDigits, Fin.append_right] at hk; exact hk
      have hdisj_q : ∀ i j : Fin 4, bridgeRowDigit q i ≠ bridgeRowDigit q.rev j := by
        intro i j h
        have := hquad_inj q (show quadDigits q (Fin.castAdd 4 i) = quadDigits q (Fin.natAdd 4 j) by
          rw [quadDigits, Fin.append_left, Fin.append_right]; exact h)
        have : (Fin.castAdd 4 i).val = (Fin.natAdd 4 j).val := congrArg Fin.val this
        simp at this; omega
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        rcases hcov ((v ∘ σv) j) with ⟨i, hi⟩ | ⟨k, hk⟩
        · rw [← hqu] at hi; exact (hdisj i j hi).elim
        · exact ⟨k, hk⟩
      · rintro ⟨k, rfl⟩
        obtain ⟨idx, hidx⟩ := hbij.2 (bridgeRowDigit q.rev k)
        revert hidx
        refine Fin.addCases (m := 4) (n := 4) (fun i hidx => ?_) (fun j hidx => ?_) idx
        · rw [Fin.append_left] at hidx
          have : bridgeRowDigit q (σu.symm i) = bridgeRowDigit q.rev k := by
            rw [← hqu]; simpa using hidx
          exact (hdisj_q _ _ this).elim
        · rw [Fin.append_right] at hidx
          exact ⟨σv.symm j, by simpa using hidx⟩
    let ev : Fin 4 ↪o Fin 8 := OrderEmbedding.ofStrictMono (v ∘ σv) hv_strict
    have hq_emb : Ordered.quadOfEmb ev = Ordered.quadOfEmb (Ordered.Projection.rowEmbedding q.rev) := by
      apply Subtype.ext
      ext a
      have ha := Finset.ext_iff.mp hset a
      simpa [Ordered.quadOfEmb, ev, Ordered.Projection.rowEmbedding, bridgeRowDigit, OrderEmbedding.ofStrictMono] using ha
    have hord := congrArg Ordered.quadEmb hq_emb
    rw [Ordered.quadEmb_ofEmb, Ordered.quadEmb_ofEmb] at hord
    funext k
    exact DFunLike.congr_fun hord k
  -- Combine `σu` and `σv` into a permutation `τ : Equiv.Perm (Fin 8)`
  let τ : Equiv.Perm (Fin 8) :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr σu σv)).trans finSumFinEquiv
  have hτ_append : Fin.append u v ∘ τ = quadDigits q := by
    funext k
    refine Fin.addCases (m := 4) (n := 4) (fun i => ?_) (fun j => ?_) k
    · have h1 : τ (Fin.castAdd 4 i) = Fin.castAdd 4 (σu i) := by
        simp [τ, finSumFinEquiv]
      change Fin.append u v (τ (Fin.castAdd 4 i)) = quadDigits q (Fin.castAdd 4 i)
      rw [h1, Fin.append_left, quadDigits, Fin.append_left, ← hqu]; rfl
    · have h1 : τ (Fin.natAdd 4 j) = Fin.natAdd 4 (σv j) := by
        have hnat : Fin.natAdd 4 j = finSumFinEquiv (Sum.inr j) := by
          simp [finSumFinEquiv]
        have hnat2 : Fin.natAdd 4 (σv j) = finSumFinEquiv (Sum.inr (σv j)) := by
          simp [finSumFinEquiv]
        rw [hnat, hnat2]
        simp [τ]
      change Fin.append u v (τ (Fin.natAdd 4 j)) = quadDigits q (Fin.natAdd 4 j)
      rw [h1, Fin.append_right, quadDigits, Fin.append_right, ← hqv]; rfl
  have hτ_sign : ((Equiv.Perm.sign τ : ℤ) : ℂ) =
      ((Equiv.Perm.sign σu : ℤ) : ℂ) * ((Equiv.Perm.sign σv : ℤ) : ℂ) := by
    have h1 : Equiv.Perm.sign τ = Equiv.Perm.sign (Equiv.sumCongr σu σv) :=
      Equiv.Perm.sign_symm_trans_trans (Equiv.sumCongr σu σv) finSumFinEquiv
    rw [h1, Equiv.Perm.sign_sumCongr, Units.val_mul, Int.cast_mul]
  have hsu2 : ((Equiv.Perm.sign σu : ℤ) : ℂ) * ((Equiv.Perm.sign σu : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hsv2 : ((Equiv.Perm.sign σv : ℤ) : ℂ) * ((Equiv.Perm.sign σv : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hW_q : W4 β (bridgeRowDigit q 0) (bridgeRowDigit q 1) (bridgeRowDigit q 2) (bridgeRowDigit q 3) =
      epsilon ℂ q * β q.rev := by
    have hs : ∀ r : Fin 70, lo (bridgeSlot r 0) = bridgeRowDigit r 0 ∧
        hi (bridgeSlot r 0) = bridgeRowDigit r 1 ∧
        lo (bridgeSlot r 5) = bridgeRowDigit r 2 ∧
        hi (bridgeSlot r 5) = bridgeRowDigit r 3 := by decide +kernel
    obtain ⟨h1, h2, h3, h4⟩ := hs q
    rw [← h1, ← h2, ← h3, ← h4, W4_pair]
    have hpe := pull_entry_self β q.rev
    rw [Fin.rev_rev] at hpe
    have hsq := epsilon_sq (R := ℂ) q
    rw [← one_mul (wedgeMatrix48 β _ _), ← hsq, mul_assoc, hpe]
  have hC_q : C4 β (bridgeRowDigit q.rev 0) (bridgeRowDigit q.rev 1)
      (bridgeRowDigit q.rev 2) (bridgeRowDigit q.rev 3) = β q.rev := by
    have hs : ∀ r : Fin 70, lo (bridgeSlot r 0) = bridgeRowDigit r 0 ∧
        hi (bridgeSlot r 0) = bridgeRowDigit r 1 ∧
        lo (bridgeSlot r 5) = bridgeRowDigit r 2 ∧
        hi (bridgeSlot r 5) = bridgeRowDigit r 3 := by decide +kernel
    obtain ⟨h1, h2, h3, h4⟩ := hs q.rev
    rw [← h1, ← h2, ← h3, ← h4, C4_pair, contractMatrix48]
    have hpe := pull_entry_self (dual4 β) q
    rw [dual4] at hpe
    have hsq := epsilon_sq (R := ℂ) q.rev
    have hrev := epsilon_rev (R := ℂ) q
    rw [← one_mul (wedgeMatrix48 (dual4 β) _ _), ← hsq, mul_assoc, hpe, ← hrev, ← mul_assoc,
      hsq, one_mul]
  have hWu := W4_perm β u σu
  have hCv := W4_perm (dual4 β) v σv
  have hsgn := sgn8_comp_perm (Fin.append u v) τ
  rw [hτ_append, sgn8_quadDigits, hτ_sign] at hsgn
  change W4 β ((u ∘ σu) 0) ((u ∘ σu) 1) ((u ∘ σu) 2) ((u ∘ σu) 3) = _ at hWu
  change C4 β ((v ∘ σv) 0) ((v ∘ σv) 1) ((v ∘ σv) 2) ((v ∘ σv) 3) =
      ((Equiv.Perm.sign σv : ℤ) : ℂ) * C4 β (v 0) (v 1) (v 2) (v 3) at hCv
  rw [hqu, hW_q] at hWu
  rw [hqv, hC_q] at hCv
  have hW_val : W4 β (u 0) (u 1) (u 2) (u 3) =
      ((Equiv.Perm.sign σu : ℤ) : ℂ) * epsilon ℂ q * β q.rev := by
    calc
      W4 β (u 0) (u 1) (u 2) (u 3)
        = (((Equiv.Perm.sign σu : ℤ) : ℂ) * ((Equiv.Perm.sign σu : ℤ) : ℂ)) * W4 β (u 0) (u 1) (u 2) (u 3) := by
            rw [hsu2, one_mul]
      _ = ((Equiv.Perm.sign σu : ℤ) : ℂ) * (((Equiv.Perm.sign σu : ℤ) : ℂ) * W4 β (u 0) (u 1) (u 2) (u 3)) :=
            mul_assoc _ _ _
      _ = ((Equiv.Perm.sign σu : ℤ) : ℂ) * (epsilon ℂ q * β q.rev) := by rw [← hWu]
      _ = ((Equiv.Perm.sign σu : ℤ) : ℂ) * epsilon ℂ q * β q.rev := (mul_assoc _ _ _).symm
  rw [hW_val, hsgn, hCv]
  have hr : ((Equiv.Perm.sign σu : ℤ) : ℂ) *
      (((Equiv.Perm.sign σu : ℤ) : ℂ) * ((Equiv.Perm.sign σv : ℤ) : ℂ) * sgn8 (Fin.append u v)) *
      (((Equiv.Perm.sign σv : ℤ) : ℂ) * C4 β (v 0) (v 1) (v 2) (v 3)) =
      (((Equiv.Perm.sign σu : ℤ) : ℂ) * ((Equiv.Perm.sign σu : ℤ) : ℂ)) *
      (((Equiv.Perm.sign σv : ℤ) : ℂ) * ((Equiv.Perm.sign σv : ℤ) : ℂ)) *
      (sgn8 (Fin.append u v) * C4 β (v 0) (v 1) (v 2) (v 3)) := by ring
  rw [hr, hsu2, hsv2, one_mul, one_mul]

def mixedFour (α β : Z412Alpha) (a b c d : Fin 8) : ℂ :=
    (1 / 2 : ℂ) * ∑ u : Fin 8, ∑ v : Fin 8,
      (C4 α a b u v * W4 β u v c d - C4 β a b u v * W4 α u v c d)

theorem repeated_wedge (y : Z412Alpha) (p q r s : Fin 8)
      (hd : p = q ∨ p = r ∨ p = s ∨ q = r ∨ q = s ∨ r = s) : W4 y p q r s = 0 := by
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [W4]
    · have h1 := W4_swap23 y p q p s
      rw [show W4 y p p q s = 0 by simp [W4]] at h1
      exact neg_eq_zero.mp h1.symm
    · have h1 := W4_swap34 y p q r p
      have h2 := W4_swap23 y p q p r
      have h0 : W4 y p p q r = 0 := by simp [W4]
      linear_combination h1 - h2 + h0
    · have h1 := W4_swap23 y p q q s
      apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
      linear_combination h1
    · have h2 := W4_swap23 y p q q r
      have h3 : W4 y p q q r = 0 := by
        apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num); linear_combination h2
      rw [W4_swap34, h3, neg_zero]
    · simp [W4]

theorem overlap (α β : Z412Alpha) (a b c c' : Fin 8)
      (hab : a ≠ b) (hac : a ≠ c) (hac' : a ≠ c') (hbc : b ≠ c) (hbc' : b ≠ c') (hcc' : c ≠ c') :
      mixedFour α β a c b c = mixedFour α β a c' b c' := by
    let term (x : Fin 8) (uv : Fin 8 × Fin 8) : ℂ :=
      C4 α a x uv.1 uv.2 * W4 β uv.1 uv.2 b x - C4 β a x uv.1 uv.2 * W4 α uv.1 uv.2 b x
    change (1 / 2 : ℂ) * ∑ u : Fin 8, ∑ v : Fin 8, term c (u, v) =
           (1 / 2 : ℂ) * ∑ u : Fin 8, ∑ v : Fin 8, term c' (u, v)
    refine congrArg ((1 / 2 : ℂ) * ·) ?_
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    -- Split `Fin 8 × Fin 8` into:
    -- G1(c): one of `u, v` is `c'` (and the other ∉ `{a, b, c, c'}`) -> matches G1(c') by swapping `c ↔ c'`!
    -- G2: both `u, v ∉ {a, b, c, c'}` and `u ≠ v` -> matches G2 by complement `(u, v) ↦ (u', v')` + swapping `α ↔ β`!
    -- Everything else is 0!
    let S4 : Finset (Fin 8) := Finset.univ.filter fun x => x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ c'
    let G1L : Finset (Fin 8 × Fin 8) :=
      Finset.univ.filter fun uv => (uv.1 = c' ∧ uv.2 ∈ S4) ∨ (uv.2 = c' ∧ uv.1 ∈ S4)
    let G1R : Finset (Fin 8 × Fin 8) :=
      Finset.univ.filter fun uv => (uv.1 = c ∧ uv.2 ∈ S4) ∨ (uv.2 = c ∧ uv.1 ∈ S4)
    let G2 : Finset (Fin 8 × Fin 8) :=
      Finset.univ.filter fun uv => uv.1 ∈ S4 ∧ uv.2 ∈ S4 ∧ uv.1 ≠ uv.2
    have hterm_zero (x y : Fin 8) (hxy : x ≠ y) (hax : a ≠ x) (hbx : b ≠ x) (uv : Fin 8 × Fin 8)
        (hnot : uv.1 = a ∨ uv.1 = b ∨ uv.1 = x ∨ uv.2 = a ∨ uv.2 = b ∨ uv.2 = x ∨ uv.1 = uv.2) :
        term x uv = 0 := by
      have h1 (z1 z2 : Z412Alpha) : C4 z1 a x uv.1 uv.2 * W4 z2 uv.1 uv.2 b x = 0 := by
        rcases hnot with h | h | h | h | h | h | h
        · rw [h, C4, repeated_wedge _ a x a uv.2 (Or.inr (Or.inl rfl)), zero_mul]
        · rw [h, repeated_wedge _ b uv.2 b x (Or.inr (Or.inl rfl)), mul_zero]
        · rw [h, C4, repeated_wedge _ a x x uv.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), zero_mul]
        · rw [h, C4, repeated_wedge _ a x uv.1 a (Or.inr (Or.inr (Or.inl rfl))), zero_mul]
        · rw [h, repeated_wedge _ uv.1 b b x (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), mul_zero]
        · rw [h, C4, repeated_wedge _ a x uv.1 x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), zero_mul]
        · rw [h, C4, repeated_wedge _ a x uv.2 uv.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), zero_mul]
      simp [term, h1]
    have hsplitL : (∑ uv : Fin 8 × Fin 8, term c uv) =
        (∑ uv ∈ G1L, term c uv) + (∑ uv ∈ G2, term c uv) := by
      rw [← Finset.sum_union (by
        rw [Finset.disjoint_filter]
        rintro ⟨u, v⟩ _ (⟨rfl, _⟩ | ⟨rfl, _⟩) ⟨h1, h2, _⟩ <;> simp [S4] at h1 h2)]
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      rintro ⟨u, v⟩ _ hnot
      apply hterm_zero c c' hcc' hac hbc (u, v)
      by_contra hok
      push Not at hok
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hok
      apply hnot
      rw [Finset.mem_union]
      by_cases hu : u = c'
      · exact Or.inl (by simp [G1L, S4, hu, h4, h5, h6, Ne.symm (hu ▸ h7)])
      · by_cases hv : v = c'
        · exact Or.inl (by simp [G1L, S4, hv, h1, h2, h3, hv ▸ h7])
        · exact Or.inr (by simp [G2, S4, h1, h2, h3, hu, h4, h5, h6, hv, h7])
    have hsplitR : (∑ uv : Fin 8 × Fin 8, term c' uv) =
        (∑ uv ∈ G1R, term c' uv) + (∑ uv ∈ G2, term c' uv) := by
      rw [← Finset.sum_union (by
        rw [Finset.disjoint_filter]
        rintro ⟨u, v⟩ _ (⟨rfl, _⟩ | ⟨rfl, _⟩) ⟨h1, h2, _⟩ <;> simp [S4] at h1 h2)]
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      rintro ⟨u, v⟩ _ hnot
      apply hterm_zero c' c hcc'.symm hac' hbc' (u, v)
      by_contra hok
      push Not at hok
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hok
      apply hnot
      rw [Finset.mem_union]
      by_cases hu : u = c
      · exact Or.inl (by simp [G1R, S4, hu, h4, h5, h6, Ne.symm (hu ▸ h7)])
      · by_cases hv : v = c
        · exact Or.inl (by simp [G1R, S4, hv, h1, h2, h3, hv ▸ h7])
        · exact Or.inr (by simp [G2, S4, h1, h2, h3, hu, h4, h5, h6, hv, h7])
    rw [hsplitL, hsplitR]
    refine congrArg₂ (· + ·) ?_ ?_
    · -- Group 1: `∑ uv ∈ G1L, term c uv = ∑ uv ∈ G1R, term c' uv` by replacing `c' ↔ c`!
      let swapCC (uv : Fin 8 × Fin 8) : Fin 8 × Fin 8 :=
        (Equiv.swap c c' uv.1, Equiv.swap c c' uv.2)
      refine Finset.sum_bij (fun uv _ => swapCC uv) ?_ ?_ ?_ ?_
      · rintro ⟨u, v⟩ huv
        simp only [G1L, G1R, S4, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
        rcases huv with ⟨rfl, h1, h2, h3, h4⟩ | ⟨rfl, h1, h2, h3, h4⟩
        · exact Or.inl ⟨by simp [swapCC], by
            simp [swapCC, Equiv.swap_apply_of_ne_of_ne h3 h4, h1, h2, h3, h4]⟩
        · exact Or.inr ⟨by simp [swapCC], by
            simp [swapCC, Equiv.swap_apply_of_ne_of_ne h3 h4, h1, h2, h3, h4]⟩
      · intro uv1 _ uv2 _ h
        simp only [swapCC, Prod.mk.injEq] at h
        exact Prod.ext ((Equiv.swap c c').injective h.1) ((Equiv.swap c c').injective h.2)
      · rintro ⟨u, v⟩ huv
        refine ⟨swapCC (u, v), ?_, by simp [swapCC]⟩
        simp only [G1L, G1R, S4, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
        rcases huv with ⟨rfl, h1, h2, h3, h4⟩ | ⟨rfl, h1, h2, h3, h4⟩
        · exact Or.inl ⟨by simp [swapCC], by
            simp [swapCC, Equiv.swap_apply_of_ne_of_ne h3 h4, h1, h2, h3, h4]⟩
        · exact Or.inr ⟨by simp [swapCC], by
            simp [swapCC, Equiv.swap_apply_of_ne_of_ne h3 h4, h1, h2, h3, h4]⟩
      · rintro ⟨u, v⟩ huv
        simp only [G1L, S4, Finset.mem_filter, Finset.mem_univ, true_and] at huv
        rcases huv with ⟨hu, _, _, h3, h4⟩ | ⟨hv, _, _, h3, h4⟩
        · rw [hu]
          simp only [swapCC, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h3 h4, term]
          have hpair (z1 z2 : Z412Alpha) :
              C4 z1 a c c' v * W4 z2 c' v b c = C4 z1 a c' c v * W4 z2 c v b c' := by
            have h1 : C4 z1 a c c' v = -C4 z1 a c' c v := by
              have hw := W4_swap23 (dual4 z1) a c c' v
              change C4 z1 a c' c v = -C4 z1 a c c' v at hw
              rw [hw, neg_neg]
            have h2 : W4 z2 c' v b c = -W4 z2 c v b c' := by
              have hp := W4_perm z2 ![c, v, b, c'] (Equiv.swap 0 3)
              have hs0 : Equiv.swap (0 : Fin 4) 3 0 = 3 := by decide
              have hs1 : Equiv.swap (0 : Fin 4) 3 1 = 1 := by decide
              have hs2 : Equiv.swap (0 : Fin 4) 3 2 = 2 := by decide
              have hs3 : Equiv.swap (0 : Fin 4) 3 3 = 0 := by decide
              rw [hs0, hs1, hs2, hs3] at hp
              simp only [Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 3),
                Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hp
              exact hp
            rw [h1, h2]; ring
          rw [hpair α β, hpair β α]
        · rw [hv]
          simp only [swapCC, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h3 h4, term]
          have hpair (z1 z2 : Z412Alpha) :
              C4 z1 a c u c' * W4 z2 u c' b c = C4 z1 a c' u c * W4 z2 u c b c' := by
            have h1 : C4 z1 a c u c' = -C4 z1 a c' u c := by
              have hp := W4_perm (dual4 z1) ![a, c', u, c] (Equiv.swap 1 3)
              have hs0 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by decide
              have hs1 : Equiv.swap (1 : Fin 4) 3 1 = 3 := by decide
              have hs2 : Equiv.swap (1 : Fin 4) 3 2 = 2 := by decide
              have hs3 : Equiv.swap (1 : Fin 4) 3 3 = 1 := by decide
              rw [hs0, hs1, hs2, hs3] at hp
              simp only [Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3),
                Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hp
              exact hp
            have h2 : W4 z2 u c' b c = -W4 z2 u c b c' := by
              have hp := W4_perm z2 ![u, c, b, c'] (Equiv.swap 1 3)
              have hs0 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by decide
              have hs1 : Equiv.swap (1 : Fin 4) 3 1 = 3 := by decide
              have hs2 : Equiv.swap (1 : Fin 4) 3 2 = 2 := by decide
              have hs3 : Equiv.swap (1 : Fin 4) 3 3 = 1 := by decide
              rw [hs0, hs1, hs2, hs3] at hp
              simp only [Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3),
                Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hp
              exact hp
            rw [h1, h2]; ring
          rw [hpair α β, hpair β α]
    · -- Group 2: `∑ uv ∈ G2, term c uv = ∑ uv ∈ G2, term c' uv` by complement `(u, v) ↦ (u', v')`!
      let compUV (uv : Fin 8 × Fin 8) : Fin 8 × Fin 8 :=
        let rem := (List.finRange 8).filter fun x =>
          x != a && x != b && x != c && x != c' && x != uv.1 && x != uv.2
        match rem with
        | [x, y] => if uv.1 < uv.2 then (x, y) else (y, x)
        | _ => uv
      have hcomp2 : ∀ uv ∈ G2,
          compUV uv ∈ G2 ∧ compUV (compUV uv) = uv ∧
          let u := uv.1; let v := uv.2; let u' := (compUV uv).1; let v' := (compUV uv).2
          Function.Bijective (Fin.append ![u, v, b, c] ![a, c', u', v']) ∧
          Function.Bijective (Fin.append ![u', v', b, c'] ![a, c, u, v]) ∧
          sgn8 (Fin.append ![u, v, b, c] ![a, c', u', v']) =
            -sgn8 (Fin.append ![u', v', b, c'] ![a, c, u, v]) := by
        intro ⟨u, v⟩ huv
        simp only [G2, S4, Finset.mem_filter, Finset.mem_univ, true_and] at huv
        obtain ⟨⟨hua, hub, huc, huc'⟩, ⟨hva, hvb, hvc, hvc'⟩, huv_ne⟩ := huv
        have hrem_card : ((Finset.univ : Finset (Fin 8)).filter fun x =>
            x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ c' ∧ x ≠ u ∧ x ≠ v).card = 2 := by
          let T : Finset (Fin 8) := {a, b, c, c', u, v}
          have hTcard : T.card = 6 := by
            simp [T, hab, hac, hac', hbc, hbc', hcc', hua.symm, hub.symm, huc.symm, huc'.symm,
              hva.symm, hvb.symm, hvc.symm, hvc'.symm, huv_ne]
          have hfilt : (Finset.univ.filter fun x : Fin 8 =>
              x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ c' ∧ x ≠ u ∧ x ≠ v) = Finset.univ \ T := by
            ext x; simp [T]
          rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hTcard]
        let remL := (List.finRange 8).filter fun x =>
          x != a && x != b && x != c && x != c' && x != u && x != v
        have hrem_nodup : remL.Nodup := (List.nodup_finRange 8).filter _
        have hrem_len : remL.length = 2 := by
          have hto : remL.toFinset = (Finset.univ.filter fun x : Fin 8 =>
              x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ c' ∧ x ≠ u ∧ x ≠ v) := by
            ext x; simp [remL, and_assoc]
          rw [← List.toFinset_card_of_nodup hrem_nodup, hto, hrem_card]
        obtain ⟨x, y, hrem_eq⟩ : ∃ x y : Fin 8, remL = [x, y] := by
          rcases remL with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hrem_len
          exact ⟨x, y, rfl⟩
        have hx_mem : x ∈ remL := by rw [hrem_eq]; simp
        have hy_mem : y ∈ remL := by rw [hrem_eq]; simp
        have hxy_ne : x ≠ y := by
          rw [hrem_eq, List.nodup_cons] at hrem_nodup
          exact fun h => hrem_nodup.1 (by simp [h])
        have hxy_lt : x < y := by
          have hsorted : remL.Pairwise (· < ·) := (List.pairwise_lt_finRange 8).filter _
          rw [hrem_eq, List.pairwise_cons] at hsorted
          exact hsorted.1 y (by simp)
        simp only [remL, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
          bne_iff_ne] at hx_mem hy_mem
        obtain ⟨⟨⟨⟨⟨hxa, hxb⟩, hxc⟩, hxc'⟩, hxu⟩, hxv⟩ := hx_mem
        obtain ⟨⟨⟨⟨⟨hya, hyb⟩, hyc⟩, hyc'⟩, hyu⟩, hyv⟩ := hy_mem
        have hcomp_val : compUV (u, v) = if u < v then (x, y) else (y, x) := by
          simp only [compUV]; change (match remL with | [x, y] => _ | _ => _) = _; rw [hrem_eq]
        let u' := (compUV (u, v)).1
        let v' := (compUV (u, v)).2
        have hu'_v'_pair : (u', v') = if u < v then (x, y) else (y, x) := hcomp_val
        have hu'_v'_set : ({u', v'} : Set (Fin 8)) = {x, y} := by
          by_cases hlt : u < v
          · rw [ite_eq_left hlt] at hu'_v'_pair
            obtain ⟨hu'e, hv'e⟩ := Prod.mk.inj hu'_v'_pair; rw [hu'e, hv'e]
          · rw [ite_eq_right hlt] at hu'_v'_pair
            obtain ⟨hu'e, hv'e⟩ := Prod.mk.inj hu'_v'_pair; rw [hu'e, hv'e]; exact Set.pair_comm y x
        have hu'_ne_v' : u' ≠ v' := by
          by_cases hlt : u < v
          · rw [ite_eq_left hlt] at hu'_v'_pair
            obtain ⟨hu'e, hv'e⟩ := Prod.mk.inj hu'_v'_pair; rw [hu'e, hv'e]; exact hxy_ne
          · rw [ite_eq_right hlt] at hu'_v'_pair
            obtain ⟨hu'e, hv'e⟩ := Prod.mk.inj hu'_v'_pair; rw [hu'e, hv'e]; exact hxy_ne.symm
        have hu'_props : u' ≠ a ∧ u' ≠ b ∧ u' ≠ c ∧ u' ≠ c' ∧ u' ≠ u ∧ u' ≠ v := by
          have : u' = x ∨ u' = y := by
            have := Set.mem_insert u' {v'}; rw [hu'_v'_set] at this; exact this
          rcases this with rfl | rfl <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
        have hv'_props : v' ≠ a ∧ v' ≠ b ∧ v' ≠ c ∧ v' ≠ c' ∧ v' ≠ u ∧ v' ≠ v := by
          have : v' = x ∨ v' = y := by
            have := Set.mem_insert_of_mem u' (Set.mem_singleton v'); rw [hu'_v'_set] at this; exact this
          rcases this with rfl | rfl <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
        have hmemG2' : compUV (u, v) ∈ G2 := by
          simp only [G2, S4, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨hu'_props.1, hu'_props.2.1, hu'_props.2.2.1, hu'_props.2.2.2.1⟩,
                 ⟨hv'_props.1, hv'_props.2.1, hv'_props.2.2.1, hv'_props.2.2.2.1⟩, hu'_ne_v'⟩
        have hbij1 : Function.Bijective (Fin.append ![u, v, b, c] ![a, c', u', v']) := by
          apply bijective_append4
          simp [hab, hac, hac', hbc, hbc', hcc', hua, hub, huc, huc', hva, hvb, hvc, hvc', huv_ne,
            hu'_ne_v', hu'_props.1, hu'_props.2.1, hu'_props.2.2.1, hu'_props.2.2.2.1,
            hu'_props.2.2.2.2.1, hu'_props.2.2.2.2.2, hv'_props.1, hv'_props.2.1, hv'_props.2.2.1,
            hv'_props.2.2.2.1, hv'_props.2.2.2.2.1, hv'_props.2.2.2.2.2, Ne.symm]
        -- The two 8-tuples differ by the ODD permutation `(0 6)(1 7)(3 5)`!
        let τ : Equiv.Perm (Fin 8) := Equiv.swap 0 6 * Equiv.swap 1 7 * Equiv.swap 3 5
        have hτ_eq : Fin.append ![u, v, b, c] ![a, c', u', v'] ∘ τ =
            Fin.append ![u', v', b, c'] ![a, c, u, v] := by
          funext i; fin_cases i <;> rfl
        have hτ_sign : ((Equiv.Perm.sign τ : ℤ) : ℂ) = -1 := by
          simp [τ, Equiv.Perm.sign_mul,
            Equiv.Perm.sign_swap (by decide : (0 : Fin 8) ≠ 6),
            Equiv.Perm.sign_swap (by decide : (1 : Fin 8) ≠ 7),
            Equiv.Perm.sign_swap (by decide : (3 : Fin 8) ≠ 5)]
        have hbij2 : Function.Bijective (Fin.append ![u', v', b, c'] ![a, c, u, v]) :=
          hτ_eq ▸ hbij1.comp τ.bijective
        have hsgn_eq : sgn8 (Fin.append ![u, v, b, c] ![a, c', u', v']) =
            -sgn8 (Fin.append ![u', v', b, c'] ![a, c, u, v]) := by
          rw [← hτ_eq, sgn8_comp_perm, hτ_sign]; ring
        have hinv : compUV (compUV (u, v)) = (u, v) := by
          let remL2 := (List.finRange 8).filter fun z =>
            z != a && z != b && z != c && z != c' && z != u' && z != v'
          have hrem2_eq : remL2 = if u < v then [u, v] else [v, u] := by
            have hmem2 (z : Fin 8) : z ∈ remL2 ↔ z = u ∨ z = v := by
              simp only [remL2, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
                bne_iff_ne]
              constructor
              · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
                obtain ⟨k, hk⟩ := hbij1.2 z
                fin_cases k <;> simp only [Fin.append, Fin.addCases] at hk
                · exact Or.inl hk.symm
                · exact Or.inr hk.symm
                · exact (h2 hk.symm).elim
                · exact (h3 hk.symm).elim
                · exact (h1 hk.symm).elim
                · exact (h4 hk.symm).elim
                · exact (h5 hk.symm).elim
                · exact (h6 hk.symm).elim
              · rintro (rfl | rfl)
                · exact ⟨⟨⟨⟨⟨hua, hub⟩, huc⟩, huc'⟩, hu'_props.2.2.2.2.1.symm⟩, hv'_props.2.2.2.2.1.symm⟩
                · exact ⟨⟨⟨⟨⟨hva, hvb⟩, hvc⟩, hvc'⟩, hu'_props.2.2.2.2.2.symm⟩, hv'_props.2.2.2.2.2.symm⟩
            have hnodup2 : remL2.Nodup := (List.nodup_finRange 8).filter _
            have hsort2 : remL2.Pairwise (· < ·) := (List.pairwise_lt_finRange 8).filter _
            have hto2 : remL2.toFinset = ({u, v} : Finset (Fin 8)) := by ext z; simp [hmem2]
            have hlen2 : remL2.length = 2 := by
              rw [← List.toFinset_card_of_nodup hnodup2, hto2, Finset.card_pair huv_ne]
            rcases hremL2 : remL2 with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩
            · simp [hremL2] at hlen2
            · simp [hremL2] at hlen2
            · rw [hremL2] at hsort2 hmem2
              have hp12 : p1 < p2 := (List.pairwise_cons.mp hsort2).1 p2 (by simp)
              have hp1 : p1 = u ∨ p1 = v := (hmem2 p1).mp (by simp)
              have hp2 : p2 = u ∨ p2 = v := (hmem2 p2).mp (by simp)
              split_ifs with hlt
              · rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl <;> first | rfl | omega
              · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) huv_ne.symm
                rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl <;> first | rfl | omega
            · simp [hremL2] at hlen2
          change compUV (u', v') = (u, v)
          have hu'v'_iff : u' < v' ↔ u < v := by
            by_cases hlt : u < v
            · rw [ite_eq_left hlt] at hu'_v'_pair
              obtain ⟨hu'e, hv'e⟩ := Prod.mk.inj hu'_v'_pair; rw [hu'e, hv'e]; simp [hlt, hxy_lt]
            · rw [ite_eq_right hlt] at hu'_v'_pair
              obtain ⟨hu'e, hv'e⟩ := Prod.mk.inj hu'_v'_pair; rw [hu'e, hv'e]
              simp [hlt, not_lt.mpr (le_of_lt hxy_lt)]
          have hstep : compUV (u', v') =
              if u < v then (if u' < v' then (u, v) else (v, u))
              else (if u' < v' then (v, u) else (u, v)) := by
            dsimp only [compUV]
            have hrem2_def : List.filter
                (fun z => z != a && z != b && z != c && z != c' && z != u' && z != v')
                (List.finRange 8) = if u < v then [u, v] else [v, u] := hrem2_eq
            rw [hrem2_def]
            split_ifs <;> rfl
          rw [hstep]
          by_cases hlt : u < v
          · simp [hlt, hu'v'_iff.mpr hlt]
          · simp [hlt, mt hu'v'_iff.mp hlt]
        exact ⟨hmemG2', hinv, hbij1, hbij2, hsgn_eq⟩
      refine Finset.sum_bij (fun uv _ => compUV uv) ?_ ?_ ?_ ?_
      · intro uv huv; exact (hcomp2 uv huv).1
      · intro uv1 h1 uv2 h2 heq
        rw [← (hcomp2 uv1 h1).2.1, ← (hcomp2 uv2 h2).2.1, heq]
      · intro uv huv
        exact ⟨compUV uv, (hcomp2 uv huv).1, (hcomp2 uv huv).2.1⟩
      · intro uv huv
        obtain ⟨_, _, hbij1, hbij2, hsgn_eq⟩ := hcomp2 uv huv
        have h1β := W4_hodge_dual β ![uv.1, uv.2, b, c] ![a, c', (compUV uv).1, (compUV uv).2] hbij1
        have h1α := W4_hodge_dual α ![uv.1, uv.2, b, c] ![a, c', (compUV uv).1, (compUV uv).2] hbij1
        have h2α := W4_hodge_dual α ![(compUV uv).1, (compUV uv).2, b, c'] ![a, c, uv.1, uv.2] hbij2
        have h2β := W4_hodge_dual β ![(compUV uv).1, (compUV uv).2, b, c'] ![a, c, uv.1, uv.2] hbij2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1β h1α h2α h2β
        dsimp only [term]
        rw [h1β, h1α, h2α, h2β, hsgn_eq]
        ring

end
end FormalChemResearch.CoupledCluster.Exterior.Lie
