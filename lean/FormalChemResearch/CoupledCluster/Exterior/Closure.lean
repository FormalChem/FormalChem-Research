module

public import FormalChemResearch.CoupledCluster.Exterior.Hodge

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix
namespace FormalChemResearch.CoupledCluster.Exterior.Lie
open Cartan Chart Certificates Reduction Orbit Invariants

noncomputable section
set_option maxHeartbeats 5000000 in
/-- Exact `[g_1, g_1] → g_0` closure identity on the upper-left `28 × 28` block. -/
theorem dWedge2_bracket11 (α β : Z412Alpha) :
    dWedge2 (bracket11 α β) =
      contractMatrix48 α * wedgeMatrix48 β - contractMatrix48 β * wedgeMatrix48 α := by
  let M : Matrix (Fin 28) (Fin 28) ℂ :=
    contractMatrix48 α * wedgeMatrix48 β - contractMatrix48 β * wedgeMatrix48 α
  -- Helper: `(C α * W β) p q = (1/2) * ∑ x, ∑ y, C4 α (lo p) (hi p) x y * W4 β x y (lo q) (hi q)`
  have hCW_sum (x y : Z412Alpha) (a b c d : Fin 8) (hab : a < b) (hcd : c < d) :
      (contractMatrix48 x * wedgeMatrix48 y) (pairIdx28 a b) (pairIdx28 c d) =
        (1 / 2 : ℂ) * ∑ u : Fin 8, ∑ v : Fin 8, C4 x a b u v * W4 y u v c d := by
    have hdiag (u : Fin 8) : C4 x a b u u * W4 y u u c d = 0 := by
      have : C4 x a b u u = 0 := by simp [C4, W4]
      rw [this, zero_mul]
    rw [sum_pairs twoUnitC (fun u v => C4 x a b u v * W4 y u v c d) hdiag, Matrix.mul_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hswap : C4 x a b (hi k) (lo k) * W4 y (hi k) (lo k) c d =
        C4 x a b (lo k) (hi k) * W4 y (lo k) (hi k) c d := by
      rw [C4, W4_swap34 (dual4 x), W4_swap12 y, ← C4]; ring
    rw [hswap, ← C4_pair x (pairIdx28 a b) k, ← W4_pair y k (pairIdx28 c d),
      (lo_hi_pairIdx28 a b hab).1, (lo_hi_pairIdx28 a b hab).2,
      (lo_hi_pairIdx28 c d hcd).1, (lo_hi_pairIdx28 c d hcd).2]
    ring
  -- Helper: alternating 4-entry `M4 a b c d := (1/2) ∑ u v, (C4 α a b u v * W4 β u v c d - C4 β a b u v * W4 α u v c d)`
  let M4 (a b c d : Fin 8) : ℂ :=
    (1 / 2 : ℂ) * ∑ u : Fin 8, ∑ v : Fin 8,
      (C4 α a b u v * W4 β u v c d - C4 β a b u v * W4 α u v c d)
  have hM_eq (p q : Fin 28) : M p q = M4 (lo p) (hi p) (lo q) (hi q) := by
    rw [← pairIdx28_lo_hi p, ← pairIdx28_lo_hi q]
    simp only [M, M4, Matrix.sub_apply, hCW_sum _ _ _ _ _ _ (lo_lt_hi p) (lo_lt_hi q),
      Finset.sum_sub_distrib, mul_sub]
    simp only [pairIdx28_lo_hi]
  have hM4_swap12 (a b c d : Fin 8) : M4 b a c d = -M4 a b c d := by
    dsimp only [M4]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    refine congrArg ((1 / 2 : ℂ) * ·) (Finset.sum_congr rfl fun u _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [C4, C4, C4, C4, W4_swap12 (dual4 α) a b u v, W4_swap12 (dual4 β) a b u v]; ring
  have hM4_swap34 (a b c d : Fin 8) : M4 a b d c = -M4 a b c d := by
    dsimp only [M4]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    refine congrArg ((1 / 2 : ℂ) * ·) (Finset.sum_congr rfl fun u _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [W4_swap34 β u v c d, W4_swap34 α u v c d]; ring
  have hW4_dup (y : Z412Alpha) (p q r s : Fin 8)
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
  -- Core Levi-Civita identity: for any 4 distinct indices `a, b, c, d`, `M4 a b c d = 0`!
  have hM4_disjoint (a b c d : Fin 8)
      (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
      M4 a b c d = 0 := by
    let S4 : Finset (Fin 8) := Finset.univ.filter fun x => x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d
    have hzero_out (x y : Z412Alpha) (u v : Fin 8) (h : ¬(u ∈ S4 ∧ v ∈ S4 ∧ u ≠ v)) :
        C4 x a b u v * W4 y u v c d = 0 := by
      simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at h
      rcases h with (h | h | h | h) | (h | h | h | h) | h
      · rw [h, C4, hW4_dup _ a b a v (Or.inr (Or.inl rfl)), zero_mul]
      · rw [h, C4, hW4_dup _ a b b v (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), zero_mul]
      · rw [h, hW4_dup _ c v c d (Or.inr (Or.inl rfl)), mul_zero]
      · rw [h, hW4_dup _ d v c d (Or.inr (Or.inr (Or.inl rfl))), mul_zero]
      · rw [h, C4, hW4_dup _ a b u a (Or.inr (Or.inr (Or.inl rfl))), zero_mul]
      · rw [h, C4, hW4_dup _ a b u b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), zero_mul]
      · rw [h, hW4_dup _ u c c d (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), mul_zero]
      · rw [h, hW4_dup _ u d c d (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), mul_zero]
      · rw [h, C4, hW4_dup _ a b v v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), zero_mul]
    -- Show `S4` has cardinality 4, so every distinct ordered pair `(u, v)` in `S4` has a unique
    -- complementary pair `(u', v')` (ordered `u' < v'` when `u < v`, or reversed when `u > v`).
    let P : Finset (Fin 8 × Fin 8) :=
      Finset.univ.filter fun uv => uv.1 ∈ S4 ∧ uv.2 ∈ S4 ∧ uv.1 ≠ uv.2
    -- Define the involution `invP` on `P`: send `(u, v)` to `(u', v')` where `{u', v'} = S4 \ {u, v}`
    -- with `u' < v'` iff `u < v`.
    let compUV (uv : Fin 8 × Fin 8) : Fin 8 × Fin 8 :=
      let rem := (List.finRange 8).filter fun x =>
        x != a && x != b && x != c && x != d && x != uv.1 && x != uv.2
      match rem with
      | [x, y] => if uv.1 < uv.2 then (x, y) else (y, x)
      | _ => uv
    have hcomp_prop : ∀ uv ∈ P,
        compUV uv ∈ P ∧ compUV (compUV uv) = uv ∧
        let u := uv.1; let v := uv.2; let u' := (compUV uv).1; let v' := (compUV uv).2
        Function.Bijective (Fin.append ![u, v, c, d] ![a, b, u', v']) ∧
        Function.Bijective (Fin.append ![u', v', c, d] ![a, b, u, v]) ∧
        sgn8 (Fin.append ![u, v, c, d] ![a, b, u', v']) =
          sgn8 (Fin.append ![u', v', c, d] ![a, b, u, v]) := by
      intro ⟨u, v⟩ huv
      simp only [P, S4, Finset.mem_filter, Finset.mem_univ, true_and] at huv
      obtain ⟨⟨hua, hub, huc, hud⟩, ⟨hva, hvb, hvc, hvd⟩, huv_ne⟩ := huv
      have hrem_card : ((Finset.univ : Finset (Fin 8)).filter fun x =>
          x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ u ∧ x ≠ v).card = 2 := by
        let T : Finset (Fin 8) := {a, b, c, d, u, v}
        have hTcard : T.card = 6 := by
          simp [T, hab, hac, had, hbc, hbd, hcd, hua.symm, hub.symm, huc.symm, hud.symm,
            hva.symm, hvb.symm, hvc.symm, hvd.symm, huv_ne]
        have hfilt : (Finset.univ.filter fun x : Fin 8 =>
            x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ u ∧ x ≠ v) = Finset.univ \ T := by
          ext x; simp [T]
        rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hTcard]
      let remL := (List.finRange 8).filter fun x =>
        x != a && x != b && x != c && x != d && x != u && x != v
      have hrem_nodup : remL.Nodup := (List.nodup_finRange 8).filter _
      have hrem_len : remL.length = 2 := by
        have hto : remL.toFinset = (Finset.univ.filter fun x : Fin 8 =>
            x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ u ∧ x ≠ v) := by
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
        have hsorted : remL.Pairwise (· < ·) :=
          (List.pairwise_lt_finRange 8).filter _
        rw [hrem_eq, List.pairwise_cons] at hsorted
        exact hsorted.1 y (by simp)
      simp only [remL, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        bne_iff_ne] at hx_mem hy_mem
      obtain ⟨⟨⟨⟨⟨hxa, hxb⟩, hxc⟩, hxd⟩, hxu⟩, hxv⟩ := hx_mem
      obtain ⟨⟨⟨⟨⟨hya, hyb⟩, hyc⟩, hyd⟩, hyu⟩, hyv⟩ := hy_mem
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
      have hu'_props : u' ≠ a ∧ u' ≠ b ∧ u' ≠ c ∧ u' ≠ d ∧ u' ≠ u ∧ u' ≠ v := by
        have : u' = x ∨ u' = y := by
          have := Set.mem_insert u' {v'}; rw [hu'_v'_set] at this; exact this
        rcases this with rfl | rfl <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
      have hv'_props : v' ≠ a ∧ v' ≠ b ∧ v' ≠ c ∧ v' ≠ d ∧ v' ≠ u ∧ v' ≠ v := by
        have : v' = x ∨ v' = y := by
          have := Set.mem_insert_of_mem u' (Set.mem_singleton v'); rw [hu'_v'_set] at this; exact this
        rcases this with rfl | rfl <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
      have hmemP' : compUV (u, v) ∈ P := by
        simp only [P, S4, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hu'_props.1, hu'_props.2.1, hu'_props.2.2.1, hu'_props.2.2.2.1⟩,
               ⟨hv'_props.1, hv'_props.2.1, hv'_props.2.2.1, hv'_props.2.2.2.1⟩, hu'_ne_v'⟩
      have hbij1 : Function.Bijective (Fin.append ![u, v, c, d] ![a, b, u', v']) := by
        apply bijective_append4
        simp [hab, hac, had, hbc, hbd, hcd, hua, hub, huc, hud, hva, hvb, hvc, hvd, huv_ne,
          hu'_ne_v', hu'_props.1, hu'_props.2.1, hu'_props.2.2.1, hu'_props.2.2.2.1,
          hu'_props.2.2.2.2.1, hu'_props.2.2.2.2.2, hv'_props.1, hv'_props.2.1, hv'_props.2.2.1,
          hv'_props.2.2.2.1, hv'_props.2.2.2.2.1, hv'_props.2.2.2.2.2, Ne.symm]
      -- The two 8-tuples differ by the even permutation `(0 6)(1 7)`!
      let τ : Equiv.Perm (Fin 8) := Equiv.swap 0 6 * Equiv.swap 1 7
      have hτ_eq : Fin.append ![u, v, c, d] ![a, b, u', v'] ∘ τ =
          Fin.append ![u', v', c, d] ![a, b, u, v] := by
        funext i
        fin_cases i <;> rfl
      have hτ_sign : ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
        simp [τ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 8) ≠ 6),
          Equiv.Perm.sign_swap (by decide : (1 : Fin 8) ≠ 7)]
      have hbij2 : Function.Bijective (Fin.append ![u', v', c, d] ![a, b, u, v]) :=
        hτ_eq ▸ hbij1.comp τ.bijective
      have hsgn_eq : sgn8 (Fin.append ![u, v, c, d] ![a, b, u', v']) =
          sgn8 (Fin.append ![u', v', c, d] ![a, b, u, v]) := by
        rw [← hτ_eq, sgn8_comp_perm, hτ_sign, one_mul]
      have hinv : compUV (compUV (u, v)) = (u, v) := by
        let remL2 := (List.finRange 8).filter fun z =>
          z != a && z != b && z != c && z != d && z != u' && z != v'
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
              · exact (h3 hk.symm).elim
              · exact (h4 hk.symm).elim
              · exact (h1 hk.symm).elim
              · exact (h2 hk.symm).elim
              · exact (h5 hk.symm).elim
              · exact (h6 hk.symm).elim
            · rintro (rfl | rfl)
              · exact ⟨⟨⟨⟨⟨hua, hub⟩, huc⟩, hud⟩, hu'_props.2.2.2.2.1.symm⟩, hv'_props.2.2.2.2.1.symm⟩
              · exact ⟨⟨⟨⟨⟨hva, hvb⟩, hvc⟩, hvd⟩, hu'_props.2.2.2.2.2.symm⟩, hv'_props.2.2.2.2.2.symm⟩
          have hnodup2 : remL2.Nodup := (List.nodup_finRange 8).filter _
          have hsort2 : remL2.Pairwise (· < ·) := (List.pairwise_lt_finRange 8).filter _
          have hto2 : remL2.toFinset = ({u, v} : Finset (Fin 8)) := by
            ext z; simp [hmem2]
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
              (fun z => z != a && z != b && z != c && z != d && z != u' && z != v')
              (List.finRange 8) = if u < v then [u, v] else [v, u] := hrem2_eq
          rw [hrem2_def]
          split_ifs <;> rfl
        rw [hstep]
        by_cases hlt : u < v
        · simp [hlt, hu'v'_iff.mpr hlt]
        · simp [hlt, mt hu'v'_iff.mp hlt]
      exact ⟨hmemP', hinv, hbij1, hbij2, hsgn_eq⟩
    -- Now cancel the two sums via `compUV`!
    simp only [M4]
    rw [mul_eq_zero]
    right
    rw [← Fintype.sum_prod_type']
    have hfilt (f : Fin 8 × Fin 8 → ℂ) (hf : ∀ uv ∉ P, f uv = 0) :
        (∑ uv : Fin 8 × Fin 8, f uv) = ∑ uv ∈ P, f uv := by
      symm; exact Finset.sum_subset (Finset.subset_univ P) fun uv _ huv => hf uv huv
    rw [hfilt _ (fun uv huv => by
      have h1 := hzero_out α β uv.1 uv.2 (by simpa [P] using huv)
      have h2 := hzero_out β α uv.1 uv.2 (by simpa [P] using huv)
      rw [h1, h2, sub_self]), Finset.sum_sub_distrib, sub_eq_zero]
    refine Finset.sum_bij (fun uv _ => compUV uv) ?_ ?_ ?_ ?_
    · intro uv huv; exact (hcomp_prop uv huv).1
    · intro uv1 h1 uv2 h2 heq
      rw [← (hcomp_prop uv1 h1).2.1, ← (hcomp_prop uv2 h2).2.1, heq]
    · intro uv huv
      exact ⟨compUV uv, (hcomp_prop uv huv).1, (hcomp_prop uv huv).2.1⟩
    · intro uv huv
      obtain ⟨_, _, hbij1, hbij2, hsgn_eq⟩ := hcomp_prop uv huv
      have h1 := W4_hodge_dual β ![uv.1, uv.2, c, d] ![a, b, (compUV uv).1, (compUV uv).2] hbij1
      have h2 := W4_hodge_dual α ![(compUV uv).1, (compUV uv).2, c, d] ![a, b, uv.1, uv.2] hbij2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1 h2
      rw [h1, h2, hsgn_eq]
      ring
  have hM4_overlap_indep := overlap α β
  -- Now finish `dWedge2 (bracket11 α β) p q = M p q` in all 3 cases!
  ext p q
  change dWedge2 (bracket11 α β) p q = M p q
  by_cases hpq : p = q
  · -- Case 1: p = q (direct diagonal check, only `Fin 28 × Fin 28`!)
    subst hpq
    have hd_rhs : dWedge2 (bracket11 α β) p p =
        bracket11 α β (lo p) (lo p) + bracket11 α β (hi p) (hi p) := by
      simp [dWedge2, Matrix.one_apply, lo_ne_hi p, (lo_ne_hi p).symm]
    rw [hd_rhs]
    have hdiag_form (a : Fin 8) : bracket11 α β a a =
        ∑ u : Fin 70, ((if hasDigit u a then (1 / 2 : ℂ) else -1 / 2) * epsilon ℂ u) *
          α u * β u.rev := by
      rw [bracket11, of_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [sl8InfAct_tracelessSingle_diag]; ring
    rw [hdiag_form, hdiag_form, ← Finset.sum_add_distrib]
    -- Compute `M p p` directly via `wedgeCode_pair` / `exteriorPair`!
    have hCW_diag (x y : Z412Alpha) :
        (contractMatrix48 x * wedgeMatrix48 y) p p =
          ∑ u ∈ Finset.univ.filter (fun u : Fin 70 => hasDigit u (lo p) = true ∧ hasDigit u (hi p) = true),
            epsilon ℂ u * x u * y u.rev := by
      let S := Finset.univ.filter (fun u : Fin 70 => hasDigit u (lo p) = true ∧ hasDigit u (hi p) = true)
      have hcw_term (k : Fin 28) :
          contractMatrix48 x p k * wedgeMatrix48 y k p =
            if wedgeCode p k = 0 then 0 else
              let r := (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev
              epsilon ℂ r * x r * y r.rev := by
        by_cases hw : wedgeCode p k = 0
        · rw [ite_eq_left hw, contractMatrix48, wedgeMatrix48_eq_bridgeWedge, bridgeWedge, of_apply,
            Certificates.coefficient, ite_eq_left hw, zero_mul]
        · rw [ite_eq_right hw]
          obtain ⟨u, hu⟩ := wedgeCode_support p k hw
          set r := (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev
          have hpk : p = bridgeSlot r u ∧ k = bridgeSlot r u.rev := Prod.mk.inj hu.symm
          obtain ⟨hp, hk⟩ := hpk
          have hsym : wedgeMatrix48 y k p = wedgeMatrix48 y p k :=
            congrFun (congrFun (wedge_symm y) p) k
          have hw_slot (z : Z412Alpha) :
              wedgeMatrix48 z (bridgeSlot r u) (bridgeSlot r u.rev) =
                oriented u (epsilon ℂ r * z r.rev) := by
            obtain ⟨hn, hi, hs⟩ := wedgeCode_pair r u
            rw [wedgeMatrix48_eq_bridgeWedge]
            simp only [bridgeWedge, of_apply, Certificates.coefficient, ite_eq_right hn, hi, hs, epsilon, oriented]
            cases complementNegative r <;> by_cases h : u.val = 1 ∨ u.val = 4 <;> simp [h]
          rw [contractMatrix48, hsym, hp, hk, hw_slot (dual4 x), hw_slot y, dual4, Fin.rev_rev]
          have hsq := epsilon_sq (R := ℂ) r
          have hrev := epsilon_rev (R := ℂ) r
          have hrev_val : Fin.ofNat 70 (wedgeCode p k % 128 - 1) = r.rev := (Fin.rev_rev _).symm
          dsimp only
          simp only [hrev_val, hrev, Fin.rev_rev]
          by_cases huo : u.val = 1 ∨ u.val = 4
          · simp only [oriented, huo, ite_true]
            have h1 : -(epsilon ℂ r * (epsilon ℂ r * x r)) * -(epsilon ℂ r * y r.rev) =
                (epsilon ℂ r * epsilon ℂ r) * (epsilon ℂ r * x r * y r.rev) := by ring
            rw [h1, hsq, one_mul]
          · simp only [oriented, huo, ite_false]
            have h1 : (epsilon ℂ r * (epsilon ℂ r * x r)) * (epsilon ℂ r * y r.rev) =
                (epsilon ℂ r * epsilon ℂ r) * (epsilon ℂ r * x r * y r.rev) := by ring
            rw [h1, hsq, one_mul]
      rw [Matrix.mul_apply]
      simp_rw [hcw_term]
      let K0 := Finset.univ.filter fun k : Fin 28 => wedgeCode p k ≠ 0
      rw [show (∑ k : Fin 28, if wedgeCode p k = 0 then (0 : ℂ) else
            epsilon ℂ (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev *
              x (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev *
              y (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev.rev) =
          ∑ k ∈ K0, epsilon ℂ (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev *
            x (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev *
            y (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev.rev by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hw : wedgeCode p k = 0 <;> simp [hw]]
      have hbi : (∀ k : Fin 28, wedgeCode p k ≠ 0 →
          hasDigit (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev (lo p) = true ∧
          hasDigit (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev (hi p) = true) := by
        have : ∀ p k : Fin 28, wedgeCode p k ≠ 0 →
            hasDigit (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev (lo p) = true ∧
            hasDigit (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev (hi p) = true := by decide +kernel
        exact this p
      have hsurj : ∀ u : Fin 70, hasDigit u (lo p) = true → hasDigit u (hi p) = true →
          ∃ s : Fin 6, bridgeSlot u s = p := by
        have : ∀ p : Fin 28, ∀ u : Fin 70, hasDigit u (lo p) = true → hasDigit u (hi p) = true →
            ∃ s : Fin 6, bridgeSlot u s = p := by decide +kernel
        exact this p
      refine Finset.sum_bij (fun k _ => (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [K0, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hbi k hk
      · intro k1 hk1 k2 hk2 heq
        simp only [K0, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
        obtain ⟨u1, hu1⟩ := wedgeCode_support p k1 hk1
        obtain ⟨u2, hu2⟩ := wedgeCode_support p k2 hk2
        have hp1 : bridgeSlot (Fin.ofNat 70 (wedgeCode p k1 % 128 - 1)).rev u1 = p :=
          congrArg Prod.fst hu1
        have hp2 : bridgeSlot (Fin.ofNat 70 (wedgeCode p k2 % 128 - 1)).rev u2 = p :=
          congrArg Prod.fst hu2
        rw [heq] at hp1 hu1
        have hu12 : u1 = u2 := by
          have hi : ∀ r : Fin 70, ∀ a b : Fin 6, bridgeSlot r a = bridgeSlot r b → a = b := by
            decide +kernel
          exact hi _ u1 u2 (hp1.trans hp2.symm)
        rw [hu12] at hu1
        exact (congrArg Prod.snd hu1).symm.trans (congrArg Prod.snd hu2)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        obtain ⟨s, hs⟩ := hsurj u hu.1 hu.2
        refine ⟨bridgeSlot u s.rev, ?_, ?_⟩
        · simp only [K0, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hs]
          exact (wedgeCode_pair u s).1
        · rw [← hs, (wedgeCode_pair u s).2.1, Fin.rev_rev]
      · intro k _; rfl
    simp only [M, Matrix.sub_apply, hCW_diag α β, hCW_diag β α]
    let S := Finset.univ.filter fun u : Fin 70 => hasDigit u (lo p) = true ∧ hasDigit u (hi p) = true
    let T := Finset.univ.filter fun u : Fin 70 => hasDigit u (lo p) = false ∧ hasDigit u (hi p) = false
    have hrevT : (∑ u ∈ S, epsilon ℂ u * β u * α u.rev) = ∑ u ∈ T, epsilon ℂ u * α u * β u.rev := by
      have hcomp : ∀ u : Fin 70, ∀ a : Fin 8, hasDigit u.rev a = !hasDigit u a := by decide +kernel
      refine Finset.sum_bij (fun u _ => u.rev) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        simp [hcomp, hu.1, hu.2]
      · intro _ _ _ _ h; exact Fin.rev_involutive.injective h
      · intro u hu
        refine ⟨u.rev, ?_, Fin.rev_rev u⟩
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        simp [hcomp, hu.1, hu.2]
      · intro u _; rw [epsilon_rev, Fin.rev_rev]; ring
    rw [hrevT]
    have hS : (∑ u ∈ S, epsilon ℂ u * α u * β u.rev) =
        ∑ u : Fin 70, if hasDigit u (lo p) = true ∧ hasDigit u (hi p) = true
          then epsilon ℂ u * α u * β u.rev else 0 := by rw [← Finset.sum_filter]
    have hT : (∑ u ∈ T, epsilon ℂ u * α u * β u.rev) =
        ∑ u : Fin 70, if hasDigit u (lo p) = false ∧ hasDigit u (hi p) = false
          then epsilon ℂ u * α u * β u.rev else 0 := by rw [← Finset.sum_filter]
    rw [hS, hT, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    cases hasDigit u (lo p) <;> cases hasDigit u (hi p) <;> simp <;> ring
  · by_cases hov : lo p = lo q ∨ lo p = hi q ∨ hi p = lo q ∨ hi p = hi q
    · -- Case 2: `|p ∩ q| = 1`: use `six_mul_bracket11_eq_trace` + `hM4_overlap_indep`!
      have hex : ∃ (a b c : Fin 8) (sgn : ℂ), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          dWedge2 (bracket11 α β) p q = sgn * bracket11 α β a b ∧
          M p q = sgn * M4 a c b c := by
        rcases hov with hll | hlh | hhl | hhh
        · have hab : hi p ≠ hi q := fun h => hpq (by
            rw [← pairIdx28_lo_hi p, ← pairIdx28_lo_hi q, hll, h])
          refine ⟨hi p, hi q, lo p, 1, hab, (lo_ne_hi p).symm, hll ▸ (lo_ne_hi q).symm, ?_, ?_⟩
          · have h2 : lo q ≠ hi q := lo_ne_hi q
            have h3 : hi p ≠ lo q := hll ▸ (lo_ne_hi p).symm
            simp [dWedge2, Matrix.one_apply, hll, hab, h2, h3]
          · rw [hM_eq, hll, hM4_swap12, hM4_swap34]; ring
        · have hab : hi p ≠ lo q := fun h => by
            have := lo_lt_hi p; have := lo_lt_hi q; omega
          refine ⟨hi p, lo q, lo p, -1, hab, (lo_ne_hi p).symm, hlh ▸ lo_ne_hi q, ?_, ?_⟩
          · have h2 : lo q ≠ hi q := lo_ne_hi q
            have h4 : hi p ≠ hi q := hlh ▸ (lo_ne_hi p).symm
            simp [dWedge2, Matrix.one_apply, hlh, hab, h2.symm, h4]
          · rw [hM_eq, hlh, hM4_swap12]; ring
        · have hab : lo p ≠ hi q := fun h => by
            have := lo_lt_hi p; have := lo_lt_hi q; omega
          refine ⟨lo p, hi q, hi p, -1, hab, lo_ne_hi p, hhl ▸ (lo_ne_hi q).symm, ?_, ?_⟩
          · have h2 : lo q ≠ hi q := lo_ne_hi q
            have h3 : lo p ≠ lo q := hhl ▸ lo_ne_hi p
            simp [dWedge2, Matrix.one_apply, hhl, hab, h2, h3]
          · rw [hM_eq, hhl, hM4_swap34]; ring
        · have hab : lo p ≠ lo q := fun h => hpq (by
            rw [← pairIdx28_lo_hi p, ← pairIdx28_lo_hi q, h, hhh])
          refine ⟨lo p, lo q, hi p, 1, hab, lo_ne_hi p, hhh ▸ lo_ne_hi q, ?_, ?_⟩
          · have h2 : lo q ≠ hi q := lo_ne_hi q
            have h3 : lo p ≠ hi q := hhh ▸ lo_ne_hi p
            simp [dWedge2, Matrix.one_apply, hhh, hab, h2.symm, h3]
          · rw [hM_eq, hhh]; ring
      obtain ⟨a, b, c, sgn, hab, hac, hbc, hd_eq, hM_eq'⟩ := hex
      rw [hd_eq, hM_eq']
      refine congrArg (sgn * ·) ?_
      -- Prove `bracket11 α β a b = M4 a c b c` using `six_mul_bracket11_eq_trace`!
      apply mul_left_cancel₀ (show (6 : ℂ) ≠ 0 by norm_num)
      rw [six_mul_bracket11_eq_trace α β a b]
      have hts : tracelessSingle b a = Matrix.single b a 1 := by simp [tracelessSingle, hab.symm]
      rw [hts, Matrix.trace]
      simp only [Matrix.diag, Matrix.mul_apply]
      -- Compute `∑ r s : Fin 28, dWedge2 (Matrix.single b a 1) r s * M s r = ∑ c' ∉ {a, b}, M4 a c' b c'`!
      have hsum_d : (∑ r : Fin 28, ∑ s : Fin 28, dWedge2 (Matrix.single b a (1 : ℂ)) r s * M s r) =
          ∑ c' ∈ Finset.univ.filter (fun x : Fin 8 => x ≠ a ∧ x ≠ b), M4 a c' b c' := by
        let F (r s : Fin 28) : ℂ := dWedge2 (Matrix.single b a (1 : ℂ)) r s * M s r
        have hF_eval (r s : Fin 28) :
            F r s =
              (if lo r = b ∧ lo s = a ∧ hi r = hi s then M4 a (hi r) b (hi r) else 0) +
              (if hi r = b ∧ hi s = a ∧ lo r = lo s then M4 a (lo r) b (lo r) else 0) +
              (if lo r = b ∧ hi s = a ∧ hi r = lo s then M4 a (hi r) b (hi r) else 0) +
              (if hi r = b ∧ lo s = a ∧ lo r = hi s then M4 a (lo r) b (lo r) else 0) := by
          simp only [F, dWedge2, of_apply, Matrix.single_apply, Matrix.one_apply, hM_eq]
          have hr := lo_ne_hi r; have hs := lo_ne_hi s
          by_cases h1 : b = lo r ∧ a = lo s ∧ hi r = hi s
          · obtain ⟨hb', ha', h3⟩ := h1
            have hrb : b ≠ hi s := h3 ▸ hb' ▸ hr
            have hsa : a ≠ hi s := ha' ▸ hs
            simp only [← hb', ← ha', h3, ite_true, ite_false, hab.symm, hrb, hrb.symm, hsa,
              hsa.symm, false_and, and_false, and_self, mul_one, mul_zero, sub_zero, add_zero,
              one_mul]
          · by_cases h2 : b = hi r ∧ a = hi s ∧ lo r = lo s
            · obtain ⟨hb', ha', h3⟩ := h2
              have hrb : lo s ≠ b := h3 ▸ hb' ▸ hr
              have hsa : lo s ≠ a := ha' ▸ hs
              rw [hM4_swap12, hM4_swap34, neg_neg]
              simp only [← hb', ← ha', h3, ite_true, ite_false, hab.symm, hrb, hrb.symm, hsa,
                hsa.symm, false_and, and_false, and_self, mul_one, mul_zero, sub_zero, add_zero, zero_add,
                one_mul]
            · by_cases h3 : b = lo r ∧ a = hi s ∧ hi r = lo s
              · obtain ⟨hb', ha', h3'⟩ := h3
                have hrb : b ≠ lo s := h3' ▸ hb' ▸ hr
                have hsa : lo s ≠ a := ha' ▸ hs
                rw [hM4_swap12]
                simp only [← hb', ← ha', h3', ite_true, ite_false, hab.symm, hrb, hrb.symm, hsa,
                  hsa.symm, false_and, and_false, and_self, mul_one, mul_zero, sub_zero, zero_sub,
                  add_zero, zero_add, neg_mul, one_mul, neg_neg]
              · by_cases h4 : b = hi r ∧ a = lo s ∧ lo r = hi s
                · obtain ⟨hb', ha', h3'⟩ := h4
                  have hrb : hi s ≠ b := h3' ▸ hb' ▸ hr
                  have hsa : a ≠ hi s := ha' ▸ hs
                  rw [hM4_swap34]
                  simp only [← hb', ← ha', h3', ite_true, ite_false, hab.symm, hrb, hrb.symm, hsa,
                    hsa.symm, false_and, and_false, and_self, mul_one, mul_zero, sub_zero, zero_sub,
                    add_zero, zero_add, neg_mul, one_mul, neg_neg]
                · have hc1 : (if b = lo r ∧ a = lo s then (1 : ℂ) else 0) * (if hi r = hi s then 1 else 0) = 0 := by
                    split_ifs with ha hb <;> first | exact (h1 ⟨ha.1, ha.2, hb⟩).elim | ring
                  have hc2 : (if b = hi r ∧ a = hi s then (1 : ℂ) else 0) * (if lo r = lo s then 1 else 0) = 0 := by
                    split_ifs with ha hb <;> first | exact (h2 ⟨ha.1, ha.2, hb⟩).elim | ring
                  have hc3 : (if b = lo r ∧ a = hi s then (1 : ℂ) else 0) * (if hi r = lo s then 1 else 0) = 0 := by
                    split_ifs with ha hb <;> first | exact (h3 ⟨ha.1, ha.2, hb⟩).elim | ring
                  have hc4 : (if b = hi r ∧ a = lo s then (1 : ℂ) else 0) * (if lo r = hi s then 1 else 0) = 0 := by
                    split_ifs with ha hb <;> first | exact (h4 ⟨ha.1, ha.2, hb⟩).elim | ring
                  rw [hc1, hc2, hc3, hc4]
                  have hn1 : ¬(lo r = b ∧ lo s = a ∧ hi r = hi s) := fun ⟨x, y, z⟩ => h1 ⟨x.symm, y.symm, z⟩
                  have hn2 : ¬(hi r = b ∧ hi s = a ∧ lo r = lo s) := fun ⟨x, y, z⟩ => h2 ⟨x.symm, y.symm, z⟩
                  have hn3 : ¬(lo r = b ∧ hi s = a ∧ hi r = lo s) := fun ⟨x, y, z⟩ => h3 ⟨x.symm, y.symm, z⟩
                  have hn4 : ¬(hi r = b ∧ lo s = a ∧ lo r = hi s) := fun ⟨x, y, z⟩ => h4 ⟨x.symm, y.symm, z⟩
                  simp [hn1, hn2, hn3, hn4]
        change (∑ r : Fin 28, ∑ s : Fin 28, F r s) = _
        rw [← Fintype.sum_prod_type']
        let pairOf (x : Fin 8) : Fin 28 × Fin 28 :=
          (if b < x then pairIdx28 b x else pairIdx28 x b,
           if a < x then pairIdx28 a x else pairIdx28 x a)
        let Sx : Finset (Fin 8) := Finset.univ.filter (fun x : Fin 8 => x ≠ a ∧ x ≠ b)
        have hpair_inj : Set.InjOn pairOf Sx := by
          intro x1 hx1 x2 hx2 heq
          simp only [Sx, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
          have h1 := congrArg Prod.fst heq
          have hset (x : Fin 8) (hxb : x ≠ b) :
              ({lo (pairOf x).1, hi (pairOf x).1} : Set (Fin 8)) = {b, x} := by
            simp only [pairOf]
            rcases lt_or_gt_of_ne hxb.symm with hlt | hgt
            · simp [hlt, (lo_hi_pairIdx28 b x hlt).1, (lo_hi_pairIdx28 b x hlt).2]
            · simp [not_lt.mpr (le_of_lt hgt), (lo_hi_pairIdx28 x b hgt).1,
                (lo_hi_pairIdx28 x b hgt).2, Set.pair_comm]
          have heqs : ({b, x1} : Set (Fin 8)) = {b, x2} := by
            rw [← hset x1 hx1.2, ← hset x2 hx2.2, h1]
          have hmem : x1 ∈ ({b, x2} : Set (Fin 8)) :=
            heqs ▸ Set.mem_insert_of_mem b (Set.mem_singleton x1)
          rcases hmem with rfl | rfl
          · exact (hx1.2 rfl).elim
          · rfl
        have hpair_val : ∀ x ∈ Sx, F (pairOf x).1 (pairOf x).2 = M4 a x b x := by
          intro x hx
          simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rw [hF_eval]
          rcases lt_or_gt_of_ne hx.2.symm with hb1 | hb2 <;>
            rcases lt_or_gt_of_ne hx.1.symm with ha1 | ha2
          · simp only [pairOf, ite_eq_left hb1, ite_eq_left ha1, (lo_hi_pairIdx28 b x hb1).1,
              (lo_hi_pairIdx28 b x hb1).2, (lo_hi_pairIdx28 a x ha1).1, (lo_hi_pairIdx28 a x ha1).2,
              hx.1, hx.2, hx.2.symm, hab.symm, ite_true, ite_false, and_self,
              and_false, add_zero]
          · simp only [pairOf, ite_eq_left hb1, ite_eq_right (not_lt.mpr (le_of_lt ha2)),
              (lo_hi_pairIdx28 b x hb1).1, (lo_hi_pairIdx28 b x hb1).2,
              (lo_hi_pairIdx28 x a ha2).1, (lo_hi_pairIdx28 x a ha2).2,
              hx.1, hx.2, hx.2.symm, hab.symm, ite_true, ite_false, and_self,
              and_false, add_zero, zero_add]
          · simp only [pairOf, ite_eq_right (not_lt.mpr (le_of_lt hb2)), ite_eq_left ha1,
              (lo_hi_pairIdx28 x b hb2).1, (lo_hi_pairIdx28 x b hb2).2,
              (lo_hi_pairIdx28 a x ha1).1, (lo_hi_pairIdx28 a x ha1).2,
              hx.1, hx.2, hx.2.symm, hab.symm, ite_true, ite_false, and_self,
              and_false, add_zero, zero_add]
          · simp only [pairOf, ite_eq_right (not_lt.mpr (le_of_lt hb2)),
              ite_eq_right (not_lt.mpr (le_of_lt ha2)),
              (lo_hi_pairIdx28 x b hb2).1, (lo_hi_pairIdx28 x b hb2).2,
              (lo_hi_pairIdx28 x a ha2).1, (lo_hi_pairIdx28 x a ha2).2,
              hx.1, hx.2, hx.2.symm, hab.symm, ite_true, ite_false, and_self,
              and_false, add_zero, zero_add]
        have hzero_out : ∀ rs : Fin 28 × Fin 28, rs ∉ Sx.image pairOf → F rs.1 rs.2 = 0 := by
          rintro ⟨r, s⟩ hnot
          rw [hF_eval]
          have h1 : ¬(lo r = b ∧ lo s = a ∧ hi r = hi s) := by
            rintro ⟨hb', ha', heq⟩
            apply hnot
            refine Finset.mem_image.mpr ⟨hi r, ?_, ?_⟩
            · simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨heq ▸ ha' ▸ (lo_ne_hi s).symm, hb' ▸ (lo_ne_hi r).symm⟩
            · have hbr : b < hi r := hb' ▸ lo_lt_hi r
              have har : a < hi r := heq ▸ ha' ▸ lo_lt_hi s
              refine Prod.ext ?_ ?_
              · dsimp only [pairOf]; rw [ite_eq_left hbr, ← hb', pairIdx28_lo_hi]
              · dsimp only [pairOf]; rw [ite_eq_left har, ← ha', heq, pairIdx28_lo_hi]
          have h2 : ¬(hi r = b ∧ hi s = a ∧ lo r = lo s) := by
            rintro ⟨hb', ha', heq⟩
            apply hnot
            refine Finset.mem_image.mpr ⟨lo r, ?_, ?_⟩
            · simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨heq ▸ ha' ▸ lo_ne_hi s, hb' ▸ lo_ne_hi r⟩
            · have hbr : ¬b < lo r := not_lt.mpr (le_of_lt (hb' ▸ lo_lt_hi r))
              have har : ¬a < lo r := not_lt.mpr (le_of_lt (heq ▸ ha' ▸ lo_lt_hi s))
              refine Prod.ext ?_ ?_
              · dsimp only [pairOf]; rw [ite_eq_right hbr, ← hb', pairIdx28_lo_hi]
              · dsimp only [pairOf]; rw [ite_eq_right har, ← ha', heq, pairIdx28_lo_hi]
          have h3 : ¬(lo r = b ∧ hi s = a ∧ hi r = lo s) := by
            rintro ⟨hb', ha', heq⟩
            apply hnot
            refine Finset.mem_image.mpr ⟨hi r, ?_, ?_⟩
            · simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨heq ▸ ha' ▸ lo_ne_hi s, hb' ▸ (lo_ne_hi r).symm⟩
            · have hbr : b < hi r := hb' ▸ lo_lt_hi r
              have har : ¬a < hi r := not_lt.mpr (le_of_lt (heq ▸ ha' ▸ lo_lt_hi s))
              refine Prod.ext ?_ ?_
              · dsimp only [pairOf]; rw [ite_eq_left hbr, ← hb', pairIdx28_lo_hi]
              · dsimp only [pairOf]; rw [ite_eq_right har, ← ha', heq, pairIdx28_lo_hi]
          have h4 : ¬(hi r = b ∧ lo s = a ∧ lo r = hi s) := by
            rintro ⟨hb', ha', heq⟩
            apply hnot
            refine Finset.mem_image.mpr ⟨lo r, ?_, ?_⟩
            · simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨heq ▸ ha' ▸ (lo_ne_hi s).symm, hb' ▸ lo_ne_hi r⟩
            · have hbr : ¬b < lo r := not_lt.mpr (le_of_lt (hb' ▸ lo_lt_hi r))
              have har : a < lo r := heq ▸ ha' ▸ lo_lt_hi s
              refine Prod.ext ?_ ?_
              · dsimp only [pairOf]; rw [ite_eq_right hbr, ← hb', pairIdx28_lo_hi]
              · dsimp only [pairOf]; rw [ite_eq_left har, ← ha', heq, pairIdx28_lo_hi]
          simp [h1, h2, h3, h4]
        calc
          (∑ rs : Fin 28 × Fin 28, F rs.1 rs.2) = ∑ rs ∈ Sx.image pairOf, F rs.1 rs.2 := by
            symm; exact Finset.sum_subset (Finset.subset_univ _) fun rs _ hrs => hzero_out rs hrs
          _ = ∑ x ∈ Sx, F (pairOf x).1 (pairOf x).2 := Finset.sum_image hpair_inj
          _ = ∑ x ∈ Sx, M4 a x b x := Finset.sum_congr rfl hpair_val
      rw [hsum_d]
      have hcard6 : (Finset.univ.filter (fun x : Fin 8 => x ≠ a ∧ x ≠ b)).card = 6 := by
        have h : (Finset.univ.filter (fun x : Fin 8 => x ≠ a ∧ x ≠ b)) = Finset.univ \ {a, b} := by
          ext x; simp
        rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_pair hab]
      have hconst : ∑ c' ∈ Finset.univ.filter (fun x : Fin 8 => x ≠ a ∧ x ≠ b), M4 a c' b c' =
          ∑ _c' ∈ Finset.univ.filter (fun x : Fin 8 => x ≠ a ∧ x ≠ b), M4 a c b c := by
        refine Finset.sum_congr rfl fun c' hc' => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
        by_cases hcc' : c = c'
        · rw [hcc']
        · exact (hM4_overlap_indep a b c c' hab hac hc'.1.symm hbc hc'.2.symm hcc').symm
      rw [hconst, Finset.sum_const, hcard6, nsmul_eq_mul]
      norm_num
    · -- Case 3: `p` and `q` disjoint -> `0 = 0` via `hM4_disjoint`!
      push Not at hov
      obtain ⟨h1, h2, h3, h4⟩ := hov
      rw [hM_eq, hM4_disjoint (lo p) (hi p) (lo q) (hi q) (lo_ne_hi p) h1 h2 h3 h4 (lo_ne_hi q)]
      simp [dWedge2, Matrix.one_apply, h1, h2, h3, h4]


end
end FormalChemResearch.CoupledCluster.Exterior.Lie
