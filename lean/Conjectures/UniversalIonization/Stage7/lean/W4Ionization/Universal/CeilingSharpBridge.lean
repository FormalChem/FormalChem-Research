import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.CeilingSharpData
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.CeilingSharpDataAngular
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.CeilingSharpDataField

namespace W4Ionization.Universal
open MeasureTheory Polynomial
open scoped ENNReal

set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

private abbrev Moments := List ℤ

private def mass (rows : List Moments) : ℤ := (rows.map (fun r => (r[0]! : ℤ))).sum

private def profile (N : ℕ) (rows : List Moments) : List (ℚ × ℚ) :=
  (rows.zipIdx.map fun (row,i) =>
    (sharpNum N rows row i, (mass rows : ℚ)*(row[0]! : ℤ))).reverse

private def deficit (N : ℕ) (rows : List Moments) :=
  (profile N rows).map fun p => (9513/10000)*p.2-p.1

private def lower (a b : ℚ) : List ℚ → ℚ
  | [] => 0
  | c :: cs =>
    let v := lower a b cs
    c + (if 0 ≤ v then a else b) * v

private theorem lower_sound (a b : ℚ) (z : ℝ) (hz : 0 ≤ z)
    (ha : (a:ℝ) ≤ z) (hb : z ≤ (b:ℝ)) (cs : List ℚ) :
    (lower a b cs : ℝ) ≤ horner z cs := by
  induction cs with
  | nil => simp [lower, horner]
  | cons c cs ih =>
    simp only [lower, Rat.cast_add, Rat.cast_mul, horner]
    apply add_le_add_right
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hz)
    split
    · exact mul_le_mul_of_nonneg_right ha (by exact_mod_cast ‹0 ≤ lower a b cs›)
    · exact mul_le_mul_of_nonpos_right hb (by exact_mod_cast le_of_not_ge ‹¬0 ≤ lower a b cs›)

private theorem horner_difference (p : List (ℚ × ℚ)) (z : ℝ) :
    horner z (p.map (fun v => (9513/10000)*v.2-v.1)) =
      (9513/10000:ℝ)*horner z (p.map Prod.snd) - horner z (p.map Prod.fst) := by
  induction p with
  | nil => simp [horner]
  | cons v vs ih => simp [horner,ih]; ring

private theorem horner_pos {z : ℝ} (hz : 0 < z) (p : List ℚ)
    (hp : p.all (fun a => decide (0 ≤ a)) = true)
    (hpos : p.any (fun a => decide (0 < a)) = true) : 0 < horner z p := by
  have hn (q : List ℚ) (hq : q.all (fun a => decide (0 ≤ a)) = true) : 0 ≤ horner z q := by
    induction q with
    | nil => rfl
    | cons a q ih =>
      simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hq
      exact add_nonneg (by exact_mod_cast hq.1) (mul_nonneg hz.le (ih hq.2))
  induction p with
  | nil => simp at hpos
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hp
    simp only [List.any_cons,Bool.or_eq_true,decide_eq_true_eq] at hpos
    rcases hpos with ha | hs
    · exact add_pos_of_pos_of_nonneg (by exact_mod_cast ha) (mul_nonneg hz.le (hn p hp.2))
    · exact add_pos_of_nonneg_of_pos (by exact_mod_cast hp.1) (mul_pos hz (ih hp.2 hs))

private theorem rat_cast_list_sum (xs : List ℚ) :
    ((xs.sum : ℚ) : ℝ) = (xs.map fun (q : ℚ) => (q : ℝ)).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih]
private theorem horner_reverse_fin (xs : List ℚ) (z : ℝ) :
    horner z xs.reverse = ∑ i : Fin xs.length, (xs[i.val] : ℝ) * z^(xs.length - 1 - i.val) := by
  induction xs with
  | nil => simp [horner]
  | cons a as ih =>
    have hhorner_append (ps qs : List ℚ) :
        horner z (ps ++ qs) = horner z ps + z^ps.length * horner z qs := by
      induction ps with
      | nil => simp [horner]
      | cons b bs ihb => simp [horner, ihb, pow_succ]; ring
    rw [List.reverse_cons, hhorner_append, ih, List.length_reverse]
    simp only [horner, mul_zero, add_zero, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
      Nat.add_sub_cancel, Nat.sub_zero]
    rw [add_comm]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      congr 2; omega

private theorem list_sum_zipIdx_fin {α : Type*} (xs : List α) (f : α → ℕ → ℝ) :
    (xs.zipIdx.map fun p => f p.1 p.2).sum =
      ∑ i : Fin xs.length, f (xs[i.val]'i.isLt) i.val := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_get (by simp)
  intro n h1 h2
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_zipIdx, zero_add, List.getElem_ofFn]

private theorem list_sum_zipIdx_fin_rat {α : Type*} (xs : List α) (f : α → ℕ → ℚ) :
    ((xs.zipIdx.map fun p => f p.1 p.2).sum : ℝ) =
      ∑ i : Fin xs.length, (f (xs[i.val]'i.isLt) i.val : ℝ) := by
  rw [rat_cast_list_sum, List.map_map]
  exact list_sum_zipIdx_fin xs (fun a k => (f a k : ℝ))

private theorem list_sum_range_fin (n : ℕ) (f : ℕ → ℚ) :
    (((List.range n).map f).sum : ℝ) = ∑ l ∈ Finset.range n, (f l : ℝ) := by
  rw [rat_cast_list_sum, List.map_map]
  simp only [Function.comp_def]
  have h1 : (List.range n).map (fun x => (f x : ℝ)) = List.ofFn (fun i : Fin n => (f i.val : ℝ)) := by
    apply List.ext_get (by simp)
    intro k h1 h2; simp
  rw [h1, List.sum_ofFn, Fin.sum_univ_eq_sum_range (fun l => (f l : ℝ)) n]

private theorem trial_bound (s : ℝ) (hs : 1 ≤ s) (N : ℕ) (rows : List Moments)
    (hw : 0 < mass rows) (hp : ∀ r ∈ rows, ∃ p, sharpRealizes N r p)
    (hceil : horner ((103/100:ℝ)^(1-s)) ((profile N rows).map Prod.fst) /
      horner ((103/100:ℝ)^(1-s)) ((profile N rows).map Prod.snd) ≤ 9513/10000) :
    beta3D s ≤ 9513/10000 := by
  classical
  have hex (r : Moments) : ∃ p, r ∈ rows → sharpRealizes N r p := by
    by_cases h : r ∈ rows
    · exact ⟨(hp r h).choose, fun _ => (hp r h).choose_spec⟩
    · exact ⟨0, fun hr => (h hr).elim⟩
  choose rowPoly hpoly using hex
  let shells : List (ℝ × ℝ[X]) := rows.zipIdx.map fun (row, i) => ((103/100 : ℝ)^i, rowPoly row)
  have hvalid : ∀ sh ∈ shells, 0 < sh.1 ∧ (∀ a ∈ Set.Icc (-1:ℝ) 1, 0 ≤ sh.2.eval a) ∧ sh.2.natDegree ≤ N := by
    intro sh hsh
    obtain ⟨⟨row, i⟩, hr, rfl⟩ := List.mem_map.mp hsh
    have h := hpoly row (List.fst_mem_of_mem_zipIdx hr)
    exact ⟨pow_pos (by norm_num) i, h.1, h.2.1⟩
  have hW_eq : (shells.map fun sh => ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum =
      (mass rows : ℝ) := by
    simp only [shells, List.map_map, Function.comp_def, mass, Int.cast_list_sum]
    rw [list_sum_zipIdx_fin rows (fun row _ => ∫ x, (rowPoly row).eval (x 2) ∂sphereLaw)]
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_get (by simp)
    intro i h₁ h₂
    have hi : i < rows.length := by simpa using h₁
    have h := (hpoly rows[i] (List.getElem_mem hi)).2.2 0 (Nat.zero_le _)
    simpa [legendre_zero] using h.symm
  have hWpos : 0 < (shells.map fun sh => ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum := by
    rw [hW_eq]; exact Int.cast_pos.mpr hw
  have hbound := shellTrial_beta3D_le hs (N := N) shells hvalid hWpos
  dsimp only at hbound
  let L := rows.length
  let z : ℝ := (103/100 : ℝ)^(1 - s)
  let scale : ℝ := (103/100 : ℝ)^(((L - 1 : ℕ) : ℝ) * (s - 1))
  have hscale_pos : 0 < scale := Real.rpow_pos_of_pos (by norm_num) _
  have hpow_shift (i : ℕ) (hi : i < L) :
      z^(L - 1 - i) * scale = ((103/100 : ℝ)^i)^(s - 1) := by
    dsimp [z, scale]
    rw [← Real.rpow_natCast ((103/100 : ℝ)^(1 - s)), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num), ← Real.rpow_natCast (103/100 : ℝ),
      ← Real.rpow_mul (by norm_num)]
    congr 1
    have hcast : ((L - 1 - i : ℕ) : ℝ) + (i : ℝ) = ((L - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (show i ≤ L - 1 by omega)
    nlinarith
  have hrad_factor (i j l : ℕ) :
      ((103/100 : ℝ)^i)^(s - 1) * ((100/103 : ℝ)^((j - i) + ((i - j) + (j - i)) * l)) =
      ((103/100 : ℝ)^i)^s * ((min ((103/100 : ℝ)^i) ((103/100 : ℝ)^j))^l /
        (max ((103/100 : ℝ)^i) ((103/100 : ℝ)^j))^(l + 1)) := by
    have hbase : (100/103 : ℝ) = ((103/100 : ℝ))⁻¹ := by norm_num
    have hbpos : (0 : ℝ) < 103/100 := by norm_num
    have hb1 : (1 : ℝ) ≤ 103/100 := by norm_num
    have hri : ((103/100 : ℝ)^i)^s = ((103/100 : ℝ)^i)^(s - 1) * (103/100 : ℝ)^i := by
      nth_rw 1 [show s = (s - 1) + 1 by ring]
      rw [Real.rpow_add (pow_pos hbpos i), Real.rpow_one]
    rw [hri, hbase, inv_pow, mul_assoc]
    congr 1
    rcases le_total i j with hij | hji
    · have hpow_le : (103/100 : ℝ)^i ≤ (103/100 : ℝ)^j := pow_le_pow_right₀ hb1 hij
      rw [min_eq_left hpow_le, max_eq_right hpow_le, Nat.sub_eq_zero_of_le hij, zero_add]
      have hj_eq : j = i + (j - i) := (Nat.add_sub_cancel' hij).symm
      rw [pow_add, pow_mul, mul_inv, pow_succ]
      have h1 : (103/100 : ℝ)^i * ((103/100 : ℝ)^i)^l = ((103/100 : ℝ)^i)^(l + 1) := by rw [pow_succ]; ring
      have h2 : (103/100 : ℝ)^j = (103/100 : ℝ)^i * (103/100 : ℝ)^(j - i) := by conv_lhs => rw [hj_eq, pow_add]
      rw [h2, mul_pow]
      field_simp
    · have hpow_le : (103/100 : ℝ)^j ≤ (103/100 : ℝ)^i := pow_le_pow_right₀ hb1 hji
      rw [min_eq_right hpow_le, max_eq_left hpow_le, Nat.sub_eq_zero_of_le hji, add_zero, zero_add]
      have hi_eq : i = j + (i - j) := (Nat.add_sub_cancel' hji).symm
      rw [pow_mul, pow_succ]
      have h2 : (103/100 : ℝ)^i = (103/100 : ℝ)^j * (103/100 : ℝ)^(i - j) := by conv_lhs => rw [hi_eq, pow_add]
      rw [h2, mul_pow]
      field_simp
  -- Show quotient equals angularShellQuotient rows z
  have hquot_eq :
      ((shells.map fun sh1 => (shells.map fun sh2 =>
        ((sh1.1^s + sh2.1^s) / 2) * ∑ l ∈ Finset.range (N+1),
          ((min sh1.1 sh2.1)^l / (max sh1.1 sh2.1)^(l + 1)) *
            (∫ x, sh1.2.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
            (∫ y, sh2.2.eval (y 2) * legendre l (y 2) ∂sphereLaw)).sum).sum) /
      ((shells.map fun sh => ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum *
        (shells.map fun sh => sh.1^(s - 1) * ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum) =

      horner z ((profile N rows).map Prod.fst) / horner z ((profile N rows).map Prod.snd) := by
    let moments := rows
    have hmom_len : moments.length = L := rfl
    have hmom_get (i : Fin L) (l : ℕ) (hl : l < N+1) :
        ((((moments[i.val]'(by rw [hmom_len]; exact i.isLt))[l]! : ℤ)) : ℝ) =
        ∫ x, (rowPoly (rows[i.val]'i.isLt)).eval (x 2) * legendre l (x 2) ∂sphereLaw :=
      (hpoly _ (List.getElem_mem i.isLt)).2.2 l (by omega)
    let profRaw : List (ℚ × ℚ) := moments.zipIdx.map fun (row, i) =>
      let num := (moments.zipIdx.map fun (other, j) =>
        ((List.range (N+1)).map fun l =>
          ((row[l]! : ℤ) : ℚ) * (other[l]! : ℤ) * (100/103 : ℚ)^((j-i)+((i-j)+(j-i))*l)).sum).sum
      (num, (mass rows : ℚ) * (row[0]! : ℤ))
    have hprof_eq : profile N rows = profRaw.reverse := by
      unfold profile profRaw moments
      apply congrArg List.reverse
      apply List.map_congr_left
      rintro ⟨r,i⟩ hi
      dsimp only
      have h : i < rows.length := by simpa using List.snd_lt_of_mem_zipIdx hi
      rw [sharpNum_eq N rows r i h.le]
    have hprof_len : profRaw.length = L := by simp [profRaw, moments, L]
    have hden_eq :
        horner z ((profile N rows).map Prod.snd) * scale =
        (shells.map fun sh => ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum *
          (shells.map fun sh => sh.1^(s - 1) * ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum := by
      rw [hW_eq, hprof_eq, List.map_reverse, horner_reverse_fin, Finset.sum_mul]
      have hlen_snd : (profRaw.map Prod.snd).length = L := by simp [hprof_len]
      have hlhs : ∑ i : Fin (profRaw.map Prod.snd).length,
          ((profRaw.map Prod.snd)[i.val] : ℝ) * z^((profRaw.map Prod.snd).length - 1 - i.val) * scale =
          ∑ i : Fin L, (mass rows : ℝ) *
            (((103/100 : ℝ)^i.val)^(s - 1) * ∫ x, (rowPoly (rows[i.val]'i.isLt)).eval (x 2) ∂sphereLaw) := by
        refine Finset.sum_equiv (finCongr hlen_snd) (fun _ => by simp) (fun i _ => ?_)
        have hi : i.val < L := by rw [← hlen_snd]; exact i.isLt
        have hget : ((profRaw.map Prod.snd)[i.val] : ℝ) =
            (mass rows : ℝ) *
              ((((moments[i.val]'(by rw [hmom_len]; exact hi))[0]! : ℤ)) : ℝ) := by
          simp only [profRaw, List.getElem_map, List.getElem_zipIdx, zero_add, Rat.cast_mul, Rat.cast_intCast]
        have hsub_len : (profRaw.map Prod.snd).length - 1 - i.val = L - 1 - i.val :=
          congrArg (fun n => n - 1 - i.val) hlen_snd
        rw [hget, hsub_len, mul_assoc, hpow_shift i.val hi]
        have hm0 := hmom_get ⟨i.val, hi⟩ 0 (by omega)
        simp only [legendre_zero, mul_one] at hm0
        rw [hm0]
        simp only [finCongr_apply, Fin.val_cast]
        ring
      rw [hlhs, ← Finset.mul_sum]
      congr 1
      have hmom_sum : (shells.map fun sh => sh.1^(s - 1) * ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum =
          ∑ i : Fin L, ((103/100 : ℝ)^i.val)^(s - 1) *
            ∫ x, (rowPoly (rows[i.val]'i.isLt)).eval (x 2) ∂sphereLaw := by
        dsimp [shells]
        rw [List.map_map]
        exact list_sum_zipIdx_fin rows (fun row k => ((103/100 : ℝ)^k)^(s - 1) *
          ∫ x, (rowPoly row).eval (x 2) ∂sphereLaw)
      rw [hmom_sum]
    have hnum_eq :
        horner z ((profile N rows).map Prod.fst) * scale =
        (shells.map fun sh1 => (shells.map fun sh2 =>
          ((sh1.1^s + sh2.1^s) / 2) * ∑ l ∈ Finset.range (N+1),
            ((min sh1.1 sh2.1)^l / (max sh1.1 sh2.1)^(l + 1)) *
              (∫ x, sh1.2.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
              (∫ y, sh2.2.eval (y 2) * legendre l (y 2) ∂sphereLaw)).sum).sum := by
      let A (i j : Fin L) : ℝ :=
        ∑ l ∈ Finset.range (N+1),
          ((min ((103/100 : ℝ)^i.val) ((103/100 : ℝ)^j.val))^l /
            (max ((103/100 : ℝ)^i.val) ((103/100 : ℝ)^j.val))^(l + 1)) *
            (∫ x, (rowPoly (rows[i.val]'i.isLt)).eval (x 2) * legendre l (x 2) ∂sphereLaw) *
            (∫ y, (rowPoly (rows[j.val]'j.isLt)).eval (y 2) * legendre l (y 2) ∂sphereLaw)
      have hA_symm (i j : Fin L) : A i j = A j i := by
        dsimp [A]
        apply Finset.sum_congr rfl; intro l _
        rw [min_comm, max_comm]; ring
      have hrhs :
          (shells.map fun sh1 => (shells.map fun sh2 =>
            ((sh1.1^s + sh2.1^s) / 2) * ∑ l ∈ Finset.range (N+1),
              ((min sh1.1 sh2.1)^l / (max sh1.1 sh2.1)^(l + 1)) *
                (∫ x, sh1.2.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
                (∫ y, sh2.2.eval (y 2) * legendre l (y 2) ∂sphereLaw)).sum).sum =
          ∑ i : Fin L, ∑ j : Fin L, ((103/100 : ℝ)^i.val)^s * A i j := by
        have hstep1 :
            (shells.map fun sh1 => (shells.map fun sh2 =>
              ((sh1.1^s + sh2.1^s) / 2) * ∑ l ∈ Finset.range (N+1),
                ((min sh1.1 sh2.1)^l / (max sh1.1 sh2.1)^(l + 1)) *
                  (∫ x, sh1.2.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
                  (∫ y, sh2.2.eval (y 2) * legendre l (y 2) ∂sphereLaw)).sum).sum =
            ∑ i : Fin L, ∑ j : Fin L, ((((103/100 : ℝ)^i.val)^s + ((103/100 : ℝ)^j.val)^s) / 2) * A i j := by
          dsimp [shells]
          rw [List.map_map]
          simp only [Function.comp_def]
          rw [list_sum_zipIdx_fin rows (fun r1 i =>
            ((rows.zipIdx.map fun x => ((103/100 : ℝ)^x.2, rowPoly x.1)).map fun sh2 =>
              ((((103/100 : ℝ)^i)^s + sh2.1^s) / 2) * ∑ l ∈ Finset.range (N+1),
                ((min ((103/100 : ℝ)^i) sh2.1)^l / (max ((103/100 : ℝ)^i) sh2.1)^(l + 1)) *
                  (∫ x, (rowPoly r1).eval (x 2) * legendre l (x 2) ∂sphereLaw) *
                  (∫ y, sh2.2.eval (y 2) * legendre l (y 2) ∂sphereLaw)).sum)]
          apply Finset.sum_congr rfl; intro i _
          rw [List.map_map]
          simp only [Function.comp_def]
          exact list_sum_zipIdx_fin rows (fun r2 j =>
            ((((103/100 : ℝ)^i.val)^s + ((103/100 : ℝ)^j)^s) / 2) * ∑ l ∈ Finset.range (N+1),
              ((min ((103/100 : ℝ)^i.val) ((103/100 : ℝ)^j))^l / (max ((103/100 : ℝ)^i.val) ((103/100 : ℝ)^j))^(l + 1)) *
                (∫ x, (rowPoly (rows[i.val]'i.isLt)).eval (x 2) * legendre l (x 2) ∂sphereLaw) *
                (∫ y, (rowPoly r2).eval (y 2) * legendre l (y 2) ∂sphereLaw))
        rw [hstep1]
        have hsplit : ∑ i : Fin L, ∑ j : Fin L, ((((103/100 : ℝ)^i.val)^s + ((103/100 : ℝ)^j.val)^s) / 2) * A i j =
            (1/2 : ℝ) * (∑ i : Fin L, ∑ j : Fin L, ((103/100 : ℝ)^i.val)^s * A i j) +
            (1/2 : ℝ) * (∑ i : Fin L, ∑ j : Fin L, ((103/100 : ℝ)^j.val)^s * A i j) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _; ring
        have hswap : ∑ i : Fin L, ∑ j : Fin L, ((103/100 : ℝ)^j.val)^s * A i j =
            ∑ i : Fin L, ∑ j : Fin L, ((103/100 : ℝ)^i.val)^s * A i j := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro i _
          rw [hA_symm i j]
        rw [hsplit, hswap]; ring
      rw [hrhs, hprof_eq, List.map_reverse, horner_reverse_fin, Finset.sum_mul]
      have hlen_fst : (profRaw.map Prod.fst).length = L := by simp [hprof_len]
      refine Finset.sum_equiv (finCongr hlen_fst) (fun _ => by simp) (fun i _ => ?_)
      have hi : i.val < L := by rw [← hlen_fst]; exact i.isLt
      have hget : ((profRaw.map Prod.fst)[i.val] : ℝ) =
          ∑ j : Fin L, ∑ l ∈ Finset.range (N+1),
            ((((moments[i.val]'(by rw [hmom_len]; exact hi))[l]! : ℤ)) : ℝ) *
            ((((moments[j.val]'(by rw [hmom_len]; exact j.isLt))[l]! : ℤ)) : ℝ) *
            ((100/103 : ℝ)^((j.val - i.val) + ((i.val - j.val) + (j.val - i.val)) * l)) := by
        simp only [profRaw, List.getElem_map, List.getElem_zipIdx, zero_add]
        rw [list_sum_zipIdx_fin_rat moments (fun other j =>
          ((List.range (N+1)).map fun l =>
            ((moments[i.val]'(by rw [hmom_len]; exact hi))[l]! : ℤ) * ((other[l]! : ℤ) : ℚ) *
              (100/103 : ℚ)^((j - i.val) + ((i.val - j) + (j - i.val)) * l)).sum)]
        refine Finset.sum_equiv (finCongr hmom_len) (fun _ => by simp) (fun j _ => ?_)
        rw [list_sum_range_fin]
        apply Finset.sum_congr rfl; intro l _
        simp only [finCongr_apply, Fin.val_cast, Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat]
      have hsub_len : (profRaw.map Prod.fst).length - 1 - i.val = L - 1 - i.val :=
        congrArg (fun n => n - 1 - i.val) hlen_fst
      rw [hget, hsub_len, mul_assoc, hpow_shift i.val hi, Finset.sum_mul]
      simp only [finCongr_apply, Fin.val_cast]
      apply Finset.sum_congr rfl; intro j _
      dsimp [A]
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l hl
      have hl9 : l < N+1 := Finset.mem_range.mp hl
      rw [hmom_get ⟨i.val, hi⟩ l hl9, hmom_get j l hl9]
      have hrf := hrad_factor i.val j.val l
      calc (∫ x, (rowPoly (rows[i.val]'hi)).eval (x 2) * legendre l (x 2) ∂sphereLaw) *
            (∫ y, (rowPoly (rows[j.val]'j.isLt)).eval (y 2) * legendre l (y 2) ∂sphereLaw) *
            (100/103 : ℝ)^((j.val - i.val) + ((i.val - j.val) + (j.val - i.val)) * l) *
            ((103/100 : ℝ)^i.val)^(s - 1)
          = (((103/100 : ℝ)^i.val)^(s - 1) *
              (100/103 : ℝ)^((j.val - i.val) + ((i.val - j.val) + (j.val - i.val)) * l)) *
            ((∫ x, (rowPoly (rows[i.val]'hi)).eval (x 2) * legendre l (x 2) ∂sphereLaw) *
             (∫ y, (rowPoly (rows[j.val]'j.isLt)).eval (y 2) * legendre l (y 2) ∂sphereLaw)) := by ring
        _ = _ := by rw [hrf]; ring
    rw [← hnum_eq, ← hden_eq, mul_div_mul_right _ _ hscale_pos.ne']
  rw [hquot_eq] at hbound
  refine hbound.trans ((ENNReal.ofReal_le_ofReal hceil).trans ?_)
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num
private def valid (N : ℕ) (rows : List Moments) (a b : ℚ) : Bool :=
  let d := (profile N rows).map Prod.snd
  decide (0 < mass rows) && d.all (fun v => decide (0 ≤ v)) &&
    d.any (fun v => decide (0 < v)) && decide (0 ≤ lower a b (deficit N rows))

private theorem valid_bound (s : ℝ) (hs : 1 ≤ s) (N : ℕ) (rows : List Moments)
    (hp : ∀ r ∈ rows, ∃ p, sharpRealizes N r p) (a b : ℚ) (hv : valid N rows a b = true)
    (ha : (a:ℝ) ≤ (103/100:ℝ)^(1-s)) (hb : (103/100:ℝ)^(1-s) ≤ (b:ℝ)) :
    beta3D s ≤ 9513/10000 := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hw,hd⟩,hd'⟩,hl⟩ := hv
  have hz : 0 < (103/100:ℝ)^(1-s) := by positivity
  apply trial_bound s hs N rows hw hp
  apply (div_le_iff₀ (horner_pos hz _ hd hd')).mpr
  have H := lower_sound a b _ hz.le ha hb (deficit N rows)
  have h := le_trans (show (0:ℝ) ≤ (lower a b (deficit N rows) : ℝ) by exact_mod_cast hl) H
  unfold deficit at h
  rw [horner_difference] at h
  exact sub_nonneg.mp h

set_option maxHeartbeats 0 in
private theorem radialCheck : valid 0 sharpRadial (89808/100000) 1 = true := by decide +kernel

private theorem radial_bound (s : ℝ) (hs : 1 ≤ s)
    (ha : 89808/100000 ≤ (103/100:ℝ)^(1-s)) :
    beta3D s ≤ 9513/10000 := by
  apply valid_bound s hs 0 sharpRadial _ _ _ radialCheck
  · rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]; exact ha
  · simpa using (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ) ≤ 103/100)
      (sub_nonpos.mpr hs))
  · intro r hr
    have h : sharpRadial.all (fun r => decide (0 ≤ (r[0]! : ℤ))) = true := by decide +kernel
    have hn := of_decide_eq_true (List.all_eq_true.mp h _ hr)
    refine ⟨C ((r[0]! : ℤ) : ℝ), fun t _ => ?_, by simp, ?_⟩
    · rw [eval_C]; exact_mod_cast hn
    · intro l hl
      have : l = 0 := by omega
      simp [this, legendre_zero]

set_option maxHeartbeats 0 in
private theorem polarPositive :
    sharpPolar.all (fun a => decide (a.length ≤ 65) && sharpPositive a) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem polarCheck :
    valid 64 (sharpPolar.map sharpMoments) 0 (89808/100000) = true := by
  decide +kernel

/-- Certified uniform ceiling for all powers from one onward, using two shell trials. -/
theorem variational_ceiling_sharp (s : ℝ) (hs : 1 ≤ s) :
    beta3D s ≤ (9513 / 10000 : ℝ≥0∞) := by
  rcases le_total (89808/100000) ((103/100:ℝ)^(1-s)) with h | h
  · exact radial_bound s hs h
  have hp : ∀ r ∈ sharpPolar.map sharpMoments, ∃ p, sharpRealizes 64 r p := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    have H := List.all_eq_true.mp polarPositive _ ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at H
    exact sharpRealizes_moments a H.1 H.2
  refine valid_bound s hs _ _ hp _ _ polarCheck ?_ ?_
  · rw [Rat.cast_zero]; positivity
  · rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]; exact h

theorem variational_ceiling_sharp_toReal (s : ℝ) (hs : 1 ≤ s) :
    (beta3D s).toReal ≤ 9513 / 10000 := by
  have h := ENNReal.toReal_mono (by finiteness) (variational_ceiling_sharp s hs)
  norm_num [ENNReal.toReal_div] at h
  exact h

end W4Ionization.Universal
