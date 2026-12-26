module

public import FormalChemResearch.UniversalIonization.Screening.VariationalBridge.Part02

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Universal
open MeasureTheory Polynomial
open scoped InnerProductSpace ENNReal
/-- Physical 3D variational upper bound at s = 4 via concentric uniform spherical shells. -/
theorem radial_upper_s4 : beta3D 4 ≤ 9426559 / 10000000 := by
  let shQ := shellTrial shellMassCounts (41/40)
  let shells : List (ℝ × ℝ[X]) := shQ.map fun p => ((p.1 : ℝ), C (p.2 : ℝ))
  have hshQ_pos : ∀ p ∈ shQ, 0 < p.1 ∧ 0 < p.2 := by
    intro p hp
    obtain ⟨⟨w, i⟩, _, h⟩ := List.mem_filterMap.mp hp
    dsimp only at h
    split_ifs at h with hw
    obtain rfl := Option.some.inj h
    exact ⟨pow_pos (by norm_num) _, Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw)⟩
  have hvalid : ∀ sh ∈ shells, 0 < sh.1 ∧ (∀ a ∈ Set.Icc (-1:ℝ) 1, 0 ≤ sh.2.eval a) ∧ sh.2.natDegree ≤ 0 := by
    intro sh hsh
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hsh
    obtain ⟨hp1, hp2⟩ := hshQ_pos p hp
    refine ⟨Rat.cast_pos.mpr hp1, fun a _ => by simp [Rat.cast_nonneg.mpr hp2.le], by simp⟩
  have hW_eq : (shells.map fun sh => ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum =
      ((shQ.map Prod.snd).sum : ℝ) := by
    rw [rat_cast_list_sum]
    simp only [shells, List.map_map, Function.comp_def, eval_C, integral_const, probReal_univ, one_smul]
  have hWpos : 0 < (shells.map fun sh => ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum := by
    rw [hW_eq]; exact Rat.cast_pos.mpr radial_mass_pos
  have hbound := shellTrial_beta3D_le (s := (4 : ℝ)) (by norm_num) (N := 0) shells hvalid hWpos
  dsimp only at hbound
  have hquot_eq :
      ((shells.map fun sh1 => (shells.map fun sh2 =>
        ((sh1.1^(4:ℝ) + sh2.1^(4:ℝ)) / 2) * ∑ l ∈ Finset.range 1,
          ((min sh1.1 sh2.1)^l / (max sh1.1 sh2.1)^(l + 1)) *
            (∫ x, sh1.2.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
            (∫ y, sh2.2.eval (y 2) * legendre l (y 2) ∂sphereLaw)).sum).sum) /
      ((shells.map fun sh => ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum *
        (shells.map fun sh => sh.1^((4:ℝ) - 1) * ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum) =
      (shellQuotientS4 shQ : ℝ) := by
    unfold shellQuotientS4
    rw [hW_eq, Rat.cast_div, Rat.cast_mul]
    have hmom_eq : (shells.map fun sh => sh.1^((4:ℝ) - 1) * ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum =
        (((shQ.map fun (r, w) => (w * r^3 : ℚ)).sum : ℚ) : ℝ) := by
      rw [rat_cast_list_sum]
      simp only [shells, List.map_map, Function.comp_def, eval_C, integral_const, probReal_univ,
        one_smul]
      congr 1
      apply List.map_congr_left
      intro ⟨r, w⟩ _
      have hr4 : ((r : ℝ))^((4:ℝ) - 1) = (r : ℝ)^3 := by
        rw [show (4:ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
      rw [hr4]; push_cast; ring
    have henergy_eq :
        (shells.map fun sh1 => (shells.map fun sh2 =>
          ((sh1.1^(4:ℝ) + sh2.1^(4:ℝ)) / 2) * ∑ l ∈ Finset.range 1,
            ((min sh1.1 sh2.1)^l / (max sh1.1 sh2.1)^(l + 1)) *
              (∫ x, sh1.2.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
              (∫ y, sh2.2.eval (y 2) * legendre l (y 2) ∂sphereLaw)).sum).sum =
        (((shQ.map fun (r, w) => ((shQ.map fun (t, v) => (w * v * ((r^4 + t^4) / (2 * max r t)) : ℚ)).sum : ℚ)).sum : ℚ) : ℝ) := by
      rw [rat_cast_list_sum]
      simp only [shells, List.map_map, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro ⟨r, w⟩ _
      rw [rat_cast_list_sum]
      simp only [List.map_map, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro ⟨t, v⟩ _
      simp only [Finset.sum_range_one, pow_zero, zero_add, pow_one, legendre_zero, mul_one,
        eval_C, integral_const, probReal_univ, one_smul]
      have hr4 : (r : ℝ)^(4 : ℝ) = (r : ℝ)^4 := by exact_mod_cast Real.rpow_natCast (r : ℝ) 4
      have ht4 : (t : ℝ)^(4 : ℝ) = (t : ℝ)^4 := by exact_mod_cast Real.rpow_natCast (t : ℝ) 4
      rw [hr4, ht4]
      push_cast
      ring
    rw [hmom_eq, henergy_eq]
  rw [hquot_eq] at hbound
  have hrat : (shellQuotientS4 shQ : ℝ) ≤ (9426559 / 10000000 : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr radial_trial_upper_s40
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at this
    exact this
  refine hbound.trans ((ENNReal.ofReal_le_ofReal hrat).trans ?_)
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

noncomputable def shellPoly (m : ℤ) : ℝ[X] :=
  C ((m.natAbs : ℝ) + 1) * (C (1/2 : ℝ) * (if m < 0 then 1 - X else 1 + X)) ^ m.natAbs

private theorem shellPoly_nonneg (m : ℤ) {t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    0 ≤ (shellPoly m).eval t := by
  unfold shellPoly
  simp only [eval_mul, eval_C, eval_pow]
  apply mul_nonneg (by positivity)
  apply pow_nonneg
  split_ifs
  · simp only [eval_sub, eval_one, eval_X]; linarith [ht.2]
  · simp only [eval_add, eval_one, eval_X]; linarith [ht.1]

private theorem shellPoly_natDegree (m : ℤ) : (shellPoly m).natDegree ≤ m.natAbs := by
  unfold shellPoly
  have hd1 : (C (1/2 : ℝ) * (if m < 0 then 1 - X else 1 + X : ℝ[X])).natDegree ≤ 1 := by
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add]
    split_ifs
    · exact (natDegree_sub_le _ _).trans (by simp)
    · exact (natDegree_add_le _ _).trans (by simp)
  calc (C ((m.natAbs : ℝ) + 1) * (C (1/2 : ℝ) * (if m < 0 then 1 - X else 1 + X)) ^ m.natAbs).natDegree
      ≤ (C ((m.natAbs : ℝ) + 1) : ℝ[X]).natDegree +
          ((C (1/2 : ℝ) * (if m < 0 then 1 - X else 1 + X)) ^ m.natAbs).natDegree := natDegree_mul_le
    _ ≤ 0 + m.natAbs * (C (1/2 : ℝ) * (if m < 0 then 1 - X else 1 + X)).natDegree := by
        rw [natDegree_C]
        exact Nat.add_le_add_left (natDegree_pow_le (p := C (1/2 : ℝ) * (if m < 0 then 1 - X else 1 + X)) (n := m.natAbs)) 0
    _ ≤ 0 + m.natAbs * 1 := by gcongr
    _ = m.natAbs := by omega

private theorem shellPoly_moment (m : ℤ) (l : ℕ) :
    ∫ x, (shellPoly m).eval (x 2) * legendre l (x 2) ∂sphereLaw = (shellMoment m l : ℝ) := by
  have hpoly : (fun x : Position => (shellPoly m).eval (x 2) * legendre l (x 2)) =
      fun x => (shellPoly m * legendrePoly l).eval (x 2) := by
    funext x; simp [legendre]
  rw [hpoly, sphereLaw_eval_poly]
  have hsub := intervalIntegral.integral_comp_sub_mul (a := (0:ℝ)) (b := 1)
    (fun t => (shellPoly m * legendrePoly l).eval t) (by norm_num : (2:ℝ) ≠ 0) 1
  simp only [mul_zero, sub_zero, mul_one, show (1:ℝ) - 2 = -1 by norm_num, smul_eq_mul] at hsub
  rw [show (1/2 : ℝ) * ∫ t in (-1:ℝ)..1, (shellPoly m * legendrePoly l).eval t =
      ∫ u in (0:ℝ)..1, (shellPoly m * legendrePoly l).eval (1 - 2 * u) by rw [hsub]; ring]
  rw [← shellMoment_integral m l]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [eval_mul, show (legendrePoly l).eval (1 - 2 * u) = polarLegendre l u from legendre_polar l u]
  congr 1
  unfold shellPoly shellAngularDensity
  split_ifs <;> simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_one, eval_X] <;> ring

def shellDegrees : List ℤ := [0, 2, -2, 8, -8]

noncomputable def rowPoly (row : List ℕ) : ℝ[X] :=
  (row.zipWith (fun (w : ℕ) (m : ℤ) => C (w : ℝ) * shellPoly m) shellDegrees).sum

private theorem mem_zipWith_exists {α β γ : Type*} {f : α → β → γ} {xs : List α} {ys : List β} {z : γ}
    (hz : z ∈ xs.zipWith f ys) : ∃ a ∈ xs, ∃ b ∈ ys, f a b = z := by
  induction xs generalizing ys with
  | nil => simp at hz
  | cons a as ih =>
    cases ys with
    | nil => simp at hz
    | cons b bs =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨a, by simp, b, by simp, rfl⟩
      · obtain ⟨a', ha', b', hb', h⟩ := ih hz
        exact ⟨a', List.mem_cons_of_mem _ ha', b', List.mem_cons_of_mem _ hb', h⟩

private theorem rowPoly_nonneg (row : List ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    0 ≤ (rowPoly row).eval t := by
  unfold rowPoly
  have hsum : ∀ xs : List ℝ[X], (∀ p ∈ xs, 0 ≤ p.eval t) → 0 ≤ xs.sum.eval t := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons p ps ih =>
      simp only [List.sum_cons, eval_add]
      exact add_nonneg (hxs p (by simp)) (ih fun q hq => hxs q (List.mem_cons_of_mem _ hq))
  apply hsum
  intro p hp
  obtain ⟨w, _, m, _, rfl⟩ := mem_zipWith_exists hp
  simp only [eval_mul, eval_C]
  exact mul_nonneg (Nat.cast_nonneg w) (shellPoly_nonneg m ht)

private theorem rowPoly_natDegree (row : List ℕ) : (rowPoly row).natDegree ≤ 8 := by
  unfold rowPoly
  have hsum : ∀ xs : List ℝ[X], (∀ p ∈ xs, p.natDegree ≤ 8) → xs.sum.natDegree ≤ 8 := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons p ps ih =>
      simp only [List.sum_cons]
      exact (natDegree_add_le _ _).trans (max_le (hxs p (by simp)) (ih fun q hq => hxs q (List.mem_cons_of_mem _ hq)))
  apply hsum
  intro p hp
  obtain ⟨w, _, m, hm, rfl⟩ := mem_zipWith_exists hp
  have hm8 : m.natAbs ≤ 8 := by
    simp only [shellDegrees, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  exact (natDegree_mul_le).trans (by rw [natDegree_C, zero_add]; exact (shellPoly_natDegree m).trans hm8)

private theorem rowPoly_moment (row : List ℕ) (l : ℕ) :
    ∫ x, (rowPoly row).eval (x 2) * legendre l (x 2) ∂sphereLaw =
      ((row.zipWith (fun (w : ℕ) (f : ℚ) => (w : ℚ) * f) (shellDegrees.map fun m => shellMoment m l)).sum : ℝ) := by
  have c2 : Continuous (fun x : Position => x 2) := (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)
  suffices H : ∀ (ws : List ℕ) (ms : List ℤ),
      ∫ x, ((ws.zipWith (fun (w : ℕ) (m : ℤ) => C (w : ℝ) * shellPoly m) ms).sum).eval (x 2) *
        legendre l (x 2) ∂sphereLaw =
      ((ws.zipWith (fun (w : ℕ) (f : ℚ) => (w : ℚ) * f) (ms.map fun m => shellMoment m l)).sum : ℝ) by
    exact H row shellDegrees
  intro ws
  induction ws with
  | nil => intro ms; simp
  | cons w ws ih =>
    intro ms
    cases ms with
    | nil => simp
    | cons m ms =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, eval_add, eval_mul, eval_C,
        add_mul, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
      have h1 : Integrable (fun x : Position => (w : ℝ) * (shellPoly m).eval (x 2) * legendre l (x 2)) sphereLaw :=
        sphereLaw_integrable_cont _ ((continuous_const.mul ((shellPoly m).continuous.comp c2)).mul
          ((legendrePoly l).continuous.comp c2))
      have h2 : Integrable (fun x : Position =>
          ((ws.zipWith (fun (w : ℕ) (m : ℤ) => C (w : ℝ) * shellPoly m) ms).sum).eval (x 2) *
            legendre l (x 2)) sphereLaw :=
        sphereLaw_integrable_cont _ ((((ws.zipWith (fun (w : ℕ) (m : ℤ) => C (w : ℝ) * shellPoly m) ms).sum).continuous.comp c2).mul
          ((legendrePoly l).continuous.comp c2))
      rw [integral_add h1 h2, ih ms]
      congr 1
      have hpull : (fun x : Position => (w : ℝ) * (shellPoly m).eval (x 2) * legendre l (x 2)) =
          fun x => (w : ℝ) * ((shellPoly m).eval (x 2) * legendre l (x 2)) := by funext x; ring
      rw [hpull, integral_const_mul, shellPoly_moment m l]

private theorem ceilingTrials_valid :
    ceilingTrials.all (fun rows =>
      decide (0 < rows.length ∧ rows.all (fun r => decide (r.length = 5)) ∧
        0 < (rows.map List.sum).sum)) = true := by
  decide +kernel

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

/-- Universal variational ceiling: β_s^{3D} ≤ 4769/5000 for ALL s ≥ 1 (so 1/β_s^{3D} ≥ 5000/4769). -/
theorem variational_ceiling_bound (s : ℝ) (hs : 1 ≤ s) :
    beta3D s ≤ 4769 / 5000 := by
  obtain ⟨rows, hrows, hceil⟩ := angular_shell_ceiling s hs
  have hval := List.all_eq_true.mp ceilingTrials_valid rows hrows
  simp only [decide_eq_true_eq, List.all_eq_true] at hval
  obtain ⟨hlen_pos, hrow_len, hweight_pos⟩ := hval
  let shells : List (ℝ × ℝ[X]) := rows.zipIdx.map fun (row, i) => ((27/25 : ℝ)^i, rowPoly row)
  have hvalid : ∀ sh ∈ shells, 0 < sh.1 ∧ (∀ a ∈ Set.Icc (-1:ℝ) 1, 0 ≤ sh.2.eval a) ∧ sh.2.natDegree ≤ 8 := by
    intro sh hsh
    obtain ⟨⟨row, i⟩, _, rfl⟩ := List.mem_map.mp hsh
    exact ⟨pow_pos (by norm_num) i, fun a ha => rowPoly_nonneg row ha, rowPoly_natDegree row⟩
  have hrow_mass (row : List ℕ) (h5 : row.length = 5) :
      ∫ x, (rowPoly row).eval (x 2) ∂sphereLaw = (row.sum : ℝ) := by
    have h0 := rowPoly_moment row 0
    simp only [legendre_zero, mul_one] at h0
    rw [h0]
    have hm0 : shellDegrees.map (fun m => shellMoment m 0) = [1, 1, 1, 1, 1] := by decide +kernel
    rw [hm0]
    rcases row with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩ <;> simp at h5 ⊢
  have hW_eq : (shells.map fun sh => ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum =
      ((rows.map List.sum).sum : ℝ) := by
    have hzip : ∀ (rs : List (List ℕ)) (k : ℕ),
        (∀ r ∈ rs, r.length = 5) →
        ((rs.zipIdx k).map fun (row, _) => ∫ x, (rowPoly row).eval (x 2) ∂sphereLaw).sum =
        ((rs.map List.sum).sum : ℝ) := by
      intro rs
      induction rs with
      | nil => intro k _; simp
      | cons r rs ih =>
        intro k hlen
        simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, Nat.cast_add]
        rw [hrow_mass r (hlen r (by simp)), ih (k + 1) (fun x hx => hlen x (List.mem_cons_of_mem _ hx))]
    simpa [shells, List.map_map, Function.comp_def] using hzip rows 0 hrow_len
  have hWpos : 0 < (shells.map fun sh => ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum := by
    rw [hW_eq]; exact Nat.cast_pos.mpr hweight_pos
  have hbound := shellTrial_beta3D_le hs (N := 8) shells hvalid hWpos
  dsimp only at hbound
  -- Match the shell energy quotient with angularShellQuotient rows ((27/25)^(1-s))
  let L := rows.length
  let z : ℝ := (27/25 : ℝ)^(1 - s)
  let scale : ℝ := (27/25 : ℝ)^(((L - 1 : ℕ) : ℝ) * (s - 1))
  have hscale_pos : 0 < scale := Real.rpow_pos_of_pos (by norm_num) _
  have hpow_shift (i : ℕ) (hi : i < L) :
      z^(L - 1 - i) * scale = ((27/25 : ℝ)^i)^(s - 1) := by
    dsimp [z, scale]
    rw [← Real.rpow_natCast ((27/25 : ℝ)^(1 - s)), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num), ← Real.rpow_natCast (27/25 : ℝ),
      ← Real.rpow_mul (by norm_num)]
    congr 1
    have hcast : ((L - 1 - i : ℕ) : ℝ) + (i : ℝ) = ((L - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (show i ≤ L - 1 by omega)
    nlinarith
  have hrad_factor (i j l : ℕ) :
      ((27/25 : ℝ)^i)^(s - 1) * ((25/27 : ℝ)^((j - i) + ((i - j) + (j - i)) * l)) =
      ((27/25 : ℝ)^i)^s * ((min ((27/25 : ℝ)^i) ((27/25 : ℝ)^j))^l /
        (max ((27/25 : ℝ)^i) ((27/25 : ℝ)^j))^(l + 1)) := by
    have hbase : (25/27 : ℝ) = ((27/25 : ℝ))⁻¹ := by norm_num
    have hbpos : (0 : ℝ) < 27/25 := by norm_num
    have hb1 : (1 : ℝ) ≤ 27/25 := by norm_num
    have hri : ((27/25 : ℝ)^i)^s = ((27/25 : ℝ)^i)^(s - 1) * (27/25 : ℝ)^i := by
      nth_rw 1 [show s = (s - 1) + 1 by ring]
      rw [Real.rpow_add (pow_pos hbpos i), Real.rpow_one]
    rw [hri, hbase, inv_pow, mul_assoc]
    congr 1
    rcases le_total i j with hij | hji
    · have hpow_le : (27/25 : ℝ)^i ≤ (27/25 : ℝ)^j := pow_le_pow_right₀ hb1 hij
      rw [min_eq_left hpow_le, max_eq_right hpow_le, Nat.sub_eq_zero_of_le hij, zero_add]
      have hj_eq : j = i + (j - i) := (Nat.add_sub_cancel' hij).symm
      rw [pow_add, pow_mul, mul_inv, pow_succ]
      have h1 : (27/25 : ℝ)^i * ((27/25 : ℝ)^i)^l = ((27/25 : ℝ)^i)^(l + 1) := by rw [pow_succ]; ring
      have h2 : (27/25 : ℝ)^j = (27/25 : ℝ)^i * (27/25 : ℝ)^(j - i) := by conv_lhs => rw [hj_eq, pow_add]
      rw [h2, mul_pow]
      field_simp
    · have hpow_le : (27/25 : ℝ)^j ≤ (27/25 : ℝ)^i := pow_le_pow_right₀ hb1 hji
      rw [min_eq_right hpow_le, max_eq_left hpow_le, Nat.sub_eq_zero_of_le hji, add_zero, zero_add]
      have hi_eq : i = j + (i - j) := (Nat.add_sub_cancel' hji).symm
      rw [pow_mul, pow_succ]
      have h2 : (27/25 : ℝ)^i = (27/25 : ℝ)^j * (27/25 : ℝ)^(i - j) := by conv_lhs => rw [hi_eq, pow_add]
      rw [h2, mul_pow]
      field_simp
  -- Show quotient equals angularShellQuotient rows z
  have hquot_eq :
      ((shells.map fun sh1 => (shells.map fun sh2 =>
        ((sh1.1^s + sh2.1^s) / 2) * ∑ l ∈ Finset.range 9,
          ((min sh1.1 sh2.1)^l / (max sh1.1 sh2.1)^(l + 1)) *
            (∫ x, sh1.2.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
            (∫ y, sh2.2.eval (y 2) * legendre l (y 2) ∂sphereLaw)).sum).sum) /
      ((shells.map fun sh => ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum *
        (shells.map fun sh => sh.1^(s - 1) * ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum) =
      angularShellQuotient rows z := by
    unfold angularShellQuotient
    -- Match denominator and numerator via shellProfile
    let basis := (List.range 9).map fun l => shellDegrees.map fun m => shellMoment m l
    let moments := rows.map fun row => basis.map fun v =>
      (row.zipWith (fun (w : ℕ) (f : ℚ) => (w : ℚ) * f) v).sum
    have hmom_len : moments.length = L := by simp [moments, L]
    have hmom_get (i : Fin L) (l : ℕ) (hl : l < 9) :
        (((moments[i.val]'(by rw [hmom_len]; exact i.isLt))[l]!) : ℝ) =
        ∫ x, (rowPoly (rows[i.val]'i.isLt)).eval (x 2) * legendre l (x 2) ∂sphereLaw := by
      rw [rowPoly_moment]
      have hlt_m : l < (moments[i.val]'(by rw [hmom_len]; exact i.isLt)).length := by
        simp [moments, basis, hl]
      rw [getElem!_pos _ l hlt_m]
      simp only [moments, basis, List.getElem_map, List.getElem_range]
    -- Compare denominator
    let profRaw : List (ℚ × ℚ) := moments.zipIdx.map fun (row, i) =>
      let num := (moments.zipIdx.map fun (other, j) =>
        (List.range 9 |>.map fun l =>
          row[l]! * other[l]! * (25/27 : ℚ)^((j - i) + ((i - j) + (j - i)) * l)).sum).sum
      (num, ((rows.map List.sum).sum : ℚ) * row[0]!)
    have hprof_eq : shellProfile rows = profRaw.reverse := by
      have hzip_cast (row : List ℕ) (v : List ℚ) :
          ((row.flatMap fun (a : ℕ) => [(a : ℚ)]).zipWith (fun (w f : ℚ) => w * f) v) =
          row.zipWith (fun (w : ℕ) (f : ℚ) => (w : ℚ) * f) v := by
        induction row generalizing v with
        | nil => rfl
        | cons w ws ih =>
          cases v with
          | nil => rfl
          | cons f fs => simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.zipWith_cons_cons, ih]
      unfold shellProfile
      dsimp only
      have hmom_eq : (rows.map fun row =>
          ((List.range 9).map fun l => ([0, 2, -2, 8, -8] : List ℤ).map fun m => shellMoment m l).map
            fun v => (row.zipWith (fun w f => (w : ℚ) * f) v).sum) = moments := by
        have hzip_bind (row : List ℕ) (v : List ℚ) :
            (row.zipWith (fun w f => (w : ℚ) * f) v) =
            row.zipWith (fun (w : ℕ) (f : ℚ) => (w : ℚ) * f) v := by
          simpa [Bind.bind, Pure.pure, List.bind_eq_flatMap] using hzip_cast row v
        simp only [moments, basis, shellDegrees, hzip_bind]
      rw [hmom_eq]
    have hprof_len : profRaw.length = L := by simp [profRaw, moments, L]
    have hden_eq :
        horner z ((shellProfile rows).map Prod.snd) * scale =
        (shells.map fun sh => ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum *
          (shells.map fun sh => sh.1^(s - 1) * ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum := by
      rw [hW_eq, hprof_eq, List.map_reverse, horner_reverse_fin, Finset.sum_mul]
      have hlen_snd : (profRaw.map Prod.snd).length = L := by simp [hprof_len]
      have hlhs : ∑ i : Fin (profRaw.map Prod.snd).length,
          ((profRaw.map Prod.snd)[i.val] : ℝ) * z^((profRaw.map Prod.snd).length - 1 - i.val) * scale =
          ∑ i : Fin L, ((rows.map List.sum).sum : ℝ) *
            (((27/25 : ℝ)^i.val)^(s - 1) * ∫ x, (rowPoly (rows[i.val]'i.isLt)).eval (x 2) ∂sphereLaw) := by
        refine Finset.sum_equiv (finCongr hlen_snd) (fun _ => by simp) (fun i _ => ?_)
        have hi : i.val < L := by rw [← hlen_snd]; exact i.isLt
        have hget : ((profRaw.map Prod.snd)[i.val] : ℝ) =
            ((rows.map List.sum).sum : ℝ) *
              (((moments[i.val]'(by rw [hmom_len]; exact hi))[0]!) : ℝ) := by
          simp only [profRaw, List.getElem_map, List.getElem_zipIdx, zero_add, Rat.cast_mul, Rat.cast_natCast]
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
          ∑ i : Fin L, ((27/25 : ℝ)^i.val)^(s - 1) *
            ∫ x, (rowPoly (rows[i.val]'i.isLt)).eval (x 2) ∂sphereLaw := by
        dsimp [shells]
        rw [List.map_map]
        exact list_sum_zipIdx_fin rows (fun row k => ((27/25 : ℝ)^k)^(s - 1) *
          ∫ x, (rowPoly row).eval (x 2) ∂sphereLaw)
      rw [hmom_sum]
    have hnum_eq :
        horner z ((shellProfile rows).map Prod.fst) * scale =
        (shells.map fun sh1 => (shells.map fun sh2 =>
          ((sh1.1^s + sh2.1^s) / 2) * ∑ l ∈ Finset.range 9,
            ((min sh1.1 sh2.1)^l / (max sh1.1 sh2.1)^(l + 1)) *
              (∫ x, sh1.2.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
              (∫ y, sh2.2.eval (y 2) * legendre l (y 2) ∂sphereLaw)).sum).sum := by
      let A (i j : Fin L) : ℝ :=
        ∑ l ∈ Finset.range 9,
          ((min ((27/25 : ℝ)^i.val) ((27/25 : ℝ)^j.val))^l /
            (max ((27/25 : ℝ)^i.val) ((27/25 : ℝ)^j.val))^(l + 1)) *
            (∫ x, (rowPoly (rows[i.val]'i.isLt)).eval (x 2) * legendre l (x 2) ∂sphereLaw) *
            (∫ y, (rowPoly (rows[j.val]'j.isLt)).eval (y 2) * legendre l (y 2) ∂sphereLaw)
      have hA_symm (i j : Fin L) : A i j = A j i := by
        dsimp [A]
        apply Finset.sum_congr rfl; intro l _
        rw [min_comm, max_comm]; ring
      have hrhs :
          (shells.map fun sh1 => (shells.map fun sh2 =>
            ((sh1.1^s + sh2.1^s) / 2) * ∑ l ∈ Finset.range 9,
              ((min sh1.1 sh2.1)^l / (max sh1.1 sh2.1)^(l + 1)) *
                (∫ x, sh1.2.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
                (∫ y, sh2.2.eval (y 2) * legendre l (y 2) ∂sphereLaw)).sum).sum =
          ∑ i : Fin L, ∑ j : Fin L, ((27/25 : ℝ)^i.val)^s * A i j := by
        have hstep1 :
            (shells.map fun sh1 => (shells.map fun sh2 =>
              ((sh1.1^s + sh2.1^s) / 2) * ∑ l ∈ Finset.range 9,
                ((min sh1.1 sh2.1)^l / (max sh1.1 sh2.1)^(l + 1)) *
                  (∫ x, sh1.2.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
                  (∫ y, sh2.2.eval (y 2) * legendre l (y 2) ∂sphereLaw)).sum).sum =
            ∑ i : Fin L, ∑ j : Fin L, ((((27/25 : ℝ)^i.val)^s + ((27/25 : ℝ)^j.val)^s) / 2) * A i j := by
          dsimp [shells]
          rw [List.map_map]
          simp only [Function.comp_def]
          rw [list_sum_zipIdx_fin rows (fun r1 i =>
            ((rows.zipIdx.map fun x => ((27/25 : ℝ)^x.2, rowPoly x.1)).map fun sh2 =>
              ((((27/25 : ℝ)^i)^s + sh2.1^s) / 2) * ∑ l ∈ Finset.range 9,
                ((min ((27/25 : ℝ)^i) sh2.1)^l / (max ((27/25 : ℝ)^i) sh2.1)^(l + 1)) *
                  (∫ x, (rowPoly r1).eval (x 2) * legendre l (x 2) ∂sphereLaw) *
                  (∫ y, sh2.2.eval (y 2) * legendre l (y 2) ∂sphereLaw)).sum)]
          apply Finset.sum_congr rfl; intro i _
          rw [List.map_map]
          simp only [Function.comp_def]
          exact list_sum_zipIdx_fin rows (fun r2 j =>
            ((((27/25 : ℝ)^i.val)^s + ((27/25 : ℝ)^j)^s) / 2) * ∑ l ∈ Finset.range 9,
              ((min ((27/25 : ℝ)^i.val) ((27/25 : ℝ)^j))^l / (max ((27/25 : ℝ)^i.val) ((27/25 : ℝ)^j))^(l + 1)) *
                (∫ x, (rowPoly (rows[i.val]'i.isLt)).eval (x 2) * legendre l (x 2) ∂sphereLaw) *
                (∫ y, (rowPoly r2).eval (y 2) * legendre l (y 2) ∂sphereLaw))
        rw [hstep1]
        have hsplit : ∑ i : Fin L, ∑ j : Fin L, ((((27/25 : ℝ)^i.val)^s + ((27/25 : ℝ)^j.val)^s) / 2) * A i j =
            (1/2 : ℝ) * (∑ i : Fin L, ∑ j : Fin L, ((27/25 : ℝ)^i.val)^s * A i j) +
            (1/2 : ℝ) * (∑ i : Fin L, ∑ j : Fin L, ((27/25 : ℝ)^j.val)^s * A i j) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _; ring
        have hswap : ∑ i : Fin L, ∑ j : Fin L, ((27/25 : ℝ)^j.val)^s * A i j =
            ∑ i : Fin L, ∑ j : Fin L, ((27/25 : ℝ)^i.val)^s * A i j := by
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
          ∑ j : Fin L, ∑ l ∈ Finset.range 9,
            (((moments[i.val]'(by rw [hmom_len]; exact hi))[l]!) : ℝ) *
            (((moments[j.val]'(by rw [hmom_len]; exact j.isLt))[l]!) : ℝ) *
            ((25/27 : ℝ)^((j.val - i.val) + ((i.val - j.val) + (j.val - i.val)) * l)) := by
        simp only [profRaw, List.getElem_map, List.getElem_zipIdx, zero_add]
        rw [list_sum_zipIdx_fin_rat moments (fun other j =>
          ((List.range 9).map fun l =>
            (moments[i.val]'(by rw [hmom_len]; exact hi))[l]! * other[l]! *
              (25/27 : ℚ)^((j - i.val) + ((i.val - j) + (j - i.val)) * l)).sum)]
        refine Finset.sum_equiv (finCongr hmom_len) (fun _ => by simp) (fun j _ => ?_)
        rw [list_sum_range_fin]
        apply Finset.sum_congr rfl; intro l _
        simp only [finCongr_apply, Fin.val_cast, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat]
      have hsub_len : (profRaw.map Prod.fst).length - 1 - i.val = L - 1 - i.val :=
        congrArg (fun n => n - 1 - i.val) hlen_fst
      rw [hget, hsub_len, mul_assoc, hpow_shift i.val hi, Finset.sum_mul]
      simp only [finCongr_apply, Fin.val_cast]
      apply Finset.sum_congr rfl; intro j _
      dsimp [A]
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l hl
      have hl9 : l < 9 := Finset.mem_range.mp hl
      rw [hmom_get ⟨i.val, hi⟩ l hl9, hmom_get j l hl9]
      have hrf := hrad_factor i.val j.val l
      calc (∫ x, (rowPoly (rows[i.val]'hi)).eval (x 2) * legendre l (x 2) ∂sphereLaw) *
            (∫ y, (rowPoly (rows[j.val]'j.isLt)).eval (y 2) * legendre l (y 2) ∂sphereLaw) *
            (25/27 : ℝ)^((j.val - i.val) + ((i.val - j.val) + (j.val - i.val)) * l) *
            ((27/25 : ℝ)^i.val)^(s - 1)
          = (((27/25 : ℝ)^i.val)^(s - 1) *
              (25/27 : ℝ)^((j.val - i.val) + ((i.val - j.val) + (j.val - i.val)) * l)) *
            ((∫ x, (rowPoly (rows[i.val]'hi)).eval (x 2) * legendre l (x 2) ∂sphereLaw) *
             (∫ y, (rowPoly (rows[j.val]'j.isLt)).eval (y 2) * legendre l (y 2) ∂sphereLaw)) := by ring
        _ = _ := by rw [hrf]; ring
    rw [← hnum_eq, ← hden_eq, mul_div_mul_right _ _ hscale_pos.ne']
  rw [hquot_eq] at hbound
  refine hbound.trans ((ENNReal.ofReal_le_ofReal hceil).trans ?_)
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

end AtomicIonization.Universal
