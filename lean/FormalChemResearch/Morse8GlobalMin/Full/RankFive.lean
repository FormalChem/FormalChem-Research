module

public import FormalChemResearch.Morse8GlobalMin.Full.Diameter

@[expose] public section


/-! Coarse cluster bounds by the distance moment inequality. These suffice
for fourteen graph deletions independently of separation and localization. -/

namespace Morse8
open GeneralSoundnessKernel MorseSeparationAndTransition
set_option maxHeartbeats 1400000

private theorem pair_chord {r : ℝ} (hr : 0 ≤ r) (hv : morsePair 3 r ≤ -(3/5)) :
    16/25*((r^2)^2-2*r^2+1)-1 ≤ morsePair 3 r := by
  have hu : r ≤ 67/50 := by
    by_contra! hh
    have hc : -(3/5) < (pairRange 10 (67/50) (67/50)).1 := by decide +kernel
    have hl := ((Rat.cast_lt (K := ℝ)).mpr hc).trans_le (pairRange_sound 10 _ _
      (by decide +kernel) (by decide +kernel) _ ⟨le_rfl,le_rfl⟩).1
    push_cast at hl
    exact (not_lt_of_ge hv) (hl.trans_le
      ((morsePair_strictMonoOn (by norm_num : (0:ℝ)<3)).monotoneOn
        (show (67:ℝ)/50 ∈ Set.Ici (1:ℝ) by norm_num) (by change 1 ≤ r; linarith) hh.le))
  unfold morsePair
  rcases le_total r 1 with h|h
  · have ht : 3*(1-r) ≤ morseU 3 r-1 := by
      unfold morseU
      linarith only [Real.add_one_le_exp (3*(1-r))]
    have ha : 4/5*(1-r^2) ≤ morseU 3 r-1 := by
      nlinarith only [ht,h,sq_nonneg (1-r)]
    linarith only [pow_le_pow_left₀ (by nlinarith only [h,hr] : 0 ≤ 4/5*(1-r^2)) ha 2]
  · have hb : Real.exp (-(51/50)) ≤ 361/1000 := by
      have hq : (expRange 10 (-(51/50))).2 ≤ 361/1000 := by decide +kernel
      simpa using (expRange_sound 10 _ (by decide +kernel)).2.trans ((Rat.cast_le (K := ℝ)).mpr hq)
    let t := (r-1)*50/17
    have ht : 0 ≤ t := by unfold t; linarith
    have ht' : 0 ≤ 1-t := by unfold t; linarith
    have hc := convexOn_exp.2 (Set.mem_univ (-(51/50:ℝ))) (Set.mem_univ 0) ht ht' (by ring)
    rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,Real.exp_zero,
      show t*(-(51/50))+(1-t)*0 = 3*(1-r) by unfold t; ring] at hc
    have ha : 4/5*(r^2-1) ≤ 1-morseU 3 r := by
      unfold morseU
      have hi := mul_le_mul_of_nonneg_left hb ht
      unfold t at hi hc
      nlinarith only [hc,hi,h,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]
    linarith only [pow_le_pow_left₀ (by nlinarith only [h] : 0 ≤ 4/5*(r^2-1)) ha 2]

private theorem variance_bound {n : ℕ} (X : Config 3 n) (hn : 0 < n) :
    2*(∑ e ∈ unorderedPairs n, sqDist X e.1 e.2) - 3*(n:ℝ)^2/8 ≤
      ∑ e ∈ unorderedPairs n, sqDist X e.1 e.2 ^ 2 := by
  have hm := rank_d_distance_moment_ineq_dim3 X hn
  refine le_trans ?_ hm
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  linarith only [sq_nonneg (8*(∑ p ∈ unorderedPairs n, sqDist X p.1 p.2)-3*(n:ℝ)^2)]

private theorem rank_step {m n : ℕ} {a b : ℚ} (prior : GlobalFloor m a) (hn : 0 < n)
    (hm : n-1 = m) (ht : (n:ℚ)-1+b-a-1 ≤ -(3/5))
    (hb : b ≤ 16/25*((n.choose 2:ℚ)-3*(n:ℚ)^2/8)-(n.choose 2:ℚ)) : GlobalFloor n b := by
  intro X
  by_contra! hu
  have hd (e : Fin n × Fin n) (he : e ∈ unorderedPairs n) :
      16/25*((sqDist X e.1 e.2)^2-2*sqDist X e.1 e.2+1)-1 ≤
        morsePair 3 (morseDistance X e.1 e.2) := by
    have hh := morse_sublevel_star_budget_rmin 3 X _ _ hu.le e.1 e.2
      (ne_of_lt (Finset.mem_filter.mp he).2) (prior.restrict X {e.1} (by simpa))
    have ht' := (Rat.cast_le (K := ℝ)).mpr ht
    push_cast at ht'
    have h := pair_chord (show 0 ≤ morseDistance X e.1 e.2 from Real.sqrt_nonneg _)
      (hh.trans ht')
    rw [dist_sq] at h
    exact h
  have H := Finset.sum_le_sum hd
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    unordered_pairs_card,nsmul_eq_mul,mul_one] at H
  have ht' := (Rat.cast_le (K := ℝ)).mpr hb
  push_cast at ht'
  change (∑ p ∈ unorderedPairs n, morsePair 3 (morseDistance X p.1 p.2)) < _ at hu
  linarith only [hu,H,ht',variance_bound X hn]

theorem five_rank_floor : GlobalFloor 5 (-48/5) :=
  rank_step floor_four (by decide) rfl (by decide +kernel) (by decide +kernel)

theorem six_rank_floor : GlobalFloor 6 (-71/5) :=
  rank_step five_rank_floor (by decide) rfl (by decide +kernel) (by decide +kernel)

theorem seven_rank_floor : GlobalFloor 7 (-99/5) :=
  rank_step six_rank_floor (by decide) rfl (by decide +kernel) (by decide +kernel)


abbrev RankRow := ℕ × Finset (Fin 8)

def rankRows : List RankRow :=
  [(127,{0}),(255,{0}),(447,{0,1}),(507,{0,1}),(510,{0,1}),(951,{0,1}),
   (958,{0,1}),(1011,{0,1}),(1950,{0,1}),(8893,{0,1,2}),(8947,{0,1,2}),
   (8949,{0,1,2}),(33710,{0,1,2}),(279958,{0,1,4})]

def rankRowOK (row : RankRow) :=
  let s := row.2
  let k := ((graph row.1).filter fun e => e.1 ∈ s ∨ e.2 ∈ s).card
  decide ((s.card = 1 ∧ 7 ≤ k) ∨ (s.card = 2 ∧ 8 ≤ k) ∨ (s.card = 3 ∧ 8 ≤ k))

theorem rankRows_checked : rankRows.all rankRowOK = true := by decide +kernel

theorem rank_delete (X : Shape) (hf : CollisionFree X) (p : Equiv.Perm (Fin 8))
    (m : ℕ) (he : (weak X).image (rename p) = graph m)
    (h : m ∈ rankRows.map Prod.fst) : (target:ℝ) < E X := by
  obtain ⟨⟨n,s⟩,hr,rfl⟩ := List.mem_map.mp h
  have hc := Finset.card_image_of_injective s p.symm.injective
  have hm := incident_count X p s
  rw [he] at hm
  have ok := List.all_eq_true.mp rankRows_checked (n,s) hr
  rcases of_decide_eq_true ok with ⟨hs,hk⟩|⟨hs,hk⟩|⟨hs,hk⟩
  · change s.card = 1 at hs
    have hb := vertex_deletion_energy_lower_bound _ X (s.image p.symm) (3/10) _
      (fun r _ => morsePair_ge_neg_one 3 r) hf (by norm_num)
      (seven_rank_floor.restrict X _ (by omega)) 7 (hk.trans hm)
    rw [incident_pairs_card,hc,hs] at hb
    exact lt_of_lt_of_le (by norm_num [target,Nat.choose]) hb
  · change s.card = 2 at hs
    have hb := vertex_deletion_energy_lower_bound _ X (s.image p.symm) (3/10) _
      (fun r _ => morsePair_ge_neg_one 3 r) hf (by norm_num)
      (six_rank_floor.restrict X _ (by omega)) 8 (hk.trans hm)
    rw [incident_pairs_card,hc,hs] at hb
    exact lt_of_lt_of_le (by norm_num [target,Nat.choose]) hb
  · change s.card = 3 at hs
    have hb := vertex_deletion_energy_lower_bound _ X (s.image p.symm) (3/10) _
      (fun r _ => morsePair_ge_neg_one 3 r) hf (by norm_num)
      (five_rank_floor.restrict X _ (by omega)) 8 (hk.trans hm)
    rw [incident_pairs_card,hc,hs] at hb
    exact lt_of_lt_of_le (by norm_num [target,Nat.choose]) hb

def highDegree (row : ℕ × Fin 8) := decide
  (4 ≤ ((graph row.1).filter fun e => e.1 ∈ ({row.2} : Finset _) ∨ e.2 ∈ ({row.2} : Finset _)).card)

theorem high_degree_excluded (prior : SevenFloor) (row : ℕ × Fin 8) (h : highDegree row = true)
    (X : Shape) (hf : CollisionFree X) (p : Equiv.Perm (Fin 8))
    (he : (weak X).image (rename p) = graph row.1) : (target:ℝ) < E X := by
  have hm := incident_count X p {row.2}
  rw [he,Finset.image_singleton] at hm
  have hv := vertex_deletion_energy_lower_bound _ X {p.symm row.2} (3/10) _
    (fun r _ => morsePair_ge_neg_one 3 r) hf (by norm_num) (prior X hf _) 4
    (le_trans (of_decide_eq_true h) hm)
  rw [incident_pairs_card,Finset.card_singleton] at hv
  exact lt_of_lt_of_le (by norm_num [target,Nat.choose]) hv

end Morse8
