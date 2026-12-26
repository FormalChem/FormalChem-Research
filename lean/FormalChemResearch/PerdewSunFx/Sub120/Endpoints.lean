module

public import FormalChemResearch.PerdewSunFx.Sub120.SineSeries

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

open Real MeasureTheory Set
set_option maxHeartbeats 1200000

abbrev Corner := (ℕ × ℕ) × ℤ

@[expose] def corners (m : ℕ) (p q : Band) : List Corner :=
  let z := (m:ℤ)*p.height*q.height
  [((p.stop,q.stop),z),((p.start,q.start),z),((p.start,q.stop),-z),((p.stop,q.start),-z)]

@[expose] def pairs (m : ℕ) (ps qs : List Band) :=
  ps.flatMap (fun p => qs.flatMap (corners m p))

@[expose] def atoms (rows : List FilterRow) :=
  rows.flatMap fun r => pairs r.1 r.2 r.2

noncomputable section

@[expose] def payoff (a b : ℝ) (c : Corner) : ℝ :=
  c.2 * Si (min (c.1.1*a) (c.1.2*b))

private theorem rectangle {l u r v : ℝ} (hu : l ≤ u) (hv : r ≤ v) :
    (if max l r ≤ min u v then ∫ t in max l r..min u v, sinc t else 0) =
      Si (min u v) + Si (min l r) - Si (min l v) - Si (min u r) := by
  have interval (s t : ℝ) : (∫ x in s..t, sinc x) = Si t - Si s := by
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (continuous_sinc.intervalIntegrable _ _) (continuous_sinc.intervalIntegrable _ _))
  split
  · rename_i h
    have h₁ := (le_max_left l r).trans (h.trans (min_le_right u v))
    have h₂ := (le_max_right l r).trans (h.trans (min_le_left u v))
    rw [interval,min_eq_left h₁,min_eq_right h₂]
    rcases le_total l r with h'|h'
    · rw [max_eq_right h',min_eq_left h']; ring
    · rw [max_eq_left h',min_eq_right h']; ring
  · rename_i h
    by_cases h' : l ≤ v
    · have hh : u ≤ r := le_of_not_ge fun h'' => h (max_le (le_min hu h') (le_min h'' hv))
      rw [min_eq_left (hh.trans hv),min_eq_left (hu.trans hh),min_eq_left h',min_eq_left hh]
      ring
    · have hh := le_of_not_ge h'
      rw [min_eq_right (hh.trans hu),min_eq_right (hv.trans hh),min_eq_right hh,
        min_eq_right ((hv.trans hh).trans hu)]
      ring

private theorem corner_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) (p q : Band)
    (hp : p.start ≤ p.stop) (hq : q.start ≤ q.stop) :
    (m:ℝ) * (∫ t, wave a p t * wave b q t * sinc t) =
      ((corners m p q).map (payoff a b)).sum := by
  have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) ha.le
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) hb.le
  rw [(band_integral ha hb p q).2]
  simp only [← mul_ite_zero,rectangle h₁ h₂]
  simp [corners,payoff]
  ring

private theorem column {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) (p : Band) (qs : List Band)
    (hp : p.start ≤ p.stop) (hq : ∀ q ∈ qs, q.start ≤ q.stop) :
    Integrable (fun t => wave a p t * (step qs).f (t/b) * sinc t) ∧
    (m:ℝ) * (∫ t, wave a p t * (step qs).f (t/b) * sinc t) =
      ((qs.flatMap (corners m p)).map (payoff a b)).sum := by
  induction qs with
  | nil => simp [step]
  | cons q qs ih =>
    have e (t) : (step (q :: qs)).f (t/b) = wave b q t + (step qs).f (t/b) := by
      rw [wave_support hb]; simp [step, indicator, lt_div_iff₀ hb, div_le_iff₀ hb]
    simp_rw [e,mul_add,add_mul]
    have hi := (band_integral ha hb p q).1
    have hj := ih (fun s hs => hq s (List.mem_cons_of_mem q hs))
    refine ⟨hi.add hj.1,?_⟩
    rw [integral_add hi hj.1,mul_add,corner_integral ha hb m p q hp (hq q List.mem_cons_self),
      hj.2,List.flatMap_cons,List.map_append,List.sum_append]

private theorem block {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) (ps qs : List Band)
    (hp : ∀ p ∈ ps, p.start ≤ p.stop) (hq : ∀ q ∈ qs, q.start ≤ q.stop) :
    Integrable (fun t => (step ps).f (t/a) * (step qs).f (t/b) * sinc t) ∧
    (m:ℝ) * (∫ t, (step ps).f (t/a) * (step qs).f (t/b) * sinc t) =
      ((pairs m ps qs).map (payoff a b)).sum := by
  induction ps with
  | nil => simp [step,pairs]
  | cons p ps ih =>
    have e (t) : (step (p :: ps)).f (t/a) = wave a p t + (step ps).f (t/a) := by
      rw [wave_support ha]; simp [step, indicator, lt_div_iff₀ ha, div_le_iff₀ ha]
    simp_rw [e,add_mul]
    have hi := column ha hb m p qs (hp p List.mem_cons_self) hq
    have hj := ih (fun s hs => hp s (List.mem_cons_of_mem p hs))
    refine ⟨hi.1.add hj.1,?_⟩
    rw [integral_add hi.1 hj.1,mul_add,hi.2,hj.2]
    simp only [pairs,List.flatMap_cons,List.map_append,List.sum_append]

theorem endpoint_expansion {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2^33 * G a b = ((atoms data).map (payoff a b)).sum := by
  have h : ∀ r ∈ data, ∀ p ∈ r.2, p.start ≤ p.stop := by
    intro r hr p hp
    exact (of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp data_valid.2 r hr) p hp)).2.1.le
  unfold G Envelope.superpose atoms
  generalize data = rows at h ⊢
  induction rows with
  | nil => simp
  | cons r rs ih =>
    have hr := h r List.mem_cons_self
    have e : (r.1:ℝ) * (step r.2).correction a b =
        ((pairs r.1 r.2 r.2).map (payoff a b)).sum := (block ha hb r.1 r.2 r.2 hr hr).2
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,
      mul_add]
    rw [ih (fun s hs => h s (List.mem_cons_of_mem r hs)),← e]
    push_cast
    ring

end
end FormalChemResearch.PerdewSunFx.Sub120
