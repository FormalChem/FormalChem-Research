module

public import FormalChemResearch.Morse8GlobalMin.Full.Clusters
public import FormalChemResearch.Morse8GlobalMin.Full.Retained

@[expose] public section


/-! Diameter bounds without a field grid. At fixed a+b the product
u(a)u(b) is fixed, and the remaining term is a square in u(a)+u(b). -/

namespace Morse8
open GeneralSoundnessKernel MorseSeparationAndTransition
set_option maxHeartbeats 1100000

theorem large_pair {r : ℝ} (d l : ℚ) (h : (d:ℝ) ≤ r)
    (hd : 1 ≤ d) (he : |3*(1-d)| ≤ 8) (hl : l ≤ (pairRange 10 d d).1) :
    (l:ℝ) ≤ morsePair 3 r := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  exact ((Rat.cast_le.mpr hl).trans (pairRange_sound 10 d d he he _ ⟨le_rfl,le_rfl⟩).1).trans
    ((morsePair_strictMonoOn (by norm_num : (0:ℝ)<3)).monotoneOn hd' (hd'.trans h) h)

theorem pair_field_eight {a b : ℝ} (h : 1265/512 ≤ a+b) :
    -14873/10000 ≤ morsePair 3 a + morsePair 3 b := by
  have he := (expRange_sound 10 (3*(2-1265/512)) (by decide +kernel)).2
  have hu : (expRange 10 (3*(2-1265/512))).2 ≤ 4873/20000 := by decide +kernel
  have hu' := he.trans ((Rat.cast_le (K := ℝ)).mpr hu)
  push_cast at hu'
  have ht : morseU 3 a * morseU 3 b ≤ 4873/20000 := by
    rw [morseU,morseU,← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith only [h])).trans hu'
  unfold morsePair
  linarith only [ht,sq_nonneg (morseU 3 a + morseU 3 b - 1)]

theorem pair_field_seven {a b : ℝ} (h : 303/128 ≤ a+b) :
    -1642/1000 ≤ morsePair 3 a + morsePair 3 b := by
  have he := (expRange_sound 10 (3*(2-303/128)) (by decide +kernel)).2
  have hu : (expRange 10 (3*(2-303/128))).2 ≤ 332352/1000000 := by decide +kernel
  have hu' := he.trans ((Rat.cast_le (K := ℝ)).mpr hu)
  push_cast at hu'
  have ht : morseU 3 a * morseU 3 b ≤ 332352/1000000 := by
    rw [morseU,morseU,← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith only [h])).trans hu'
  unfold morsePair
  rcases le_total (morseU 3 a + morseU 3 b) (1153/1000) with h'|h'
  · linarith only [sq_nonneg (morseU 3 a-morseU 3 b),
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2-1153/1000)
        (sub_le_sub (le_refl (2:ℝ)) h') 2]
  · linarith only [ht,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1153/1000-1)
      (sub_le_sub h' (le_refl (1:ℝ))) 2]

variable {n : ℕ}

noncomputable def pairAt (X : Config 3 n) (i j : Fin n) := morsePair 3 (morseDistance X i j)

theorem pairAt_symm (X : Config 3 n) (i j : Fin n) :
    pairAt X i j = pairAt X j i := congrArg (morsePair 3) (dist_eq X i j)

theorem field_sum {X : Config 3 n} {i j : Fin n} (hij : i ≠ j) {l : ℝ}
    (hh : ∀ a b, morseDistance X i j ≤ a+b → l ≤ morsePair 3 a + morsePair 3 b) :
    ((n-2:ℕ):ℝ)*l ≤ ∑ k ∈ others i j, (pairAt X i k + pairAt X j k) := by
  have he (k : Fin n) (_ : k ∈ others i j) : l ≤ pairAt X i k + pairAt X j k :=
    hh _ _ (by rw [dist_eq X j k]; exact dist_triangle X i k j)
  simpa only [Finset.sum_const,others_card hij,nsmul_eq_mul] using Finset.sum_le_sum he

theorem diameter_eight (prior : SevenFloor) {X : Shape} (hf : CollisionFree X)
    (hu : E X ≤ target) {i j : Fin 8} (hij : i ≠ j) :
    morseDistance X i j < 1265/512 := by
  by_contra! h
  have h₁ : -4388240251/250000000 ≤ kept (pairAt X) {j} := prior X hf j
  have h₂ : -4388240251/250000000 ≤ kept (pairAt X) {i} := prior X hf i
  rw [split_retained _ (pairAt_symm X) hij] at h₁
  rw [split_retained _ (pairAt_symm X) hij.symm,Finset.pair_comm j i,
    show others j i = others i j from Finset.erase_right_comm] at h₂
  have hc := field_sum hij (X := X) (fun _ _ hh => pair_field_eight (h.trans hh))
  have hp : (-2412/100000:ℝ) ≤ pairAt X i j := by
    simpa only [pairAt,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat] using
      large_pair (1265/512) (-2412/100000) (by simpa using h) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
  have he : E X = _ := split_all (pairAt X) (pairAt_symm X) hij
  rw [Finset.sum_add_distrib] at hc he
  norm_num [target] at hu hc
  linarith only [hu,he,h₁,h₂,hp,hc]

theorem diameter_seven (m5 : GlobalFloor 5 (retainedFloor 3)) {X : Config 3 7}
    (hu : morseEnergy 3 3 7 X ≤ (retainedFloor 1:ℝ)) {i j : Fin 7} (hij : i ≠ j) :
    morseDistance X i j < 303/128 := by
  by_contra! h
  have hc := field_sum hij (X := X) (fun _ _ hh => pair_field_seven (h.trans hh))
  have hp : (-3283/100000:ℝ) ≤ pairAt X i j := by
    simpa only [pairAt,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat] using
      large_pair (303/128) (-3283/100000) (by simpa using h) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
  have hb : (retainedFloor 3:ℝ) ≤ kept (pairAt X) {i,j} :=
    m5.restrict X {i,j} (by rw [Finset.card_pair hij])
  have he : morseEnergy 3 3 7 X = _ := split_all (pairAt X) (pairAt_symm X) hij
  norm_num [retainedFloor] at hu hc hb
  linarith only [hu,he,hb,hp,hc]

private theorem star_diameter {m : ℕ} {a b d : ℚ} (prior : GlobalFloor m a)
    (hm : n-1 = m) (hc : 1 ≤ d ∧ |3*(1-d)| ≤ 8 ∧ (n:ℚ)-1+b-a-1 < (pairRange 10 d d).1)
    {X : Config 3 n} (hu : morseEnergy 3 3 n X ≤ b) {i j : Fin n} (hij : i ≠ j) :
    morseDistance X i j < d := by
  by_contra! h
  have hs := morse_sublevel_star_budget_rmin 3 X b a hu i j hij
    (prior.restrict X {i} (by simpa))
  have ht := (Rat.cast_lt (K := ℝ)).mpr hc.2.2
  push_cast at ht
  exact (not_lt_of_ge (large_pair d _ h hc.1 hc.2.1 le_rfl)) (hs.trans_lt ht)

theorem diameter_five {X : Config 3 5} (hu : morseEnergy 3 3 5 X ≤ (retainedFloor 3:ℝ))
    {i j : Fin 5} (hij : i ≠ j) : morseDistance X i j < 411/256 := by
  simpa using star_diameter (d := 411/256) floor_four rfl (by decide +kernel) hu hij

theorem diameter_six (m5 : GlobalFloor 5 (retainedFloor 3))
    {X : Config 3 6} (hu : morseEnergy 3 3 6 X ≤ (retainedFloor 2:ℝ))
    {i j : Fin 6} (hij : i ≠ j) : morseDistance X i j < 859/512 := by
  simpa using star_diameter (d := 859/512) m5 rfl (by decide +kernel) hu hij

end Morse8
