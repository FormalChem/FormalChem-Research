module

public import FormalChemResearch.Morse8GlobalMin.Full.Potential

@[expose] public section


/-! Direct bounds for physical_shells/*.scalar.json.gz. We use the recorded
virial multiplier and prove the recorded floor analytically. This bypasses
interpolation on the 128-cell grid. -/

namespace Morse8
open GeneralSoundnessKernel MorseSeparationAndTransition GeneralRigidityUniqueness
abbrev Shape := Config 3 8
abbrev Pair := Fin 8 × Fin 8
noncomputable abbrev E := morseEnergy 3 3 8

noncomputable def tilted (t r : ℝ) :=
  morsePair 3 r - t * (r * ((morseU 3 r)^2 - morseU 3 r))

def inner (t x a : ℚ) :=
  -1 - (t*(1+(a-1-x)/3))^2 / (4*(1-t*(2-x)/3))

def outer (t r u : ℚ) := (u-1)^2 - 1 + t*r*u*(1-u)

private theorem inner_bound (t x a : ℚ) (ht : 0 ≤ t) (hx : 0 < 1-t*(2-x)/3)
    (ha : Real.exp x ≤ a) (r : ℝ) : (inner t x a : ℝ) ≤ tilted t r := by
  let u := morseU 3 r
  have hu : 0 < u := Real.exp_pos _
  have ht' : (0 : ℝ) ≤ t := by exact_mod_cast ht
  have hc : 0 < 1-(t:ℝ)*(2-x)/3 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hx
  unfold inner tilted morsePair
  push_cast
  change _ ≤ (u-1)^2 - 1 - t*(r*(u^2-u))
  by_cases h : 1 ≤ u
  · have htan : (1 + x - 3*(1-r))*u ≤ a := by
      have hv := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((x:ℝ) - 3*(1-r))) hu.le
      have he : Real.exp ((x:ℝ) - 3*(1-r))*u = Real.exp x := by
        unfold u morseU
        rw [← Real.exp_add, sub_add_cancel]
      rw [he] at hv
      exact le_trans (by linarith only [hv]) ha
    have h₁ := mul_le_mul_of_nonneg_right htan (mul_nonneg ht' (sub_nonneg.mpr h))
    let c := 1-(t:ℝ)*(2-x)/3
    let b := (t:ℝ)*(1+(a-1-x)/3)
    have h₂ : -(b^2/(4*c)) ≤ c*(u-1)^2 - b*(u-1) := by
      rw [neg_le, le_div_iff₀ (by unfold c; positivity)]
      nlinarith only [sq_nonneg (2*c*(u-1)-b)]
    dsimp [c,b] at h₂
    linarith only [h₁,h₂]
  · have hr : 0 ≤ r := by
      by_contra! hneg
      apply h
      exact Real.one_le_exp_iff.mpr (by linarith)
    have hv : u^2-u ≤ 0 := by
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos hu.le (sub_nonpos.mpr (le_of_not_ge h))]
    have h₁ := mul_nonpos_of_nonneg_of_nonpos ht' (mul_nonpos_of_nonneg_of_nonpos hr hv)
    have h₂ := div_nonneg (sq_nonneg ((t:ℝ)*(1+(a-1-x)/3))) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hc.le)
    linarith only [h₁,h₂,sq_nonneg (u-1)]

theorem outer_bound (t b v : ℚ) (ht : 0 ≤ t) (hb : 0 ≤ b) (htb : t*b ≤ 1)
    (hv : v ≤ 1/2) (he : morseU 3 b ≤ v) (r : ℝ) (hr : b ≤ r) :
    (outer t b v : ℝ) ≤ tilted t r := by
  let u := morseU 3 r
  have hu : 0 < u := Real.exp_pos _
  have huv : u ≤ (v:ℝ) := (Real.exp_le_exp.mpr
    (show 3*(1-r) ≤ 3*(1-(b:ℝ)) by linarith)).trans he
  have hv' : (v:ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr hv
  have ht' : (0:ℝ) ≤ t := by exact_mod_cast ht
  have hb' : (0:ℝ) ≤ b := by exact_mod_cast hb
  have htb' : (t:ℝ)*b ≤ 1 := by exact_mod_cast htb
  have h₁ := mul_nonneg (mul_nonneg ht' (sub_nonneg.mpr hr)) (mul_nonneg hu.le
    (show 0 ≤ 1-u by linarith))
  have h₂ := mul_nonneg (sub_nonneg.mpr huv) (add_nonneg (show (0:ℝ) ≤ 1 by norm_num)
    (mul_nonneg (sub_nonneg.mpr htb') (show 0 ≤ 1-(v:ℝ)-u by linarith)))
  unfold outer tilted morsePair
  push_cast
  change _ ≤ (u-1)^2 - 1 - t*(r*(u^2-u))
  linarith only [h₁,h₂]

theorem atRadius (r v : ℚ) (hr : |3*(1-r)| ≤ 8)
    (hv : (expRange 10 (3*(1-r))).2 ≤ v) : morseU 3 (r:ℝ) ≤ v := by
  have h := (expRange_sound 10 _ hr).2.trans ((Rat.cast_le (K := ℝ)).mpr hv)
  push_cast at h
  exact h

def weakRadius : ℚ := 160397 / 100000
def weakU : ℚ := 163343 / 1000000
def outerU : ℚ := 223131 / 1000000

private theorem weakExp : morseU 3 (weakRadius:ℝ) ≤ weakU :=
  atRadius _ _ (by decide +kernel) (by decide +kernel)

theorem weak_tilt_floor {s : ℝ} (h : (weakRadius:ℝ) ≤ s) :
    -(23430/100000) ≤ tilted (3/10) s := by
  have he := outer_bound (3/10) weakRadius weakU (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) weakExp s h
  have hl : -(23430/100000) ≤ outer (3/10) weakRadius weakU := by decide +kernel
  simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] using
    ((Rat.cast_le (K := ℝ)).mpr hl).trans he

private theorem outerExp : morseU 3 ((3/2:ℚ):ℝ) ≤ outerU :=
  atRadius _ _ (by decide +kernel) (by decide +kernel)

structure Scalar where
  count : ℕ
  weight : ℕ
  pivot : ℚ
  cap : ℚ
  floor : ℚ

def Scalar.mult (c : Scalar) : ℚ := c.weight / 4096

noncomputable def Scalar.check (w : ℕ) (c : Scalar) : Bool :=
  let t := c.mult
  decide (w+c.count ≤ 28 ∧ |c.pivot| ≤ 8 ∧ (expRange 10 c.pivot).2 ≤ c.cap ∧
    0 < 1-t*(2-c.pivot)/3 ∧ t*weakRadius ≤ 1 ∧ t*(3/2) ≤ 1 ∧
    target < c.floor ∧
    c.floor ≤ (w:ℚ)*outer t weakRadius weakU + (c.count:ℚ)*outer t (3/2) outerU +
      ((28 - (w+c.count) : ℕ):ℚ)*inner t c.pivot c.cap)

def Shell (X : Shape) (w k : ℕ) : Prop :=
  ∃ W O : Finset Pair, W ⊆ unorderedPairs 8 ∧ O ⊆ unorderedPairs 8 \ W ∧
    W.card = w ∧ O.card = k ∧
    (∀ p ∈ W, (weakRadius:ℝ) ≤ morseDistance X p.1 p.2) ∧
    (∀ p ∈ O, ((3/2:ℚ):ℝ) ≤ morseDistance X p.1 p.2)

private theorem bucket (S : Finset Pair) (f : Pair → ℝ) (l : ℚ)
    (h : ∀ p ∈ S, (l:ℝ) ≤ f p) : S.card * (l:ℝ) ≤ ∑ p ∈ S, f p := by
  simpa using Finset.sum_le_sum h

theorem scalar_sound (w : ℕ) (c : Scalar) (hc : c.check w = true)
    (X : Shape) (hf : CollisionFree X) (hs : Stationary E X) (hd : Shell X w c.count) :
    (target:ℝ) < c.floor ∧ (c.floor:ℝ) ≤ E X := by
  unfold Scalar.check at hc
  obtain ⟨_,hp,hcap,hc',hw,ho,hf',hbound⟩ := of_decide_eq_true hc
  obtain ⟨W,O,hW,hO,rfl,hk,hwr,hor⟩ := hd
  refine ⟨(Rat.cast_lt (K := ℝ)).mpr hf', ?_⟩
  let f (p : Pair) := tilted c.mult (morseDistance X p.1 p.2)
  have ht : 0 ≤ c.mult := by unfold Scalar.mult; positivity
  have hw' := bucket W f (outer c.mult weakRadius weakU) fun p h =>
    outer_bound _ _ _ ht (by decide +kernel) hw (by decide +kernel) weakExp _ (hwr p h)
  have ho' := bucket O f (outer c.mult (3/2) outerU) fun p h =>
    outer_bound _ _ _ ht (by decide +kernel) ho (by decide +kernel) outerExp _ (hor p h)
  let I := (unorderedPairs 8 \ W) \ O
  have hi := bucket I f (inner c.mult c.pivot c.cap) fun _ _ =>
    inner_bound _ _ _ ht hc' ((expRange_sound 10 _ hp).2.trans ((Rat.cast_le (K := ℝ)).mpr hcap)) _
  have hI : I.card = 28 - (W.card+c.count) := by
    rw [Finset.card_sdiff_of_subset hO, Finset.card_sdiff_of_subset hW, hk, unordered_pairs_card,
      Nat.sub_sub]
    rfl
  have hv : (∑ p ∈ unorderedPairs 8, f p) = E X := by
    unfold f tilted
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, morse_stationary_virial_zero
      (by norm_num : (0:ℝ) < 3) X hf hs, mul_zero, sub_zero]
    rfl
  have hfull := (Rat.cast_le (K := ℝ)).mpr hbound
  push_cast at hfull
  rw [← hv, ← Finset.sum_sdiff hW, ← Finset.sum_sdiff hO]
  rw [hI] at hi
  rw [hk] at ho'
  unfold I at hi
  linarith only [hi, hw', ho', hfull]

theorem batch_sound (w : ℕ) (cs : List Scalar) (ok : cs.all (Scalar.check w) = true)
    (c : Scalar) (hc : c ∈ cs) (X : Shape) (hf : CollisionFree X) (hs : Stationary E X)
    (hd : Shell X w c.count) : (target:ℝ) < c.floor ∧ (c.floor:ℝ) ≤ E X :=
  scalar_sound w c (List.all_eq_true.mp ok c hc) X hf hs hd

end Morse8
