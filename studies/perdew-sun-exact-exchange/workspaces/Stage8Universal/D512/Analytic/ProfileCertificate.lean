import Stage8Universal.D512.Analytic.ProfileMargin
noncomputable section
namespace Stage8Universal.D512.Candidate
open Stage8Universal.Core Stage8Universal.Bernstein Finset
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

private theorem sweep {f : ℕ → Bool} {n : ℕ} (h : ∀ i ≤ n, f i = true) :
    every f (n+1) = true := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [every,Bool.and_eq_true]
    exact ⟨ih (fun i hi => h i (by omega)),h _ le_rfl⟩

theorem up_val {n d : ℕ} (hd : d ≤ n) (f : ℕ → ℕ → ℝ) (x y : ℝ) :
    blend 62 n (up n d f) x y = blend 10 d f x y := by
  unfold up blend
  simp only [promoted_val hd]
  rw [axes_commute x y (fun i j => promoted 62 10 (fun l => f l j) i),axes_commute x y f]
  simp only [promoted_val (by decide +kernel : 10 ≤ 62)]

/-- Recover the lower bound for the original floor-based checker from
    the nonnegative Bernstein coefficients of the cleared polynomial. -/
theorem compare_of_margin {b : Box} {a : Table} (hz : legal b = true)
    (f : ℕ → ℕ → ℝ)
    (h : ∃ g, (∀ x y, blend 62 (61+extra b) g x y =
      factor b y ^ extra b * surfaceInt a x y + blend 10 (order b) f x y - 10) ∧
      ∀ i ≤ 62, ∀ j ≤ 61+extra b, 0 ≤ g i j) :
    Rows.compareProfile 60 b a (trunc f) = true := by
  obtain ⟨g,hg,hpos⟩ := h
  rw [legal,decide_eq_true_eq] at hz
  have hu := hz.2.2.1
  have hv := hz.2.2.2.2.1
  let s := 61+extra b
  let d := order b
  have he : extra b ≤ 8 := by unfold extra; split <;> decide +kernel
  have hd : d ≤ s := by unfold s d order extra; split <;> decide +kernel
  let r := fun i => realClear b (a i) (extra b)
  have hr (x y : ℝ) : blend 62 s r x y = factor b y ^ extra b * surfaceInt a x y := by
    simp only [blend,r,s,realClear_val hv,value_mul,surfaceInt]
  have heq (x y : ℝ) : blend 62 s g x y =
      blend 62 s (fun i j => r i j + up s d f i j + (-10)) x y := by
    rw [hg,← hr,← up_val hd]
    simp only [blend,value_add,average_const,sub_eq_add_neg]
  rw [Rows.compareProfile_eq]
  simp only [compareProfile,Bool.and_eq_true,decide_eq_true_eq,Core.nonnegative]
  refine ⟨⟨by decide +kernel,hd,hv⟩,sweep (fun i hi => sweep (fun j hj => ?_))⟩
  apply decide_eq_true
  have hp := hpos i hi j hj
  rw [blend_unique heq hi hj] at hp
  have hr' := realClear_floor hu hv (a i) (extra b) j hj
  have hu' := up_floor hd f hi hj
  have hf : 0 < (binom s d:ℝ) := by
    rw [Laguerre.binom_eq hd]
    exact_mod_cast Nat.choose_pos hd
  let c := clearDirect 61 b (a i) (extra b) j
  let v := elevateSum s d (tmp (trunc f) i) j (d+1)
  change 0 ≤ c * (binom s d:ℤ) + v
  have hgap : -(c:ℝ) ≤ (v:ℝ)/binom s d := by
    have he' : (extra b:ℝ) ≤ 8 := by exact_mod_cast he
    unfold r at hp
    unfold c v
    linarith only [hp,hr',hu',he']
  rw [le_div_iff₀ hf] at hgap
  exact_mod_cast (show 0 ≤ (c:ℝ)*(binom s d:ℝ) + (v:ℝ) by linarith)

theorem minorant_of_lower {b : Box} {p m : PieceData} {a d : ℕ} (M : ℝ)
    (ho : ordered T a d 0 pieces = true) (hz : legal b = true)
    (hp : covers b (Q+b.r) (Q+b.t) p = true)
    (hm : covers b (Q-b.t) (Q-b.r) m = true)
    {f : ℕ → ℕ → ℝ} (hf : normalized b p m = blend 10 (order b) f) :
    Minorant M pieces T b (trunc f) := by
  intro x hx y hy hc
  have bp := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).1
  have bm := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hm).1).1
  have hf' : 0 ≤ factor b y ^ extra b := pow_nonneg (factor_nn b hy) _
  apply le_trans (b := normalized b p m x y)
  · rw [hf]
    unfold surface atRow blend
    refine value_mono hx 10 0 fun i _ _ => value_mono hy _ 0 fun j _ _ => ?_
    exact Int.floor_le (f i j)
  · rw [normalized,formula hz bp bm x y hc.2.1.1]
    exact mul_le_mul_of_nonneg_left (credit_le M ho hz hp hm hx hy hc) hf'

theorem profile_sound {b : Box} {p m : PieceData} {i d : ℕ} {x : ℕ} {a : Table}
    (M : ℝ) (ho : ordered T i d 0 pieces = true) (ha : Bisect.Models x a)
    (h : certify b x p m = true) :
    Evidence M pieces T 60 b a .profile := by
  simp only [certify,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hz,hp⟩,hm⟩,hs⟩ := h
  have bp := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).1
  have bm := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hm).1).1
  obtain ⟨f,hf⟩ := surface_profile hz bp bm
  have hscore := surface_score ha hz bp bm hs
  rw [hf] at hscore
  exact ⟨_,compare_of_margin hz f hscore,minorant_of_lower M ho hz hp hm hf⟩

theorem plan_sound {t : Tree} {b : Box} {i d : ℕ} {x : ℕ} {a : Table}
    (M : ℝ) (ho : ordered T i d 0 pieces = true) (ha : Bisect.Models x a)
    (h : Plan t b x) : ProfileLeaves M t b a := by
  induction h generalizing a with
  | simple | coarse | tail => exact True.intro
  | profile p m hp => exact profile_sound M ho ha hp
  | fork _ _ il ir =>
    exact ⟨il (Bisect.split_sound ha _ false),ir (Bisect.split_sound ha _ true)⟩

end Stage8Universal.D512.Candidate
