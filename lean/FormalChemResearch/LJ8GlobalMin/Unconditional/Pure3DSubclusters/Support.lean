module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DSubclusters.Geometry
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DSubclusters.PairBounds

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel
namespace Pure3DSubclusters
noncomputable section
open Finset

def energy (b c : ℝ) := 3 * ljPair b + 6 * ljPair c + ljPair (axis b c)

structure Box (b c : ℝ) : Prop where
  bmin : 1 ≤ b
  bmax : b ≤ 1005/1000
  cmin : 995/1000 ≤ c
  cmax : c ≤ 1

structure Region (X : Config 5) : Prop where
  lo : 24/10 ≤ q X tip
  hi : q X tip ≤ 27/10
  edges : ∀ p ∈ rest, 9/10 ≤ q X p ∧ q X p ≤ 108/100

theorem region_of_low {X : Config 5} (hx : CollisionFree X)
    (hmax : ∀ p ∈ unorderedPairs 5, q X p ≤ q X tip)
    (he : ljEnergy X ≤ -9103852/1000000) : Region X := by
  have h : ∑ p ∈ unorderedPairs 5, loss (q X p) ≤ 896148/1000000 := by
    rw [loss_sum]; linarith
  have ha := diameter_lower hx hmax h
  rw [split] at h
  have hr : ∑ p ∈ rest, loss (q X p) ≤ 36/1000 := by
    have hh := loss_mono (by norm_num) ha
    linarith [show (8602:ℝ)/10000 ≤ loss (24/10) by norm_num [loss]]
  refine ⟨ha, ?_, ?_⟩
  · by_contra! h'
    have hh := loss_mono (by norm_num) h'.le
    have hn : 0 ≤ ∑ p ∈ rest, loss (q X p) := sum_nonneg (fun _ _ => sq_nonneg _)
    have ht : 896148/1000000 < loss (27/10) := by norm_num [loss]
    linarith
  · intro p hp
    refine ⟨?_, (rest_bound (by norm_num) (hr.trans_lt (by norm_num [loss] :
      (36:ℝ)/1000 < loss (108/100))) p hp).le⟩
    by_contra! h'
    have hh := loss_scale (rest_pos hx hp) h'.le (show 9 ≤
      ((9/10:ℝ)⁻¹ + (9/10:ℝ)⁻¹ ^ 2 + (9/10:ℝ)⁻¹ ^ 3)^2 by norm_num)
    have hs : loss (q X p) ≤ 36/1000 :=
      (single_le_sum (f := fun i => loss (q X i)) (fun _ _ => sq_nonneg _) hp).trans hr
    nlinarith

theorem box_axis {b c : ℝ} (h : Box b c) :
    26/10 ≤ axis b c ∧ axis b c ≤ 27/10 := by
  unfold axis; obtain ⟨_,_,_,_⟩ := h
  constructor <;> linarith

theorem variance_bounds {X : Config 5} {b c : ℝ} (hr : Region X) (h : Box b c) :
    0 ≤ variance X b c ∧ variance X b c ≤ 11/100 := by
  refine ⟨by unfold variance; positivity, ?_⟩
  have hh : ∀ p ∈ rest, err X b c p ^ 2 ≤ 121/10000 := by
    intro p hp
    obtain ⟨hl,hu⟩ := hr.edges p hp
    obtain ⟨_,_,_,_⟩ := h
    unfold err target
    split <;> nlinarith
  apply (sum_le_sum hh).trans
  norm_num [show rest.card = 9 by decide]

theorem long_cost {a d S D : ℝ} (ha : 24/10 ≤ a) (ha' : a ≤ 27/10)
    (hd : 26/10 ≤ d) (hd' : d ≤ 27/10) (hD : 0 ≤ D) (hD' : D ≤ 11/100)
    (hs : S^2 ≤ 3/10*D) (hg : d - a ≤ 10/3*S + 5/2*D) :
    ljPair d - slope d * (10/3*S) - 3*D ≤ ljPair a := by
  obtain ⟨hl,hu⟩ := slope_bounds hd hd'
  have hy : (10/3*S + 5/2*D)^2 ≤ 9*D := by
    linarith [mul_le_mul_of_nonneg_left hD' hD, sq_nonneg (10/3*S - 5/2*D)]
  have ht := mul_le_mul_of_nonneg_right
    (show 0 ≤ slope d + 1/5*(10/3*S + 5/2*D + (d-a)) by linarith) (sub_nonneg.mpr hg)
  linarith only [long_support ha hd, hy, ht, mul_le_mul_of_nonneg_right hu hD, hD]

theorem split_energy (X : Config 5) :
    ljEnergy X = (∑ p ∈ rest, ljPair (q X p)) + ljPair (q X tip) :=
  split (fun p => ljPair (q X p))

theorem support {X : Config 5} {b c ε : ℝ} (hr : Region X) (h : Box b c)
    (hb : (slope b - slope (axis b c) * (10/3) * (2/15))^2 ≤ ε)
    (hc : (slope c - slope (axis b c) * (10/3) * (-1/5))^2 ≤ ε) :
    energy b c + variance X b c - 9*ε ≤ ljEnergy X := by
  have hs : ∀ p ∈ rest, ljPair (target b c p) +
      slope (axis b c) * (10/3) * (err X b c p * coeff p) + 4 * err X b c p ^ 2 - ε ≤
      ljPair (q X p) := by
    intro p hp
    obtain ⟨hl,hu⟩ := hr.edges p hp
    obtain ⟨_,_,_,_⟩ := h
    rw [mul_comm (err X b c p), ← mul_assoc]
    unfold err coeff target
    split
    · exact perturb hl hu (by linarith) (by linarith) hc
    · exact perturb hl hu (by linarith) (by linarith) hb
  have he : (∑ p ∈ rest, ljPair (target b c p)) = 3*ljPair b + 6*ljPair c := by
    rw [rest_sum]
    norm_num [target,Fin.lt_def]; ring
  have ht := sum_le_sum hs
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,he,sum_const,nsmul_eq_mul,
    show rest.card = 9 by decide] at ht
  norm_num only [Nat.cast_ofNat] at ht
  obtain ⟨hd,hd'⟩ := box_axis h
  obtain ⟨hD,hD'⟩ := variance_bounds hr h
  have hl := long_cost hr.lo hr.hi hd hd' hD hD' (linear_sq X b c)
    (axis_control hr.lo (by linarith [h.bmin]) hd')
  rw [split_energy]
  unfold energy variance
  unfold linear variance at hl
  linarith only [ht,hl]

end
end Pure3DSubclusters
