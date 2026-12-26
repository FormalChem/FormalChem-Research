module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Complete.Curvature

@[expose] public section

set_option synthInstance.maxSize 100000

open LJ2DSeparationAndWitness Set
namespace MorseAnd2DLJ.Reduced
open Curvature
noncomputable section

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Contraction_chord {s : Set ℝ} (hs : Convex ℝ s) (pos : ∀ x ∈ s, 0 < x)
    (k m : ℝ) (bound : ∀ x ∈ s, |42 / x^8 - 24 / x^5 - k| ≤ m)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    |g x - g y - k*(x-y)| ≤ m*|x-y| := by
  suffices h : ∀ a ∈ s, ∀ b ∈ s, a < b → |g b - g a - k*(b-a)| ≤ m*|b-a| by
    rcases lt_trichotomy x y with e|e|e
    · rw [← abs_neg, show -(g x - g y - k*(x-y)) = g y - g x - k*(y-x) by ring,abs_sub_comm x]
      exact h x hx y hy e
    · simp [e]
    · exact h y hy x hx e
  intro a ha b hb hab
  have sub := hs.ordConnected.out ha hb
  have d : DifferentiableOn ℝ g (Icc a b) :=
    fun t ht => (second (pos _ (sub ht))).differentiableAt.differentiableWithinAt
  obtain ⟨z,hz,e⟩ := exists_deriv_eq_slope g hab d.continuousOn (d.mono Ioo_subset_Icc_self)
  have h := sub (Ioo_subset_Icc_self hz)
  rw [(second (pos _ h)).deriv,eq_div_iff (sub_pos.mpr hab).ne'] at e
  rw [← e, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (bound z h) (abs_nonneg _)

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Contraction_shortChord {x y : ℝ} (hx : x ∈ band) (hy : y ∈ band) :
    |g x - g y - 24*(x-y)| ≤ 18*|x-y| := by
  refine _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Contraction_chord (s:=band) (convex_Icc _ _) (fun t h => by linarith [h.1]) 24 18 ?_ hx hy
  intro t ht
  have p : 0 < t := by linarith [ht.1]
  rw [abs_le]
  constructor <;> field_simp
  · linarith [pow_le_pow_left₀ p.le ht.2 3,pow_le_pow_left₀ p.le ht.2 8]
  · linarith [pow_le_pow_left₀ (by norm_num) ht.1 3,pow_le_pow_left₀ (by norm_num) ht.1 8]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Contraction_longChord {x y : ℝ} (hx : 26/10 ≤ x) (hy : 26/10 ≤ y) :
    |g x - g y| ≤ 1/4*|x-y| := by
  have h (t : ℝ) (ht : 26/10 ≤ t) : |42/t^8 - 24/t^5 - 0| ≤ 1/4 := by
    have p : 0 < t := by linarith
    have u : 24/t^5 ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [pow_le_pow_left₀ (by norm_num) ht 5]
    have v : 42/t^8 ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [pow_le_pow_left₀ (by norm_num) ht 8]
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ 24/t^5 by positivity,show 0 ≤ 42/t^8 by positivity]
  simpa using _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Contraction_chord (s:=Ici (26/10)) (convex_Ici _) (fun t ht => by simp at ht; linarith)
    0 (1/4) h hx hy

def sideStep (s b : ℝ) := s - (g s + g (4*s-b))/24
def baseStep (s b : ℝ) := b - (g b - g (4*s-b))/24

theorem contraction {s b t c r : ℝ} (hs : s ∈ band) (hb : b ∈ band)
    (ht : t ∈ band) (hc : c ∈ band) (ds : |s-t| ≤ r) (db : |b-c| ≤ r) :
    |sideStep s b - sideStep t c| ≤ 5/6*r ∧ |baseStep s b - baseStep t c| ≤ 5/6*r := by
  have ha : 26/10 ≤ 4*s-b := by linarith [hs.1,hb.2]
  have hd : 26/10 ≤ 4*t-c := by linarith [ht.1,hc.2]
  have dd : |4*s-b-(4*t-c)| ≤ 5*r := by
    rw [abs_le] at ds db ⊢
    constructor <;> linarith
  have u := abs_le.mp ((_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Contraction_longChord ha hd).trans (mul_le_mul_of_nonneg_left dd (by norm_num)))
  have v := abs_le.mp ((_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Contraction_shortChord hs ht).trans (mul_le_mul_of_nonneg_left ds (by norm_num)))
  have w := abs_le.mp ((_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Contraction_shortChord hb hc).trans (mul_le_mul_of_nonneg_left db (by norm_num)))
  have p := (abs_nonneg _).trans ds
  unfold sideStep baseStep
  constructor <;> rw [abs_le] <;> constructor <;> linarith

abbrev side : ℝ := 996028590262/1000000000000
abbrev base : ℝ := 1004170207321/1000000000000

theorem locate {s b : ℝ} (hs : s ∈ band) (hb : b ∈ band)
    (h : sideStep s b = s) (k : baseStep s b = b) :
    |s-side| ≤ 1/1000000000 ∧ |b-base| ≤ 1/1000000000 := by
  have u : |sideStep side base - side| ≤ 1/6000000000 := by
    norm_num [sideStep,side,base,g]
  have v : |baseStep side base - base| ≤ 1/6000000000 := by
    norm_num [baseStep,side,base,g]
  have e := contraction hs hb (show side ∈ band by norm_num [side,band])
    (show base ∈ band by norm_num [base,band]) (le_max_left _ _) (le_max_right _ _)
  rw [h,k] at e
  have a := abs_sub_le s (sideStep side base) side
  have d := abs_sub_le b (baseStep side base) base
  have finish (x : ℝ) (hx : x ≤ 5/6*x + 1/6000000000) : x ≤ 1/1000000000 := by
    linarith
  apply max_le_iff.mp
  apply finish
  exact max_le (a.trans (add_le_add e.1 u)) (d.trans (add_le_add e.2 v))

theorem unique {s b t c : ℝ} (hs : s ∈ band) (hb : b ∈ band)
    (ht : t ∈ band) (hc : c ∈ band)
    (h : sideStep s b = s) (k : baseStep s b = b)
    (i : sideStep t c = t) (j : baseStep t c = c) : s = t ∧ b = c := by
  have e := contraction hs hb ht hc (le_max_left _ _) (le_max_right _ _)
  rw [h,k,i,j] at e
  have p := max_le e.1 e.2
  have m : max |s-t| |b-c| ≤ 0 := by linarith
  simpa [sub_eq_zero] using max_le_iff.mp m
end
end MorseAnd2DLJ.Reduced
