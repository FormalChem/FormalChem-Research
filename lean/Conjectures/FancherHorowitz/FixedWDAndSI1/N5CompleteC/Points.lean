import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Families

/-! Homogeneous points and their evaluation against one separating
functional. Positive integer sums preserve a strict loss. -/

open Finset
namespace FancherHorowitz.FixedWDAndSI1.N5

structure Pt where
  mass : ℤ
  mat : Mat

def zeroPt : Pt := ⟨0, fun _ _ => 0⟩

def Pt.add (p q : Pt) : Pt := ⟨p.mass + q.mass, fun i j => p.mat i j + q.mat i j⟩
def Pt.scale (n : ℕ) (p : Pt) : Pt := ⟨n * p.mass, fun i j => n * p.mat i j⟩

def vertices (c : Chart) (fs : List Witness) : List Pt := fs.map fun f => ⟨1,f.mat c⟩

abbrev Mix := List (Nat × Nat)

def mix (B : List Pt) : Mix → Pt
  | [] => zeroPt
  | (j,n) :: l => (Pt.scale n (B[j]?.getD zeroPt)).add (mix B l)

def proper (B : List Pt) (l : Mix) : Bool :=
  !l.isEmpty && l.all fun t => t.1 < B.length && 0 < t.2

noncomputable section
variable (u : V → ℝ) (d : K → ℝ) (b : ℝ)

def value (p : Pt) : ℝ :=
  (∑ i, u i * ∑ k, (p.mat i k : ℝ) * d k) + (p.mass : ℝ) * b

def Loss (B : List Pt) : Prop := ∀ p ∈ B, value u d b p < 0

theorem value_add (p q : Pt) :
    value u d b (p.add q) = value u d b p + value u d b q := by
  simp only [value, Pt.add, Int.cast_add, add_mul, sum_add_distrib, mul_add]
  ring

theorem value_scale (p : Pt) (n : ℕ) :
    value u d b (p.scale n) = n * value u d b p := by
  simp only [value, Pt.scale, Int.cast_mul, Int.cast_natCast, mul_assoc, ← mul_sum]
  rw [mul_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem loss_mix {B : List Pt} (h : Loss u d b B) (l : Mix) (hl : proper B l) :
    value u d b (mix B l) < 0 := by
  induction l with
  | nil => simp [proper] at hl
  | cons an l ih =>
    obtain ⟨j,n⟩ := an
    simp [proper] at hl
    rw [mix, value_add, value_scale, List.getElem?_eq_getElem hl.1.1, Option.getD_some]
    have hn : (0 : ℝ) < n := by exact_mod_cast hl.1.2
    apply add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hn (h _ (List.getElem_mem _)))
    by_cases he : l = []
    · simp [he, mix, value, zeroPt]
    exact (ih (by simp [proper, he]; exact hl.2)).le

variable (c : Chart) (q : V → V → ℝ) (v : V → ℝ)

def bias : ℝ := ∑ i, ∑ j, q i j * (v i - v j) * liftData c d (i,j)

theorem energy_value {G : Graph} (α : TreeFamily G) :
    circulationEnergy q v (liftData c d) α =
      value (flowObservable v q) d (bias d c q v) ⟨1,fun r => c.col r (α r).parent⟩ := by
  simp only [value, Int.cast_one, one_mul, flowObservable, bias, circulationEnergy,
    factor, mul_add, sum_add_distrib, sum_mul, mul_assoc]

theorem lost_vertices {es : List Edge} (fs : List Witness)
    (hf : fs.all (fun f => f.check es c)) (h : ¬ Wins (graph es) q v (liftData c d)) :
    Loss (flowObservable v q) d (bias d c q v) (vertices c fs) := by
  intro p hp
  obtain ⟨f,hf',rfl⟩ := List.mem_map.mp hp
  obtain ⟨α,hu,he⟩ := f.sound (List.all_eq_true.mp hf _ hf')
  by_contra! hn
  refine h ⟨α,hu,?_⟩
  rw [energy_value]
  simp only [he]; exact hn

private theorem erase_shift {G : Graph} (α : TreeFamily G) (r : V)
    (D : Edge → ℝ) (x : V → ℝ) (h : ∀ i j, G i j → D (i,j) = x i + liftData c d (i,j)) :
    G_factor D α r = (∑ i, x i) - x r + G_factor (liftData c d) α r := by
  rw [G_factor_eq_cutTreeScore, G_factor_eq_cutTreeScore, ← sum_erase_eq_sub (mem_univ r)]
  unfold cutTreeScore
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i hi => h _ _ ((α r).valid_edge i (mem_erase.mp hi).1)

theorem reduce_data {es : List Edge} (hc : c.Valid es) (hq : Circulation (graph es) q)
    (D : Edge → ℝ) (h : ∀ d, Wins (graph es) q v (liftData c d)) : Wins (graph es) q v D := by
  let x (i : V) := D (i,c.base i)
  let f (k : K) := D (c.free k) - x (c.free k).1
  have he (i j) (hij : graph es i j) : D (i,j) = x i + liftData c f (i,j) := by
    unfold liftData
    rcases hc.2.2 i j hij with hh | ⟨k,hk⟩
    · subst j
      have hn (k : K) : c.free k ≠ (i,c.base i) := fun he => hc.2.1 k (by rw [he])
      simp [hn,x]
    rw [sum_eq_single k]
    · simp [f, hk]
    · exact fun l _ hl => ite_eq_right (fun h' => hl (hc.1 l k (h'.trans hk.symm)))
    · simp
  obtain ⟨α,hu,hw⟩ := h f
  refine ⟨α,hu,hw.trans_eq ?_⟩
  have hz : (∑ i, ∑ j, q i j * (v i - v j)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← sum_mul, ← sum_mul, hq.balance]
  conv_lhs => rw [← add_zero (circulationEnergy ..), ← zero_mul (∑ i, x i), ← hz]
  simp only [circulationEnergy, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : graph es i j
  · rw [erase_shift f c α i D x he, he i j hij]
    ring
  simp [hq.support i j hij]

end
end FancherHorowitz.FixedWDAndSI1.N5
