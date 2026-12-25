module
public import Mathlib

@[expose] public section
noncomputable section
namespace FormalChemResearch.MLIPFaithfulness

open Set
variable {I J : Type*} [Fintype I]

def box (e : I → ℝ) := Icc (-e) e

omit [Fintype I] in
theorem memBox {e d : I → ℝ} : d ∈ box e ↔ ∀ i, |d i| ≤ e i :=
  ⟨fun h i => abs_le.mpr ⟨h.1 i,h.2 i⟩,
   fun h => ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩⟩

def rad (a e : I → ℝ) := |a| ⬝ᵥ e

def worst (a e : I → ℝ) (i : I) := if a i = 0 then 0 else if a i < 0 then e i else -e i

theorem adverse (a e : I → ℝ) (he : 0 ≤ e) :
    worst a e ∈ box e ∧ a ⬝ᵥ worst a e = -rad a e := by
  constructor
  · apply memBox.mpr
    intro i
    have h : 0 ≤ e i := he i
    unfold worst
    split_ifs <;> simp [abs_of_nonneg h,h]
  · unfold rad dotProduct
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change a i * worst a e i = -(|a i| * e i)
    unfold worst
    split_ifs with hz hn
    · simp [hz]
    · rw [abs_of_neg hn]; ring
    · rw [abs_of_nonneg (le_of_not_gt hn)]; ring

theorem linearBound (a : I → ℝ) {d e : I → ℝ} (hd : d ∈ box e) :
    |a ⬝ᵥ d| ≤ rad a e := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (memBox.mp hd i) (abs_nonneg _)

def score (a : I → ℝ) (b : ℝ) (x : I → ℝ) := a ⬝ᵥ x + b

theorem gap (a c x d : I → ℝ) (b f : ℝ) :
    score a b (x+d) - score c f (x+d) =
      score a b x - score c f x + (a-c) ⬝ᵥ d := by
  simp only [score,dotProduct_add,sub_dotProduct]
  ring

theorem pair (a c x e : I → ℝ) (b f : ℝ) (he : 0 ≤ e) :
    (∀ d ∈ box e, score c f (x+d) < score a b (x+d)) ↔
      rad (a-c) e < score a b x - score c f x := by
  obtain ⟨m,h⟩ := adverse (a-c) e he
  constructor
  · intro H
    have := sub_pos.mpr (H _ m)
    rw [gap] at this
    rw [h] at this
    linarith
  · intro H d hd
    apply sub_pos.mp
    rw [gap]
    linarith [(abs_le.mp (linearBound (a-c) hd)).1]

theorem winner (a : J → I → ℝ) (b : J → ℝ) (x e : I → ℝ) (he : 0 ≤ e) (i : J) :
    (∀ d ∈ box e, ∀ j ≠ i, score (a j) (b j) (x+d) < score (a i) (b i) (x+d)) ↔
    ∀ j ≠ i, rad (a i-a j) e < score (a i) (b i) x - score (a j) (b j) x :=
  ⟨fun h j hj => (pair _ _ _ _ _ _ he).mp fun d hd => h d hd j hj,
   fun h d hd j hj => (pair _ _ _ _ _ _ he).mpr (h j hj) d hd⟩

theorem openRegion [Finite J] (a : J → I → ℝ) (b : J → ℝ) (e : I → ℝ) (he : 0 ≤ e) (i : J) :
    IsOpen {x | ∀ d ∈ box e, ∀ j ≠ i, score (a j) (b j) (x+d) < score (a i) (b i) (x+d)} := by
  simp_rw [winner a b _ e he i, ofPred_forall]
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_iInter_of_finite
  intro _
  unfold score dotProduct
  exact isOpen_lt continuous_const (by fun_prop)

theorem radiusTriangle (a c e : I → ℝ) (he : 0 ≤ e) :
    rad (a-c) e ≤ rad a e + rad c e ∧
    ((∃ i, 0 < e i ∧ 0 < a i*c i) → rad (a-c) e < rad a e + rad c e) := by
  unfold rad dotProduct
  rw [← Finset.sum_add_distrib]
  have h (i : I) (_ : i ∈ Finset.univ) : |a i-c i| * e i ≤ |a i| * e i+|c i| * e i := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub _ _) (he i)
  refine ⟨Finset.sum_le_sum h, ?_⟩
  rintro ⟨i,hi,hp⟩
  apply Finset.sum_lt_sum h
  refine ⟨i,Finset.mem_univ _,?_⟩
  change |a i-c i| * e i < |a i| * e i+|c i| * e i
  rw [← add_mul]
  apply mul_lt_mul_of_pos_right _ hi
  rcases mul_pos_iff.mp hp with ⟨u,v⟩|⟨u,v⟩
  · rw [abs_of_pos u,abs_of_pos v,abs_lt]; constructor <;> linarith
  · rw [abs_of_neg u,abs_of_neg v,abs_lt]; constructor <;> linarith

theorem cancellation : let a : Fin 1 → ℝ := 1
    rad (a-a) a < 1/2 ∧ (1:ℝ)/2 < rad a a + rad a a := by
  norm_num [rad,dotProduct]

omit [Fintype I] in
theorem productOrder {A : Set I} {B : Set J} (f : I → ℝ) (g : J → ℝ)
    {l u : ℝ} (hl : IsLeast (f '' A) l) (hu : IsGreatest (g '' B) u) :
    (∀ x ∈ A, ∀ y ∈ B, g y < f x) ↔ sSup (g '' B) < sInf (f '' A) := by
  rw [hl.csInf_eq,hu.csSup_eq]
  obtain ⟨x,hx,rfl⟩ := hl.1
  obtain ⟨y,hy,rfl⟩ := hu.1
  exact ⟨fun h => h x hx y hy, fun h a ha b hb =>
    (hu.2 ⟨b,hb,rfl⟩).trans_lt (h.trans_le (hl.2 ⟨a,ha,rfl⟩))⟩

theorem jointOrder {A : Set J} (f : J → ℝ) {l : ℝ} (hl : IsLeast (f '' A) l) :
    (∀ x ∈ A, 0 < f x) ↔ 0 < sInf (f '' A) := by
  rw [hl.csInf_eq]
  obtain ⟨x,hx,rfl⟩ := hl.1
  exact ⟨fun h => h x hx,fun h a ha => h.trans_le (hl.2 ⟨a,ha,rfl⟩)⟩

theorem orderOfGap {x y u v a b : ℝ} (h : |u-x| ≤ a) (k : |v-y| ≤ b)
    (m : a+b < y-x) : u < v := by linarith [(abs_le.mp h).2,(abs_le.mp k).1]
