module

public import FormalChemResearch.ZZUnimodality.Factorization
public import FormalChemResearch.ZZUnimodality.CombFamily
public import FormalChemResearch.ZZUnimodality.Transfer

@[expose] public section
noncomputable section
namespace FormalChemResearch.ZZ.Comb
open Finset Polynomial
open scoped Classical

def atIndex (i : Fin 3) (n : ℕ) := point (3*n+i.val)
def segment (i : Fin 3) (a b : ℕ) := (Ico a b).image (atIndex i)
def F (i : Fin 3) (a b : ℕ) := shifted (segment i a b)

variable (i : Fin 3) {a b n : ℕ}

theorem earlier_index (h : a < n) :
    atIndex i a ≠ atIndex i n ∧ (lattice.Adj (atIndex i a) (atIndex i n) ↔ a = parent n) := by
  have hp := previous (m := 3*a+i.val) (n := 3*n+i.val) (by omega)
  rw [show (3*n+i.val)/3 = n by omega, show (3*n+i.val)%3 = i.val by omega] at hp
  refine ⟨hp.1.symm, ?_⟩
  rw [SimpleGraph.adj_comm]
  exact hp.2.trans (by omega)

theorem segment_step (h : a < b) :
    segment i a b = insert (atIndex i a) (segment i (a+1) b) := by
  have he : Ico a b = insert a (Ico (a+1) b) := by
    ext x
    simp only [mem_Ico,mem_insert]
    omega
  rw [segment,he,image_insert]
  rfl

theorem segment_delete (h : a < b) :
    F i a b = F i (a+1) b + (X+1)*shifted (avoid lattice (atIndex i a) (segment i (a+1) b)) := by
  have hn : atIndex i a ∉ segment i (a+1) b := by
    intro he
    obtain ⟨x,hx,he⟩ := mem_image.mp he
    exact (earlier_index i (mem_Ico.mp hx).1).1 he.symm
  rw [F, segment_step i h, shifted_add hn]
  rfl

theorem filtered_segment (s : System)
    (h : ∀ n, n ∈ Ico (a+1) b → (atIndex i n ∈ s ↔ a ≠ parent n))
    (hs : s ⊆ segment i (a+1) b) :
    avoid lattice (atIndex i a) (segment i (a+1) b) = s := by
  ext x
  rw [avoid,mem_filter]
  by_cases hx : x ∈ segment i (a+1) b
  · obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    rw [h n hn, (earlier_index i (mem_Ico.mp hn).1).2]
    exact and_iff_right hx
  · exact iff_of_false (fun he => hx he.1) (fun he => hx (hs he))

theorem index_mem {n : ℕ} : atIndex i n ∈ segment i a b ↔ a ≤ n ∧ n < b := by
  have hinj : Function.Injective (atIndex i) := by
    intro x y he
    rcases lt_trichotomy x y with h|h|h
    · exact ((earlier_index i h).1 he).elim
    · exact h
    · exact ((earlier_index i h).1 he.symm).elim
  simp [segment, mem_image, hinj.eq_iff]

theorem path_step (h : a < b) (ha : a%6 ≠ 0) (ha' : a%6 ≠ 2) :
    F i a b = F i (a+1) b + (X+1)*F i (a+2) b := by
  rw [segment_delete i h, filtered_segment i (segment i (a+2) b)]
  · rfl
  · intro n hn
    rw [index_mem]
    rw [mem_Ico] at hn
    unfold parent
    split <;> omega
  · apply image_mono
    intro n hn
    rw [mem_Ico] at hn ⊢
    omega

theorem split_arm (h : a%6 = 0) (l : a < n) (u : n ≤ a+3) (hb : a+3 ≤ b) :
    F i n b = F i n (a+3) * F i (a+3) b := by
  have he : Ico n b = Ico n (a+3) ∪ Ico (a+3) b := by
    ext j
    simp only [mem_Ico,mem_union]
    omega
  rw [F,segment,he,image_union]
  apply shifted_mul
  intro x hx y hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
  rw [mem_Ico] at hj hk
  have hp := earlier_index i (a := j) (n := k) (by omega)
  refine ⟨hp.1, fun e => ?_⟩
  have := hp.2.mp e
  unfold parent at this
  split at this <;> omega

theorem single (a : ℕ) : shifted {atIndex i a} = 1+(X+1) := by
  rw [show ({atIndex i a} : System) = insert (atIndex i a) ∅ by rfl, shifted_add (by simp)]
  simp [shifted,avoid,ind_empty]

theorem short_arm (h : a%6 = 0) :
    F i (a+1) (a+3) = 1+2*(X+1) := by
  rw [path_step i (by omega : a+1 < a+3) (by omega) (by omega)]
  have he : segment i (a+2) (a+3) = {atIndex i (a+2)} := by
    rw [segment_step i (by omega)]
    simp [segment]
  rw [F,he,single]
  simp [F,segment,shifted,ind_empty]
  ring

theorem fork (h : a%6 = 0) (hb : a+4 ≤ b) :
    F i a b = F i (a+1) b + (X+1)*((1+(X+1))*F i (a+4) b) := by
  let s := insert (atIndex i (a+2)) (segment i (a+4) b)
  have hs : s ⊆ segment i (a+1) b := by
    apply insert_subset (by rw [index_mem]; omega)
    apply image_mono
    intro n hn
    rw [mem_Ico] at hn ⊢
    omega
  have he : ∀ n, n ∈ Ico (a+1) b → (atIndex i n ∈ s ↔ a ≠ parent n) := by
    intro n hn
    rw [mem_Ico] at hn
    have heq : atIndex i n = atIndex i (a+2) ↔ n = a+2 := by
      constructor
      · intro e
        rcases lt_trichotomy n (a+2) with hl|hl|hl
        · exact ((earlier_index i hl).1 e).elim
        · exact hl
        · exact ((earlier_index i hl).1 e.symm).elim
      · exact congrArg _
    simp only [s,mem_insert,heq,index_mem,parent]
    split <;> omega
  rw [segment_delete i (by omega : a < b), filtered_segment i s he hs]
  have eq : s = {atIndex i (a+2)} ∪ segment i (a+4) b := by simp [s]
  rw [eq, shifted_mul, single]
  · rfl
  · intro x hx y hy
    rw [mem_singleton] at hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    rw [mem_Ico] at hn
    subst x
    have hp := earlier_index i (a := a+2) (n := n) (by omega)
    refine ⟨hp.1,fun e => ?_⟩
    have := hp.2.mp e
    unfold parent at this
    split at this <;> omega

theorem arm_transfer (k : ℕ) (a : ℕ) (ha : a%6 = 0) :
    (F i a (a+6*k+1),F i (a+1) (a+6*k+1)) = transfer k := by
  induction k generalizing a with
  | zero =>
    have h : segment i a (a+1) = {atIndex i a} := by
      rw [segment_step i (by omega)]
      simp [segment]
    simp only [Nat.mul_zero,add_zero,F,h,single,transfer]
    simp [shifted,segment,ind_empty]
    ring
  | succ k ih =>
    let b := a+6*(k+1)+1
    have hb : a+6 < b := by unfold b; omega
    have hnext : (F i (a+6) b,F i (a+7) b) = transfer k := by
      rw [show b = a+6+6*k+1 by unfold b; omega]
      exact ih (a+6) (by omega)
    change (F i a b,F i (a+1) b) = _
    rw [transfer, ← hnext, fork i ha (by omega : a+4 ≤ b),
      split_arm i ha (by omega : a < a+1) (by omega) (by omega : a+3 ≤ b),
      short_arm i ha,
      path_step i (by omega : a+3 < b) (by omega) (by omega),
      path_step i (by omega : a+4 < b) (by omega) (by omega),
      path_step i (by omega : a+5 < b) (by omega) (by omega)]
    simp [w,v,r,z]
    constructor <;> ring

end FormalChemResearch.ZZ.Comb
