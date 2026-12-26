module

public import FormalChemResearch.Morse8GlobalMin.Full.KernelSoundness

@[expose] public section


/-! Column-major integer dual for an affine relaxation on the unit box.
Column 0 is the constant 1. The low 128 bits of a term identify a row
and its nonnegative multiplier. No Python-computed residual is trusted.
The claim is conditional on feasibility for the supplied rational rows. -/

namespace Morse8

noncomputable def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, data => (data % 2^321) :: unpack n (data >>> 321)

structure Column where
  index : ℕ
  cost : ℤ
  entries : List ℕ

def label (w : ℕ) := w % 2^128
def weight (k : ℕ) := k >>> 16
def coeff (w : ℕ) : ℤ := ((w >>> 128 : ℕ):ℤ) - 2^192

def contribution (c : Column) : ℤ :=
  (c.entries.map fun w => (weight (label w):ℤ) * coeff w).sum

def residual (c : Column) := c.cost + contribution c

def minimumTerm (c : Column) :=
  if c.index = 0 then residual c else min 0 (residual c)

def dualValue (cs : List Column) : ℤ := (cs.map minimumTerm).sum

noncomputable def rowTerm (k : ℕ) (c : Column) (z : ℕ → ℝ) :=
  ((c.entries.map fun w => if label w = k then (coeff w:ℝ) else 0).sum) * z c.index

noncomputable def primal (cs : List Column) (z : ℕ → ℝ) :=
  (cs.map fun c => (c.cost:ℝ) * z c.index).sum

def Feasible (cs : List Column) (z : ℕ → ℝ) : Prop :=
  z 0 = 1 ∧ (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
    ∀ k, (cs.map fun c => rowTerm k c z).sum ≤ 0

private theorem column_identity (s : Finset ℕ) (c : Column) (z : ℕ → ℝ)
    (h : ∀ w ∈ c.entries, label w ∈ s) :
    (contribution c:ℝ) * z c.index = ∑ k ∈ s, (weight k:ℝ) * rowTerm k c z := by
  obtain ⟨i,cost,entries⟩ := c
  simp only [contribution,rowTerm,List.map_map,Int.cast_list_sum] at *
  induction entries with
  | nil => simp
  | cons w ws ih =>
    have hw := h w List.mem_cons_self
    have ht := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons,List.sum_cons,add_mul,mul_add,
      Finset.sum_add_distrib,ht]
    simp [hw,ite_mul,mul_ite,mul_assoc]

private theorem column_floor (c : Column) (z : ℕ → ℝ)
    (h : z 0 = 1) (hb : ∀ i, 0 ≤ z i ∧ z i ≤ 1) :
    (minimumTerm c:ℝ) ≤ (residual c:ℝ)*z c.index := by
  unfold minimumTerm
  split
  · rename_i hi
    simp [hi,h]
  · push_cast
    rcases le_total (0:ℝ) (residual c) with hp|hn
    · exact (min_le_left _ _).trans (mul_nonneg hp (hb _).1)
    · exact (min_le_right _ _).trans (by simpa using mul_le_mul_of_nonpos_left (hb c.index).2 hn)

private theorem aggregate (s : Finset ℕ) (cs : List Column) (z : ℕ → ℝ)
    (h : z 0 = 1) (hb : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (hs : ∀ c ∈ cs, ∀ w ∈ c.entries, label w ∈ s) :
    (dualValue cs:ℝ) ≤ primal cs z +
      ∑ k ∈ s, (weight k:ℝ)*(cs.map fun c => rowTerm k c z).sum := by
  induction cs with
  | nil => simp [primal,dualValue]
  | cons c cs ih =>
    have ht := ih (fun d hd => hs d (List.mem_cons_of_mem _ hd))
    have hl := column_floor c z h hb
    rw [residual,Int.cast_add,add_mul,column_identity s c z (hs c List.mem_cons_self)] at hl
    simp only [dualValue,primal,List.map_cons,List.sum_cons,Int.cast_add,mul_add,
      Finset.sum_add_distrib] at ht ⊢
    linarith only [hl,ht]

theorem dual_sound (cs : List Column) (z : ℕ → ℝ) (hf : Feasible cs z) :
    (dualValue cs:ℝ) ≤ primal cs z := by
  let s := (cs.flatMap fun c => c.entries.map label).toFinset
  have hs : ∀ c ∈ cs, ∀ w ∈ c.entries, label w ∈ s :=
    fun c hc w hw => List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨w,hw,rfl⟩⟩)
  refine (aggregate s cs z hf.1 hf.2.1 hs).trans (add_le_of_nonpos_right ?_)
  exact Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hf.2.2 k)

theorem ray_sound (cs : List Column) (h : 0 < dualValue cs) :
    ¬ ∃ z, Feasible cs z ∧ primal cs z = 0 := by
  rintro ⟨z,hz,he⟩
  have hpos : (0:ℝ) < dualValue cs := by exact_mod_cast h
  exact (not_lt_of_ge ((dual_sound cs z hz).trans_eq he)) hpos

theorem relaxation_sound (cs : List Column)
    (h : -2204290079 * (2:ℤ)^140 < dualValue cs * 100000000)
    (z : ℕ → ℝ) (hz : Feasible cs z) :
    (-2204290079:ℝ)/100000000 < primal cs z / 2^140 := by
  rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
  have hr := (Int.cast_lt (R := ℝ)).mpr h
  push_cast at hr
  norm_num at hr ⊢
  exact hr.trans_le (mul_le_mul_of_nonneg_right (dual_sound cs z hz) (by norm_num))

end Morse8
