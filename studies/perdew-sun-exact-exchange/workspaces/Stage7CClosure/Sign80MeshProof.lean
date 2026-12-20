import Stage7CClosure.Sign80Lagrange
import Stage7CClosure.Sign80Mesh
import Stage7CClosure.PhaseNodes

noncomputable section
namespace Stage7C.Sign80.Lobatto
open Phase
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

variable {m : ℕ} {x : ℝ}

theorem unitNode_has (hm : 0 < m) (i : Fin (m+1)) : Has (unitNode m i) (node m i) := by
  have h := (circle_has.scale i.val).down hm
  rw [mul_comm Real.pi] at h
  have h' := (one_has.add (cos_has h)).down (by decide : 0 < 2)
  rw [Nat.cast_ofNat] at h'
  exact h'

theorem product_fin (f : ℕ → ℕ) (n : ℕ) :
    (product f n : ℝ) = ∏ i : Fin n, (f i.val : ℝ) := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    change ((product f n * f n : ℕ):ℝ) = _
    rw [Nat.cast_mul,ih,Fin.prod_univ_castSucc]
    rfl

theorem except_fin (i : Fin (m+1)) (f : ℕ → ℕ) :
    (product (exceptAt i f) (m+1) : ℝ) =
      ∏ j ∈ Finset.univ.erase i, (f j.val : ℝ) := by
  rw [product_fin,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [exceptAt,beq_self_eq_true,ite_true,Nat.cast_one,one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  have h : i.val ≠ j.val := fun e => (Finset.mem_erase.mp hj).1 (Fin.ext e.symm)
  rw [ite_eq_right (by simpa using h)]

theorem sep_le (hm : 0 < m) (i j : Fin (m+1)) :
    (sep m i j : ℝ) ≤ |node m i-node m j| *unit := by
  let d := (unitNode m i).sub (unitNode m j)
  have h := (unitNode_has hm i).sub (unitNode_has hm j)
  have hl : (d.lo:ℝ) ≤ (node m i-node m j)*unit := (div_le_iff₀ upos).mp h.1
  have hr : (node m i-node m j)*unit ≤ (d.hi:ℝ) := (le_div_iff₀ upos).mp h.2
  have hn (a : ℤ) : (a.toNat:ℝ) = max (a:ℝ) 0 := by
    by_cases ha : 0 ≤ a
    · rw [max_eq_left (by exact_mod_cast ha),← Int.cast_natCast,Int.toNat_of_nonneg ha]
    · rw [Int.toNat_of_nonpos (not_le.mp ha).le,Nat.cast_zero,
        max_eq_right (by exact_mod_cast (not_le.mp ha).le)]
  rw [sep,Nat.cast_max,hn,hn,Int.cast_neg]
  have nn := mul_nonneg (abs_nonneg (node m i-node m j)) upos.le
  refine max_le (max_le (hl.trans (mul_le_mul_of_nonneg_right (le_abs_self _) upos.le)) nn)
    (max_le ((neg_le_neg hr).trans ?_) nn)
  rw [← neg_mul]
  exact mul_le_mul_of_nonneg_right (neg_le_abs _) upos.le

theorem dist_ge (hm : 0 < m) {k : ℕ} (hx : Has (segment k) x) (j : Fin (m+1)) :
    |x-node m j| *unit ≤ (dist m k j:ℝ) := by
  have h := (hx.sub (unitNode_has hm j)).radius
  rw [val,Int.cast_natCast] at h
  exact (le_div_iff₀ upos).mp h

theorem den_le (hm : 0 < m) (i : Fin (m+1)) :
    (den m i:ℝ) ≤ ∏ j ∈ Finset.univ.erase i, |node m i - node m j| * (unit:ℝ) := by
  rw [den,except_fin]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => sep_le hm i j)

theorem injective (hm : 0 < m) (hd : ∀ i : Fin (m+1), 0 < den m i) :
    Function.Injective (node m) := by
  intro i j he
  by_contra h
  have h₀ : (0:ℝ) < den m i := by exact_mod_cast hd i
  have hh := h₀.trans_le (den_le hm i)
  rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ j⟩) (by simp [he])] at hh
  exact lt_irrefl _ hh

theorem ratio_ge (hm : 0 < m) {k : ℕ} (hx : Has (segment k) x) (i : Fin (m+1))
    (hd : 0 < den m i) : cardinal (node m) x i ≤ (ratio m k i:ℝ)/256 := by
  have h₀ : (0:ℝ) < den m i := by exact_mod_cast hd
  let n := product (exceptAt i (dist m k)) (m+1)
  have hbound : cardinal (node m) x i ≤ (n:ℝ)/(den m i:ℝ) := by
    have e : cardinal (node m) x i =
        (∏ j ∈ Finset.univ.erase i, |x-node m j| *(unit:ℝ)) /
        (∏ j ∈ Finset.univ.erase i, |node m i-node m j| *(unit:ℝ)) := by
      rw [cardinal,← Finset.prod_div_distrib]
      simp only [mul_div_mul_right _ _ upos.ne']
    rw [e,show (n:ℝ) = _ from except_fin i (dist m k)]
    exact div_le_div₀ (by positivity) (Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (abs_nonneg _) upos.le)
      (fun j _ => dist_ge hm hx j)) h₀ (den_le hm i)
  refine hbound.trans ((div_le_div_iff₀ h₀ (by norm_num)).mpr ?_)
  have hh := Dyad.up_spec (n*256) (den m i) h₀
  rw [Nat.cast_mul,Nat.cast_ofNat] at hh
  exact hh

theorem segment_mem (hx : x ∈ Set.Icc (0:ℝ) 1) : ∃ k < 256, Has (segment k) x := by
  let k := min 255 ⌊x*256⌋₊
  have hl : (k:ℝ) ≤ x*256 := (Nat.cast_le.mpr (min_le_right _ _)).trans
    (Nat.floor_le (mul_nonneg hx.1 (by norm_num)))
  have hr : x*256 ≤ k+1 := by
    rcases le_total 255 ⌊x*256⌋₊ with h|h
    · rw [show k = 255 from min_eq_left h]; norm_num; linarith only [hx.2]
    · rw [show k = _ from min_eq_right h]
      exact (Nat.lt_floor_add_one _).le
  refine ⟨k,by unfold k; omega,?_⟩
  norm_num [Has,segment,val,unit]
  constructor <;> linarith only [hl,hr]

theorem good {m : ℕ} (h : validMesh m = true) : Good m := by
  simp only [validMesh,Bool.and_eq_true,decide_eq_true_eq] at h
  have hm := h.1.1
  have hd (i : Fin (m+1)) : 0 < den m i := of_decide_eq_true (each_lt h.1.2 i.isLt)
  refine ⟨injective hm hd,?_,?_⟩
  · intro x hx
    by_cases he : m = 16
    · subst m
      have e : node 16 = PerdewSunSchurPSD6.physNode 0 1 := by
        funext i
        simp only [node,PerdewSunSchurPSD6.physNode,PerdewSunSchurPSD6.affineMap,
          PerdewSunSchurPSD6.lobattoNode,PerdewSunSchurPSD6.lobattoAngle,Nat.cast_ofNat]
        ring
      rw [e]
      have hp := PerdewSunSchurPSD6.physNode_prod_abs_le (by norm_num : (0:ℝ) < 1) hx
      norm_num [factor] at hp ⊢
      exact hp
    simp only [factor,ite_eq_right (by simpa using he : ¬ (m == 16) = true),Nat.cast_ofNat]
    obtain ⟨k,hk,hx'⟩ := segment_mem hx
    have he := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (each_lt h.2 hk)).1
    have he' : (product (dist m k) (m+1):ℝ)*4^(m+1) ≤ 5*(unit:ℝ)^(m+1) := by exact_mod_cast he
    have hp := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun j _ => mul_nonneg (abs_nonneg (x-node m j)) upos.le) (fun j _ => dist_ge hm hx' j)
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ← product_fin,← Finset.abs_prod] at hp
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (pow_pos upos (m+1))
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hp (by positivity)).trans he'
  · intro x hx
    obtain ⟨k,hk,hx'⟩ := segment_mem hx
    have he := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (each_lt h.2 hk)).2
    refine (Finset.sum_le_sum (fun i _ => ratio_ge hm hx' i (hd i))).trans ?_
    rw [← Finset.sum_div,← total_fin,div_le_iff₀ (by norm_num)]
    exact_mod_cast he

end Stage7C.Sign80.Lobatto
