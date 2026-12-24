import Conjectures.Mohar.Extensions.StarInertia
import Conjectures.Mohar.Extensions.NonProjectivePlaneGaps
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

namespace MoharExtensions.Star
open Matrix Finset MoharGeneral
open private lower_median_gt_of_tail_count from Conjectures.Mohar.Extensions.NonProjectivePlaneGaps
open private proj_le from Conjectures.Mohar.Extensions.StarInertia
set_option maxHeartbeats 1000000
noncomputable section

private def J (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => 1

variable {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]

private theorem regularJ {k : ℕ} (hk : ∀ i, H.degree i = k) :
    H.adjMatrix ℝ * J n = (k:ℝ) • J n ∧ J n * H.adjMatrix ℝ = (k:ℝ) • J n := by
  constructor <;> ext i j <;> simp [J, hk]

private theorem compl : Hᶜ.adjMatrix ℝ = J n - 1 - H.adjMatrix ℝ := by
  ext i j
  by_cases hij : i = j
  · subst j; simp [J]
  by_cases ha : H.Adj i j <;> simp [J, SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj, hij, ha]

private theorem JJ : J n * J n = (n:ℝ) • J n := by
  ext; simp [Matrix.mul_apply, J]

private theorem js : (J n)ᵀ = J n := rfl

private theorem low (A P : Matrix (Fin n) (Fin n) ℝ) (hs : P.IsSymm) (hi : P*P = P)
    (r c : ℝ) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (he : A = r • (1 - P) + c • J n - (2:ℝ) • P) : Projection A P := by
  refine ⟨hs,hi,fun x => ?_⟩
  have h1 : x ⬝ᵥ (J n *ᵥ x) = (∑ i,x i)^2 := by
    simp [dotProduct, mulVec, J, pow_two, sum_mul]
  rw [he, sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, sub_mulVec,
    one_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, dotProduct_sub, h1]
  simp only [smul_eq_mul]
  linarith [mul_nonneg hr (sub_nonneg.mpr (proj_le hs hi x)), mul_nonneg hc (sq_nonneg (∑ i,x i))]

private def proj := if n = 10 then
    (1/3:ℝ) • (1 - H.adjMatrix ℝ) + (1/15:ℝ) • J n
  else if n = 16 then (1/4:ℝ) • ((2:ℝ) • 1 - H.adjMatrix ℝ) + (1/16:ℝ) • J n
  else 0

private theorem petersen (h : H.IsSRGWith 10 3 0 1) : Projection (H.adjMatrix ℝ) (proj H) := by
  have hn : n = 10 := by simpa using h.card
  obtain ⟨ha,hb⟩ := regularJ H h.regular
  have hs := h.matrix_eq (α := ℝ)
  rw [pow_two, compl, ← Nat.cast_smul_eq_nsmul ℝ, zero_smul, one_smul, add_zero] at hs
  norm_num at ha hb hs
  have hj := JJ (n := n)
  rw [show (n:ℝ) = 10 by exact_mod_cast hn] at hj
  rw [proj, ite_eq_left hn]
  apply low _ _ _ _ 1 (1/5) (by norm_num) (by norm_num)
  · module
  · unfold IsSymm
    rw [transpose_add, transpose_smul, transpose_smul, transpose_sub,
      transpose_one, H.transpose_adjMatrix, js]
  · simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, hs, ha,hb,hj]
    module

private theorem sixteen (h : H.IsSRGWith 16 6 2 2) : Projection (H.adjMatrix ℝ) (proj H) := by
  have hn : n = 16 := by simpa using h.card
  obtain ⟨ha,hb⟩ := regularJ H h.regular
  have hs := h.matrix_eq (α := ℝ)
  rw [pow_two, compl] at hs
  simp only [← Nat.cast_smul_eq_nsmul ℝ] at hs
  norm_num at ha hb hs
  have hj := JJ (n := n)
  rw [show (n:ℝ) = 16 by exact_mod_cast hn] at hj
  rw [proj, ite_eq_right (by omega : n ≠ 10), ite_eq_left hn]
  apply low _ _ _ _ 2 (1/4) (by norm_num) (by norm_num)
  · module
  · unfold IsSymm
    rw [transpose_add, transpose_smul, transpose_smul, transpose_sub, transpose_smul,
      transpose_one, H.transpose_adjMatrix, js]
  · simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, hs, ha,hb,hj]
    module

private theorem singleton (h : n = 1) : Projection (H.adjMatrix ℝ) (proj H) := by
  subst n
  have he : H.adjMatrix ℝ = 0 := by
    ext i j
    rw [Subsingleton.elim i j]
    simp
  simp only [proj, show ¬ (1:ℕ) = 10 by decide, show ¬ (1:ℕ) = 16 by decide, ite_false, he]
  exact ⟨by simp [IsSymm], by simp, fun x => by simp⟩

private theorem proj_diag (i : Fin n) : proj H i i =
    if n = 10 then (2:ℝ)/5 else if n = 16 then 9/16 else 0 := by
  unfold proj
  split_ifs <;> norm_num [J]

private theorem proj_trace : (proj H).trace =
    (if n = 10 then (4:ℝ) else 0) + (if n = 16 then 9 else 0) := by
  simp only [Matrix.trace, Matrix.diag_apply, proj_diag, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  split_ifs <;> first | omega | norm_num [*]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
  (F : ∀ i, SimpleGraph (Fin (m i))) [∀ i, DecidableRel (F i).Adj]
  (hub : ι) (r : ∀ i, Fin (m i))

/-- A singleton is allowed only at the hub (the external-hub construction).
The internal-hub construction uses only strongly regular blocks. -/
def Blocks : Prop := ∀ i, (i = hub ∧ m i = 1) ∨
  (F i).IsSRGWith 10 3 0 1 ∨ (F i).IsSRGWith 16 6 2 2

abbrev Vertex (m : ι → ℕ) := Σ i, Fin (m i)

def center : Vertex m → ℝ := fun v => if v.1 = hub then (Pi.single (r v.1) 1 : Fin (m v.1) → ℝ) v.2 else 0
def leaves : Vertex m → ℝ := fun v => if v.1 = hub then 0 else (Pi.single (r v.1) 1 : Fin (m v.1) → ℝ) v.2

def base : Matrix (Vertex m) (Vertex m) ℝ := blockDiagonal' fun i => (F i).adjMatrix ℝ
private def P : Matrix (Vertex m) (Vertex m) ℝ := blockDiagonal' fun i => proj (F i)

/-- Exact adjacency condition for adding one undirected bridge per nonhub block. -/
def Bridged (G : SimpleGraph (Vertex m)) [DecidableRel G.Adj] : Prop :=
  G.adjMatrix ℝ = base F + vecMulVec (center hub r) (leaves hub r) +
    vecMulVec (leaves hub r) (center hub r)

private theorem block_vec (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ)
    (x : Vertex m → ℝ) (i : ι) (j : Fin (m i)) :
    (blockDiagonal' M *ᵥ x) ⟨i,j⟩ = (M i *ᵥ (fun k => x ⟨i,k⟩)) j := by
  rw [mulVec, dotProduct, Fintype.sum_sigma]
  rw [sum_eq_single i]
  · simp [Matrix.mulVec, dotProduct]
  · intro b _ hb
    simp [blockDiagonal'_apply_ne _ _ _ (Ne.symm hb)]
  simp

private theorem global_proj (h : Blocks F hub) : Projection (base F) (P F) := by
  have hp (i : ι) : Projection ((F i).adjMatrix ℝ) (proj (F i)) := by
    rcases h i with ⟨_,hi⟩|hi|hi
    · exact singleton _ hi
    · exact petersen _ hi
    exact sixteen _ hi
  constructor
  · unfold IsSymm P
    rw [blockDiagonal'_transpose]
    congr 1; funext i; exact (hp i).sym
  · rw [P, ← blockDiagonal'_mul]
    congr 1; funext i; exact (hp i).idem
  intro x
  simp only [dotProduct, Fintype.sum_sigma, P, base, block_vec, mul_sum]
  exact sum_le_sum fun i _ => by
    simpa only [dotProduct, mul_sum] using (hp i).lower (fun j => x ⟨i,j⟩)

private theorem leaf_data (h : Blocks F hub) :
    let e := center hub r
    let u := leaves hub r
    e ⬝ᵥ u = 0 ∧ e ⬝ᵥ e = 1 ∧ u ⬝ᵥ u = (Fintype.card ι:ℝ)-1 ∧
    2/5*(u ⬝ᵥ u) ≤ u ⬝ᵥ (P F *ᵥ u) ∧ e ⬝ᵥ (P F *ᵥ u) = 0 ∧
    (m hub ≠ 1 → 2/5 ≤ e ⬝ᵥ (P F *ᵥ e)) := by
  intro e u
  have hsmall (i : ι) (hi : m i ≠ 1) : 2/5 ≤ proj (F i) (r i) (r i) := by
    rw [proj_diag]
    rcases h i with ⟨_,h1⟩|h10|h16
    · exact (hi h1).elim
    · norm_num [show m i = 10 by simpa using h10.card]
    norm_num [show m i = 16 by simpa using h16.card]
  have el (i : ι) : (fun j => e ⟨i,j⟩) =
      if i = hub then (Pi.single (r i) 1 : Fin (m i) → ℝ) else 0 := by
    by_cases hi : i = hub <;> simp [hi, e, center] ; rfl
  have ul (i : ι) : (fun j => u ⟨i,j⟩) =
      if i = hub then 0 else (Pi.single (r i) 1 : Fin (m i) → ℝ) := by
    by_cases hi : i = hub <;> simp [hi, u, leaves] ; rfl
  have dot (x y : Vertex m → ℝ) :
      x ⬝ᵥ y = ∑ i, (fun j => x ⟨i,j⟩) ⬝ᵥ (fun j => y ⟨i,j⟩) := Fintype.sum_sigma _
  have pd (x y : Vertex m → ℝ) : x ⬝ᵥ (P F *ᵥ y) =
      ∑ i, (fun j => x ⟨i,j⟩) ⬝ᵥ (proj (F i) *ᵥ (fun j => y ⟨i,j⟩)) := by
    rw [dot]; simp only [P, block_vec]
  have one (i : ι) :
      (Pi.single (r i) 1 : Fin (m i) → ℝ) ⬝ᵥ Pi.single (r i) 1 = 1 := by simp
  have diag (i : ι) : (Pi.single (r i) 1 : Fin (m i) → ℝ) ⬝ᵥ (proj (F i) *ᵥ Pi.single (r i) 1) =
      proj (F i) (r i) (r i) := by simp [single_dotProduct]
  simp only [pd, dot e u, dot e e, dot u u, el, ul]
  refine ⟨sum_eq_zero fun i _ => ?_, ?_, ?_, ?_, sum_eq_zero fun i _ => ?_, ?_⟩
  · split <;> simp
  · rw [sum_eq_single hub] <;> simp_all only [ite_true, not_true_eq_false,
      mem_univ, IsEmpty.forall_iff]
    intro b _ hb; simp
  · have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨hub⟩
    rw [← add_sum_erase _ _ (mem_univ hub)]
    simp only [ite_true, zero_dotProduct, zero_add]
    rw [sum_congr rfl (fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1, one] :
      ∀ i ∈ univ.erase hub, _ = (1:ℝ))]
    simp [card_erase_of_mem, Nat.cast_sub hn]
  · rw [mul_sum]
    apply sum_le_sum; intro i _
    by_cases hi : i = hub
    · simp [hi]
    rw [ite_eq_right hi, one, diag, mul_one]
    exact hsmall i fun h1 => hi ((h i).elim And.left fun h' => by
      rcases h' with h'|h' <;> have := h'.card <;> simp [h1] at this)
  · split <;> simp
  intro hm
  rw [sum_eq_single hub]
  · rw [ite_eq_left rfl, diag]; exact hsmall _ hm
  · intro b _ hb; simp [hb]
  simp

private def number (m : ι → ℕ) (k : ℕ) := (univ.filter fun i => m i = k).card

private theorem partition (h : Blocks F hub) :
    let a := number m 10
    let b := number m 16
    let c := if m hub = 1 then 1 else 0
    Fintype.card (Vertex m) = 10*a+16*b+c ∧ Fintype.card ι = a+b+c ∧
      (P F).trace = 4*(a:ℝ)+9*b := by
  intro a b c
  have hc : number m 1 = c := by
    have he : (univ.filter fun i => m i = 1) = if m hub = 1 then {hub} else ∅ := by
      ext i
      have hh : m i = 1 → i = hub := by
        intro hi
        rcases h i with he|he|he
        · exact he.1
        all_goals have := he.card; simp [hi] at this
      split <;> simp <;> grind
    unfold number c; rw [he]; split <;> simp
  have hh (i : ι) : m i = 1 ∨ m i = 10 ∨ m i = 16 := by
    rcases h i with he|he|he
    · exact Or.inl he.2
    · exact Or.inr (Or.inl (by simpa using he.card))
    exact Or.inr (Or.inr (by simpa using he.card))
  have hs (k l : ℕ) : ∑ i, (if m i = k then l else 0) = l*number m k := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]; rfl
  refine ⟨?_,?_,?_⟩
  · have he (i : ι) : m i = (if m i = 10 then 10 else 0) +
        (if m i = 16 then 16 else 0) + (if m i = 1 then 1 else 0) := by
      rcases hh i with e|e|e <;> simp [e]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [sum_congr rfl (fun i _ => he i), sum_add_distrib, sum_add_distrib, hs, hs, hs,
      one_mul, hc]
  · have he (i : ι) : 1 = (if m i = 10 then 1 else 0) +
        (if m i = 16 then 1 else 0) + (if m i = 1 then 1 else 0) := by
      rcases hh i with e|e|e <;> simp [e]
    have ht := sum_congr (s₁ := univ) rfl (fun i _ => he i)
    rw [sum_add_distrib, sum_add_distrib, hs, hs, hs, hc] at ht
    simpa using ht
  rw [P, trace_blockDiagonal']
  simp only [proj_trace, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  dsimp [a,b,number]
  ring

private theorem total_deg (G : SimpleGraph (Vertex m)) [DecidableRel G.Adj]
    (h : Blocks F hub) (hg : Bridged F hub r G) :
    ∑ v, (G.degree v : ℝ) = 30*(number m 10:ℝ)+96*number m 16+2*((Fintype.card ι:ℝ)-1) := by
  let x : Vertex m → ℝ := fun _ => 1
  have ee : center hub r ⬝ᵥ x = 1 := by
    rw [dotProduct, Fintype.sum_sigma, sum_eq_single hub]
    · simp [center,x,Pi.single_apply]
    · intro i _ hi; simp [center,hi]
    simp
  have eu : leaves hub r ⬝ᵥ x = (Fintype.card ι:ℝ)-1 := by
    have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨hub⟩
    rw [dotProduct, Fintype.sum_sigma, ← add_sum_erase _ _ (mem_univ hub)]
    have he (i : ι) (hi : i ∈ univ.erase hub) : ∑ j, leaves hub r ⟨i,j⟩ * x ⟨i,j⟩ = 1 := by
      simp [leaves,x,Pi.single_apply,(mem_erase.mp hi).1]
    rw [sum_congr rfl he]
    simp [leaves,card_erase_of_mem,Nat.cast_sub hn]
  have hw (i : ι) : ∑ j, ((F i).degree j : ℝ) =
      (if m i = 10 then (30:ℝ) else 0) + (if m i = 16 then 96 else 0) := by
    rcases h i with h1|h10|h16
    · have he : Subsingleton (Fin (m i)) := by rw [h1.2]; infer_instance
      simp [h1.2]
    · have he : m i = 10 := by simpa using h10.card
      rw [sum_congr rfl (fun j _ => show ((F i).degree j : ℝ) = (3:ℝ) from by exact_mod_cast h10.regular j), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num [he]
    have he : m i = 16 := by simpa using h16.card
    rw [sum_congr rfl (fun j _ => show ((F i).degree j : ℝ) = (6:ℝ) from by exact_mod_cast h16.regular j), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [he]
  have hb : x ⬝ᵥ (base F *ᵥ x) = 30*(number m 10:ℝ)+96*number m 16 := by
    rw [dotProduct, Fintype.sum_sigma]
    have hd (i : ι) (j : Fin (m i)) : (base F *ᵥ x) ⟨i,j⟩ = ((F i).degree j : ℝ) := by
      rw [base,block_vec]
      simp [x]
    simp only [hd, x, one_mul, hw, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
    unfold number; ring
  have he : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = ∑ v, (G.degree v : ℝ) := by
    apply sum_congr rfl
    intro i _
    simp [x]
  have hv (y w : Vertex m → ℝ) : vecMulVec y w *ᵥ x = (w ⬝ᵥ x) • y := by
    rw [vecMulVec_mulVec]; ext i; simp [mul_comm]
  rw [← he, hg, add_mulVec, add_mulVec, hv, hv, dotProduct_add, dotProduct_add, hb,
    dotProduct_smul, dotProduct_smul, dotProduct_comm x (center hub r),
    dotProduct_comm x (leaves hub r), ee, eu]
  simp only [smul_eq_mul]; ring

/-- Both modes of the simple star-bridge construction. The nontrivial order
condition excludes the isolated hub with no blocks. -/
theorem star_bridge_exclusion (G : SimpleGraph (Vertex m)) [DecidableRel G.Adj]
    [Nonempty (Vertex m)] (h : Blocks F hub) (hg : Bridged F hub r G)
    (hn : 1 < Fintype.card (Vertex m)) :
    let avg := (∑ v, (G.degree v : ℝ)) / (Fintype.card (Vertex m):ℝ)
    2 < avg ∧ -Real.sqrt (avg-1) < (adjHermitian G).eigenvalues₀
      ⟨Fintype.card (Vertex m) / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ := by
  classical
  intro avg
  let a := number m 10
  let b := number m 16
  let c : ℕ := if m hub = 1 then 1 else 0
  let N := Fintype.card (Vertex m)
  have hc : c ≤ 1 := by unfold c; split <;> omega
  obtain ⟨hn',hi',ht⟩ := partition F hub h
  change N = 10*a + 16*b + c at hn'
  change Fintype.card ι = a+b+c at hi'
  change (P F).trace = 4*(a:ℝ)+9*b at ht
  change 1 < N at hn
  have hab : 1 ≤ a+b := by omega
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hnR : (N:ℝ) = 10*a+16*b+c := by exact_mod_cast hn'
  have havg : avg*N = 30*(a:ℝ)+96*b+2*(a+b+c-1:ℝ) := by
    unfold avg
    rw [div_mul_cancel₀ _ hn0.ne', total_deg F hub r G h hg, hi']
    push_cast; rfl
  have habR : 1 ≤ (a:ℝ)+b := by exact_mod_cast hab
  have hcR : (c:ℝ) ≤ 1 := by exact_mod_cast hc
  have ha0 : 0 ≤ (a:ℝ) := by positivity
  have hb0 : 0 ≤ (b:ℝ) := by positivity
  have hc0 : 0 ≤ (c:ℝ) := by positivity
  have hd : 61/25 < avg := by
    apply (mul_lt_mul_iff_of_pos_right hn0).mp
    linarith
  let s := Real.sqrt (avg-1)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = avg-1 := Real.sq_sqrt (by linarith)
  have hs' : 6/5 < s := by nlinarith
  refine ⟨by linarith, lower_median_gt_of_tail_count G (-s) ?_⟩
  let t := Fintype.card {i // eigenvalue G i ≤ -s}
  change 2*t < N
  obtain ⟨heu,hee,hu,hpu,hpe,hpe'⟩ := leaf_data F hub r h
  have hu' : leaves hub r ⬝ᵥ leaves hub r = 0 ∨ 1 ≤ leaves hub r ⬝ᵥ leaves hub r := by
    rw [hu]
    rcases eq_or_lt_of_le (show 1 ≤ Fintype.card ι by omega) with he|he
    · left; rw [← he]; norm_num
    right
    have : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast he
    linarith
  obtain ⟨hhi,hlo⟩ := star_count G (global_proj F hub h) (center hub r)
    (leaves hub r) hg heu hee hu' hpu hpe s hs'
  by_cases hba : a < b
  · have hR : (a:ℝ)+1 ≤ b := by exact_mod_cast hba
    have hav : 5 < avg := (mul_lt_mul_iff_of_pos_right hn0).mp (by linarith)
    have htr : (t:ℝ) ≤ 1 := hhi (by nlinarith)
    have htn : t ≤ 1 := by exact_mod_cast htr
    omega
  have hR : (b:ℝ) ≤ a := by exact_mod_cast le_of_not_gt hba
  have hav : avg < 5 := (mul_lt_mul_iff_of_pos_right hn0).mp (by linarith)
  obtain ⟨hle,hstrict⟩ := hlo (by nlinarith)
  rw [ht] at hle hstrict
  have htn : t ≤ 4*a+9*b := by exact_mod_cast hle
  by_cases he : a = b ∧ c = 0
  · have he' : (a:ℝ) = b := by exact_mod_cast he.1
    have hc' : (c:ℝ) = 0 := by exact_mod_cast he.2
    have hv : 106/25 < avg := (mul_lt_mul_iff_of_pos_right hn0).mp (by linarith)
    have hm : m hub ≠ 1 := by
      intro h1
      have : c = 1 := by simp [c,h1]
      omega
    have hp : 0 < leaves hub r ⬝ᵥ leaves hub r := by
      rw [hu]
      have : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast (show 2 ≤ Fintype.card ι by omega)
      linarith
    have ht' := hstrict (by nlinarith) hp (hpe' hm)
    have ht'' : t+1 ≤ 4*a+9*b := by exact_mod_cast ht'
    omega
  omega

end
end MoharExtensions.Star
