import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.VariationalBridge

namespace W4Ionization.Universal

set_option maxHeartbeats 1200000
set_option maxRecDepth 50000

-- Prefix and suffix fields, with powers of 103 cleared at each step.
private def pre (l : ℕ) (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => 100^l * (pre l f n + 103^(l*n) * f n)

private def post (l : ℕ) (f : ℕ → ℤ) (i : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => 103^(l*(n+1)) * f i + 100^l * post l f (i+1) n

private theorem factor (l n : ℕ) :
    (103:ℚ)^(l*(n+1)) * (100/103:ℚ)^l = 100^l * 103^(l*n) := by
  rw [Nat.mul_succ, pow_add, div_pow]
  field_simp

private theorem pre_eq (l : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    (pre l f n : ℚ) = (103:ℚ)^(l*n) *
      ∑ j ∈ Finset.range n, (f j:ℚ) * (100/103:ℚ)^((n-j)*l) := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    rw [pre, Int.cast_mul, Int.cast_add, ih, Int.cast_mul, Int.cast_pow, Int.cast_pow,
      Int.cast_ofNat, Int.cast_ofNat, Finset.sum_range_succ]
    have h : ∑ j ∈ Finset.range n, (f j:ℚ) * (100/103:ℚ)^((n+1-j)*l) =
        (100/103:ℚ)^l * ∑ j ∈ Finset.range n, (f j:ℚ) * (100/103:ℚ)^((n-j)*l) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show n+1-j = n-j+1 by omega, Nat.succ_mul, pow_add]
      ring
    rw [h, show n+1-n = 1 by omega, one_mul, mul_add (103 ^ _ : ℚ),
      ← mul_assoc, factor, mul_comm (f n : ℚ), ← mul_assoc, factor]
    ring

private theorem post_eq (l : ℕ) (f : ℕ → ℤ) (i n : ℕ) :
    (post l f i n : ℚ) = (103:ℚ)^(l*n) *
      ∑ j ∈ Finset.range n, (f (i+j):ℚ) * (100/103:ℚ)^(j*l) := by
  induction n generalizing i with
  | zero => simp [post]
  | succ n ih =>
    rw [post, Int.cast_add, Int.cast_mul, Int.cast_mul, ih, Int.cast_pow, Int.cast_pow,
      Int.cast_ofNat, Int.cast_ofNat, Finset.sum_range_succ']
    have h : ∑ j ∈ Finset.range n, (f (i+(j+1)):ℚ) * (100/103:ℚ)^((j+1)*l) =
        (100/103:ℚ)^l * ∑ j ∈ Finset.range n, (f (i+1+j):ℚ) * (100/103:ℚ)^(j*l) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show i+(j+1) = i+1+j by omega, Nat.succ_mul, pow_add]
      ring
    rw [h, Nat.zero_mul, pow_zero, mul_one, Nat.add_zero i, mul_add (103 ^ _ : ℚ),
      ← mul_assoc ((103:ℚ)^(l*(n+1))), factor]
    ring

-- Keep the row count fixed so a suffix depends only on its length.
private def suffix (l : ℕ) (f : ℕ → ℤ) (total : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => 103^(l*(n+1)) * f (total-(n+1)) + 100^l * suffix l f total n

private theorem suffix_eq (l : ℕ) (f : ℕ → ℤ) (total i n : ℕ) (h : i+n = total) :
    suffix l f total n = post l f i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [suffix, post, show total - (n+1) = i by omega, ih (i+1) (by omega)]

private def field (K l : ℕ) (f : ℕ → ℤ) (i n : ℕ) : ℤ :=
  103^(K-l*i) * pre l f i + 103^(K-(l+1)*(n-i)) * suffix (l+1) f n (n-i)

private theorem field_eq (K l : ℕ) (f : ℕ → ℤ) (i n : ℕ) (hi : i ≤ n)
    (hk : (l+1)*n ≤ K) :
    (field K l f i n : ℚ) = (103:ℚ)^K *
      ∑ j ∈ Finset.range n, (f j:ℚ) * (100/103:ℚ)^((j-i)+((i-j)+(j-i))*l) := by
  have h1 : l*i ≤ K := (Nat.mul_le_mul (Nat.le_succ l) hi).trans hk
  have h2 : (l+1)*(n-i) ≤ K := (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hk
  rw [field, suffix_eq _ _ n i (n-i) (by omega), Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow,
    Int.cast_ofNat, pre_eq, post_eq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h1,
    ← mul_assoc ((103:ℚ)^_), ← pow_add, Nat.sub_add_cancel h2, ← mul_add]
  congr 1
  conv_rhs => arg 1; rw [← Nat.add_sub_of_le hi]
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    simp [Nat.sub_eq_zero_of_le hj.le]
  · apply Finset.sum_congr rfl
    intro j _
    rw [show (i+j-i)+((i-(i+j))+(i+j-i))*l = j*(l+1) by
      rw [Nat.mul_succ]; simp [add_comm]]

def sharpNum (N : ℕ) (rows : List (List ℤ)) (row : List ℤ) (i : ℕ) : ℚ :=
  let K := (N+1)*rows.length
  let v := ((List.range (N+1)).map fun l =>
    (row[l]! : ℤ) * field K l (fun j => (rows[j]!)[l]!) i rows.length).sum
  (v:ℚ) / (103:ℚ)^K

theorem sharpNum_eq (N : ℕ) (rows : List (List ℤ)) (row : List ℤ) (i : ℕ)
    (hi : i ≤ rows.length) :
    sharpNum N rows row i = (rows.zipIdx.map fun (other,j) =>
      ((List.range (N+1)).map fun l =>
        ((row[l]! : ℤ) : ℚ) * (other[l]! : ℤ) * (100/103 : ℚ)^((j-i)+((i-j)+(j-i))*l)).sum).sum := by
  let K := (N+1)*rows.length
  have sum_map (n : ℕ) (g : ℕ → ℚ) :
      ((List.range n).map g).sum = ∑ j ∈ Finset.range n, g j := by
    rw [← Fin.sum_univ_eq_sum_range g n, ← List.sum_ofFn]
    congr 1
    apply List.ext_get (by simp)
    intro k h₁ h₂; simp
  have zip (g : List ℤ → ℕ → ℚ) :
      (rows.zipIdx.map fun p => g p.1 p.2).sum =
      ∑ j ∈ Finset.range rows.length, g rows[j]! j := by
    rw [← sum_map]
    congr 1
    apply List.ext_get (by simp)
    intro k h₁ h₂
    have hk : k < rows.length := by simpa using h₁
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_zipIdx, List.getElem_range, zero_add, getElem!_pos rows k hk]
  unfold sharpNum
  dsimp only
  rw [div_eq_iff (by positivity), Int.cast_list_sum, List.map_map, sum_map]
  rw [zip (fun other j => ((List.range (N+1)).map fun l =>
        ((row[l]! : ℤ) : ℚ) * (other[l]! : ℤ) * (100/103 : ℚ)^((j-i)+((i-j)+(j-i))*l)).sum)]
  simp only [sum_map, Function.comp_def]
  rw [Finset.sum_comm (s := Finset.range rows.length), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Finset.mem_range] at hl
  rw [Int.cast_mul, field_eq _ _ _ _ _ hi (Nat.mul_le_mul_right _ (show l+1 ≤ N+1 from hl)),
    Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

end W4Ionization.Universal
