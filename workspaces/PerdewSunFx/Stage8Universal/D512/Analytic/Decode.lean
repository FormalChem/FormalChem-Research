import Stage8Universal.D512.Core.RootInputs
import Stage8Universal.D512.Core.SharpBound
import Stage8Universal.D512.Analytic.AxisLinks
import Stage8Universal.Analytic.RootBound

namespace Stage8Universal.D512.Basis
open Stage8Universal.Core Stage8Universal.Core.Contraction Finset
open AxisCheck
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option exponentiation.threshold 100000

def biased (a : ℤ) := (a + (offset:ℤ)).toNat
def poly (a : List ℤ) := a.foldr (fun z t => biased z + (t <<< (144:ℕ))) (0:ℕ)

theorem poly_front (n : ℕ) (f : ℕ → ℤ) :
    poly (vec n f) = forward 144 n (fun i => biased (f i)) := by
  induction n generalizing f with
  | zero => simp [vec,poly,forward]
  | succ n ih =>
    have hv : vec (n+1) f = f 0 :: vec n (fun i => f (i+1)) := by
      simp [vec,List.range_succ_eq_map,Function.comp_def]
    rw [hv, show poly (f 0 :: vec n (fun i => f (i+1))) =
        biased (f 0) + (poly (vec n (fun i => f (i+1))) <<< (144:ℕ)) by rfl,
      ih,Nat.shiftLeft_eq]
    unfold forward
    rw [sum_range_succ',sum_mul]
    simp only [pow_zero, mul_one, pow_succ, mul_assoc]
    exact add_comm _ _

theorem poly_back (n : ℕ) (f : ℕ → ℤ) :
    poly (vec n f).reverse = backward 144 n (fun i => biased (f i)) := by
  induction n with
  | zero => simp [vec,poly,backward]
  | succ n ih =>
    have hv : (vec (n+1) f).reverse = f n :: (vec n f).reverse := by
      simp [vec,List.range_succ]
    rw [hv,show poly (f n :: (vec n f).reverse) =
        biased (f n) + (poly (vec n f).reverse <<< (144:ℕ)) by rfl,ih,Nat.shiftLeft_eq]
    unfold backward
    rw [sum_range_succ,sum_mul,add_comm]
    simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show n-i = n-1-i+1 by omega, pow_succ (2^144:ℕ) (n-1-i), mul_assoc]

theorem encode_first (n t : ℕ) (f : ℕ → ℤ) :
    (encode t (vec n f)).1 = t+1 + 2^144 * forward 144 n (fun i => biased (f i)) := by
  rw [← poly_front, mul_comm, ← Nat.shiftLeft_eq]
  rfl

theorem encode_reverse (n t : ℕ) (f : ℕ → ℤ) :
    (encode t (vec n f).reverse).1 = t+1 + 2^144 * backward 144 n (fun i => biased (f i)) := by
  rw [← poly_back, mul_comm, ← Nat.shiftLeft_eq]
  rfl

theorem encode_second {a : List ℤ} {t : ℕ} (h : 0 < (encode t a).2) :
    ((encode t a).2:ℤ) = (a.sum + ((a.length/2:ℕ):ℤ)*offset)* (offset:ℤ) := by
  unfold encode at *
  simp only [Nat.shiftLeft_eq, offset] at *
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at *
  have hz : 0 < ((a.sum + ((a.length/2:ℕ):ℤ)*2^61).toNat) := by
    apply Nat.pos_of_ne_zero
    intro hh
    rw [hh,zero_mul] at h
    omega
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ a.sum + ((a.length/2:ℕ):ℤ)*2^61)]

theorem vec_sum (n : ℕ) (f : ℕ → ℤ) : (vec n f).sum = ∑ i ∈ range n, f i := by
  rw [vec, ← List.sum_toFinset f List.nodup_range,List.toFinset_range]

theorem corrections {n s t : ℕ} {a b : ℕ → ℤ} (hn : n % 2 = 0)
    (hs : 0 < (encode s (vec n a)).2) (ht : 0 < (encode t (vec n b).reverse).2) :
    ((encode s (vec n a)).2:ℤ) + (encode t (vec n b).reverse).2 =
      ∑ i ∈ range n, (a i*offset + b i*offset + (offset:ℤ)*offset) := by
  rw [encode_second hs,encode_second ht,List.sum_reverse,List.length_reverse,vec_sum,vec_sum]
  have h (f : ℕ → ℤ) : (vec n f).length = n := by simp [vec]
  rw [h,h,sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul, sum_const,
    card_range, nsmul_eq_mul]
  have h2 : (n:ℤ) = 2*((n/2:ℕ):ℤ) := by omega
  linear_combination -((offset:ℤ)^2) * h2

theorem product_entry_gen {n s t shift A B : ℕ} {a b : ℕ → ℤ}
    (hn : 0 < n) (hn' : n % 2 = 0)
    (hs : 0 < (encode s (vec n a)).2) (ht : 0 < (encode t (vec n b).reverse).2)
    (hs' : s+1 ≤ 2^61) (ht' : t+1 ≤ 2^61)
    (hA : A ≤ offset) (hB : B ≤ offset)
    (ha : ∀ i < n, |a i| ≤ (A:ℤ)) (hb : ∀ i < n, |b i| ≤ (B:ℤ))
    (hsize : (n+2)*(n+2)*((A+offset)*(B+offset)) < 2^144)
    (hl : -(2:ℤ)^(shift+63) ≤ ∑ i ∈ range n, a i*b i) :
    let x := encode s (vec n a)
    let y := encode t (vec n b).reverse
    (entry 144 (n+2) shift x.1 x.2 y.1 y.2:ℤ) - 2^63 =
      (∑ i ∈ range n, a i*b i) / (2:ℤ)^shift := by
  let x := fun i => biased (a i)
  let y := fun i => biased (b i)
  have hc : n*n*((A+offset)*(B+offset)) < 2^144 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_add_right n 2)
      (Nat.le_add_right n 2))) hsize
  have hAcast : (A:ℤ) ≤ (offset:ℤ) := by exact_mod_cast hA
  have hBcast : (B:ℤ) ≤ (offset:ℤ) := by exact_mod_cast hB
  have hax (i : ℕ) (hi : i < n) : (x i:ℤ) = a i + offset := by
    unfold x biased
    have h1 := (abs_le.mp (ha i hi)).1
    have h2 := (abs_le.mp (ha i hi)).2
    have hnonneg : 0 ≤ a i + (offset:ℤ) := by omega
    rw [Int.toNat_of_nonneg hnonneg]
  have hby (i : ℕ) (hi : i < n) : (y i:ℤ) = b i + offset := by
    unfold y biased
    have h1 := (abs_le.mp (hb i hi)).1
    have h2 := (abs_le.mp (hb i hi)).2
    have hnonneg : 0 ≤ b i + (offset:ℤ) := by omega
    rw [Int.toNat_of_nonneg hnonneg]
  have ba (i : ℕ) (hi : i < n) : x i ≤ A + offset := by
    have h := hax i hi
    have h1 := (abs_le.mp (ha i hi)).1
    have h2 := (abs_le.mp (ha i hi)).2
    omega
  have bb (i : ℕ) (hi : i < n) : y i ≤ B + offset := by
    have h := hby i hi
    have h1 := (abs_le.mp (hb i hi)).1
    have h2 := (abs_le.mp (hb i hi)).2
    omega
  have hoff : offset = 2^61 := rfl
  have hs'' : s+1 ≤ A + offset := by rw [hoff]; omega
  have ht'' : t+1 ≤ B + offset := by rw [hoff]; omega
  have he := entry_eq hn ba bb hc hax hby (corrections hn' hs ht) hl
  dsimp only
  rw [encode_first, encode_reverse]
  unfold entry at he ⊢
  rw [padded_middle hs'' ht'' ba bb hsize]
  rw [middle_eq hn ba bb hc] at he
  exact he

theorem Ctab_sharp_bound (j : ℕ) (hj : j < 514) (k : ℕ) (hk : k < 1026) :
    |Ctab j (k+1)| ≤ 63 * 2^55 := by
  have h : k < columns.length := by rw [columns_length]; exact hk
  rw [Ctab, Nat.add_sub_cancel, List.getElem?_eq_getElem h, Option.getD_some]
  have hs := List.all_eq_true.mp Stage8Universal.D512.column_range_sharp _ (List.getElem_mem h)
  rw [← Int.natCast_natAbs]
  exact_mod_cast Stage8Universal.D512.withinSharp_le hs hj

theorem row_pos {f : ℕ → Row} {n i : ℕ} (h : positive ((List.range n).map f) = true)
    (hi : i < n) : 0 < (f i).2 := by
  exact of_decide_eq_true (List.all_eq_true.mp h (f i)
    (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))

theorem dot_size_l1 {n : ℕ} {a b : ℕ → ℤ} {A : ℕ} {L : ℕ}
    (ha : ∀ i < n, |a i| ≤ (A:ℤ))
    (hb : ∑ i ∈ range n, (b i).natAbs ≤ L) :
    |∑ i ∈ range n, a i*b i| ≤ (A:ℤ) * L := by
  apply (abs_sum_le_sum_abs _ _).trans
  have hsum : ∑ i ∈ range n, |a i*b i| ≤
      ∑ i ∈ range n, (A:ℤ) * ((b i).natAbs : ℤ) := by
    apply sum_le_sum
    intro i hi
    have hbabs : |b i| = ((b i).natAbs : ℤ) := Int.abs_eq_natAbs (b i)
    rw [abs_mul, hbabs]
    exact mul_le_mul_of_nonneg_right (ha i (mem_range.mp hi)) (Int.natCast_nonneg _)
  refine hsum.trans ?_
  rw [← Finset.mul_sum]
  have hcast : ((∑ i ∈ range n, (b i).natAbs : ℕ) : ℤ) ≤ (L:ℤ) := by exact_mod_cast hb
  rw [Nat.cast_sum] at hcast
  exact mul_le_mul_of_nonneg_left hcast (Int.natCast_nonneg _)

theorem entry_pos_lower {n s t shift A B : ℕ} {a b : ℕ → ℤ}
    (_hn : 0 < n) (hn' : n % 2 = 0)
    (hs : 0 < (encode s (vec n a)).2) (ht : 0 < (encode t (vec n b).reverse).2)
    (hs' : s+1 ≤ 2^61) (ht' : t+1 ≤ 2^61)
    (hA : A ≤ offset) (hB : B ≤ offset)
    (ha : ∀ i < n, |a i| ≤ (A:ℤ)) (hb : ∀ i < n, |b i| ≤ (B:ℤ))
    (hsize : (n+2)*(n+2)*((A+offset)*(B+offset)) < 2^144)
    (hpos : 0 < entry 144 (n+2) shift
        (encode s (vec n a)).1 (encode s (vec n a)).2
        (encode t (vec n b).reverse).1 (encode t (vec n b).reverse).2) :
    -(2:ℤ)^(shift+63) ≤ ∑ i ∈ range n, a i*b i := by
  let x := fun i => biased (a i)
  let y := fun i => biased (b i)
  have hc : n*n*((A+offset)*(B+offset)) < 2^144 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_add_right n 2)
      (Nat.le_add_right n 2))) hsize
  have hax (i : ℕ) (hi : i < n) : (x i:ℤ) = a i + offset := by
    unfold x biased
    have h1 := (abs_le.mp (ha i hi)).1
    have h2 := (abs_le.mp (ha i hi)).2
    have hAcast : (A:ℤ) ≤ (offset:ℤ) := by exact_mod_cast hA
    have hnonneg : 0 ≤ a i + (offset:ℤ) := by omega
    rw [Int.toNat_of_nonneg hnonneg]
  have hby (i : ℕ) (hi : i < n) : (y i:ℤ) = b i + offset := by
    unfold y biased
    have h1 := (abs_le.mp (hb i hi)).1
    have h2 := (abs_le.mp (hb i hi)).2
    have hBcast : (B:ℤ) ≤ (offset:ℤ) := by exact_mod_cast hB
    have hnonneg : 0 ≤ b i + (offset:ℤ) := by omega
    rw [Int.toNat_of_nonneg hnonneg]
  have ba (i : ℕ) (hi : i < n) : x i ≤ A + offset := by
    have h := hax i hi
    have h1 := (abs_le.mp (ha i hi)).1
    have h2 := (abs_le.mp (ha i hi)).2
    omega
  have bb (i : ℕ) (hi : i < n) : y i ≤ B + offset := by
    have h := hby i hi
    have h1 := (abs_le.mp (hb i hi)).1
    have h2 := (abs_le.mp (hb i hi)).2
    omega
  have hoff : offset = 2^61 := rfl
  have hs'' : s+1 ≤ A + offset := by rw [hoff]; omega
  have ht'' : t+1 ≤ B + offset := by rw [hoff]; omega
  have hmid := padded_middle hs'' ht'' ba bb hsize
  have hM : middle 144 (n+2) (encode s (vec n a)).1 (encode t (vec n b).reverse).1 =
      ∑ i ∈ range n, x i * y i := by
    rw [encode_first, encode_reverse]
    exact hmid
  have hposI : (0:ℤ) < (entry 144 (n+2) shift (encode s (vec n a)).1
      (encode s (vec n a)).2 (encode t (vec n b).reverse).1
      (encode t (vec n b).reverse).2 : ℤ) := by exact_mod_cast hpos
  have hle : ((encode s (vec n a)).2 + (encode t (vec n b).reverse).2) ≤
      middle 144 (n+2) (encode s (vec n a)).1 (encode t (vec n b).reverse).1 + 2^(shift+63) := by
    by_contra hlt
    have hzero : entry 144 (n+2) shift (encode s (vec n a)).1 (encode s (vec n a)).2
        (encode t (vec n b).reverse).1 (encode t (vec n b).reverse).2 = 0 := by
      have hBA : middle 144 (n+2) (encode s (vec n a)).1 (encode t (vec n b).reverse).1
          + 2^(shift+63) ≤ (encode s (vec n a)).2 + (encode t (vec n b).reverse).2 :=
        le_of_lt (lt_of_not_ge hlt)
      unfold entry
      dsimp only
      rw [Nat.sub_eq_zero_of_le hBA]
      have hs : Nat.shiftRight 0 shift = (0 >>> shift) := rfl
      rw [hs, Nat.shiftRight_eq_div_pow]
      simp
    rw [hzero] at hpos
    exact Nat.lt_irrefl 0 hpos
  have hcorr := corrections hn' hs ht
  have hsumxy : ((∑ i ∈ range n, x i * y i : ℕ) : ℤ) =
      (∑ i ∈ range n, a i * b i) + (((encode s (vec n a)).2:ℤ) +
        (encode t (vec n b).reverse).2) := by
    rw [hcorr, ← sum_add_distrib]
    push_cast
    apply sum_congr rfl
    intro i hi
    have hx := hax i (mem_range.mp hi)
    have hy := hby i (mem_range.mp hi)
    rw [hx, hy]
    ring
  have hleI : (((encode s (vec n a)).2 + (encode t (vec n b).reverse).2 : ℕ) : ℤ) ≤
      ((middle 144 (n+2) (encode s (vec n a)).1 (encode t (vec n b).reverse).1 : ℕ) : ℤ)
        + ((2^(shift+63) : ℕ) : ℤ) := by exact_mod_cast hle
  rw [Nat.cast_add] at hleI
  have hpowcast : ((2^(shift+63) : ℕ) : ℤ) = (2:ℤ)^(shift+63) := by
    rw [Nat.cast_pow]; norm_num
  rw [hM, hsumxy, hpowcast] at hleI
  have hpowpos : (0:ℤ) ≤ (2:ℤ)^(shift+63) := by positivity
  omega

def intermediate (b : Table) (j i : ℕ) : ℤ :=
  (∑ k ∈ range 1026, Ctab j (k+1)*b k i) / 2^66

theorem pre_one {b : Table} {i j : ℕ} (hi : i < 61) (hj : j < 514)
    (hb : ∀ k < 1026, ∀ i < 61, |b k i| ≤ (2^60 + 1 : ℤ))
    (hc : 0 < (source j).2) (hv : 0 < (right 1026 i b).2)
    (hpos : 0 < entry 144 1028 66 (source j).1 (source j).2
      (right 1026 i b).1 (right 1026 i b).2) :
    (entry 144 1028 66 (source j).1 (source j).2
      (right 1026 i b).1 (right 1026 i b).2 : ℤ) - 2^63 = intermediate b j i := by
  have hsrc : source j = encode (8737*(j+1)) (vec 1026 (fun k => Ctab j (k+1))) := by
    unfold source vec
    rw [columns_decode_eq j]
  have hright : right 1026 i b = encode (6667*(i+1)) (vec 1026 (fun k => b k i)).reverse := rfl
  have hsize : (1026+2)*(1026+2)*(((63*2^55)+offset)*((2^60+1)+offset)) < 2^144 := by
    decide +kernel
  have hAbound : ∀ k < 1026, |Ctab j (k+1)| ≤ ((63*2^55 : ℕ) : ℤ) := by
    intro k hk
    exact_mod_cast Ctab_sharp_bound j hj k hk
  have hBbound : ∀ k < 1026, |b k i| ≤ (((2^60+1) : ℕ) : ℤ) := by
    intro k hk
    exact_mod_cast hb k hk i hi
  have hA : (63*2^55 : ℕ) ≤ offset := by decide +kernel
  have hB : (2^60+1 : ℕ) ≤ offset := by decide +kernel
  have hl := entry_pos_lower (n := 1026) (s := 8737*(j+1)) (t := 6667*(i+1))
    (shift := 66) (A := 63*2^55) (B := 2^60+1)
    (a := fun k => Ctab j (k+1)) (b := fun k => b k i)
    (by decide +kernel) (by decide +kernel) (by simpa [hsrc] using hc)
    (by simpa [hright] using hv) (by clear * - hj; omega) (by clear * - hi; omega)
    hA hB hAbound hBbound hsize (by simpa [hsrc, hright] using hpos)
  rw [hsrc, hright]
  exact product_entry_gen (n := 1026) (s := 8737*(j+1)) (t := 6667*(i+1))
    (shift := 66) (A := 63*2^55) (B := 2^60+1)
    (a := fun k => Ctab j (k+1)) (b := fun k => b k i)
    (by decide +kernel) (by decide +kernel) (by simpa [hsrc] using hc)
    (by simpa [hright] using hv) (by clear * - hj; omega) (by clear * - hi; omega)
    hA hB hAbound hBbound hsize hl


private theorem preRow_proj (i : Nat) (v : Row) (l : List Row) :
    preRow i v l = encode (6667*(i+1))
      ((l.map fun x => (entry 144 1028 66 x.1 x.2 v.1 v.2 : Int)-2^63).reverse) := by
  unfold preRow
  apply congrArg (encode _)
  apply congrArg List.reverse
  apply List.map_congr_left
  intro x _
  cases x
  rfl

private theorem assemble (f : Nat → Row) (g : Nat → Row)
    (r : Nat → Nat → Int) (h : ∀ i < 61, ∀ j < 514,
      (entry 144 1028 66 (f j).1 (f j).2 (g i).1 (g i).2 : Int) - 2^63 = r j i) :
    ((List.range 61).map g).mapIdx (fun i v => preRow i v ((List.range 514).map f)) =
      (List.range 61).map (fun i => right 514 i r) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_mapIdx, List.length_map,List.length_range] at hi
  rw [List.getElem_mapIdx,List.getElem_map,List.getElem_map,List.getElem_range,preRow_proj]
  have e : ((fun x : Row => (entry 144 1028 66 x.1 x.2 (g i).1 (g i).2:ℤ) - 2^63) ∘ f) =
      (fun j => (entry 144 1028 66 (f j).1 (f j).2 (g i).1 (g i).2:ℤ) - 2^63) := rfl
  have he := List.map_congr_left (l := List.range 514)
    (f := fun j => (entry 144 1028 66 (f j).1 (f j).2 (g i).1 (g i).2:ℤ) - 2^63)
    (g := fun j => r j i) (fun j hj => h i hi j (List.mem_range.mp hj))
  rw [List.map_map,e,he]
  rfl

theorem intermediate_eq (b : Table) (hb : ∀ k < 1026, ∀ i < 61, |b k i| ≤ (2^60 + 1 : ℤ))
    (hp : positive (back 1026 b) = true)
    (hmid : intermediateOK (back 1026 b) = true) :
    precontract (back 1026 b) = back 514 (intermediate b) := by
  have hC := offsets_ok.1
  rw [packedC_eq] at hC
  unfold precontract back
  rw [packedC_eq, matrixRows]
  refine assemble source (fun i => right 1026 i b) (intermediate b) ?_
  intro i hi j hj
  have hc := row_pos (f := source) (n := 514) (i := j) hC hj
  have hv := row_pos (f := fun m => right 1026 m b) (n := 61) (i := i) hp hi
  have hm := offsets_ok.1
  rw [packedC_eq] at hm
  unfold back at hmid
  rw [intermediateOK, packedC_eq, matrixRows] at hmid
  have hu := List.all_eq_true.mp hmid (right 1026 i b)
    (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  have hx := List.all_eq_true.mp hu (source j)
    (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have hval := of_decide_eq_true hx
  have hpos : 0 < entry 144 1028 66 (source j).1 (source j).2
      (right 1026 i b).1 (right 1026 i b).2 := by
    have hle : 2^63 - 2^61 ≤ entry 144 1028 66 (source j).1 (source j).2
        (right 1026 i b).1 (right 1026 i b).2 := hval.1
    exact lt_of_lt_of_le (by decide +kernel : 0 < 2^63 - 2^61) hle
  exact pre_one hi hj hb hc hv hpos

def yrow (i : Nat) := ys[i]?.getD []

theorem offset_at {l : List (List Row)} (h : l.all positive = true) (i : Nat) :
    positive (l[i]?.getD []) = true := by
  cases he : l[i]? with
  | none => rfl
  | some r => exact List.all_eq_true.mp h r (List.mem_of_getElem? he)

theorem at_angle (k : Nat) : mrow k = precontract (yrow k) := by
  unfold mrow yrow
  rw [← precomputed,List.getElem?_map]
  cases ys[k]? <;> rfl

theorem intermediate_bound {b : Table} {j : Nat} (he : yrow j = back 1026 b)
    (hb : ∀ k < 1026, ∀ i < 61, |b k i| ≤ (2^60 + 1 : ℤ))
    (hmid : intermediateOK (yrow j) = true) :
    ∀ k < 514, ∀ p < 61, |intermediate b k p| ≤ (2^61 : ℤ) := by
  intro k hk p hp
  have hv : positive (yrow j) = true := offset_at offsets_ok.2.2.1 j
  have hm := offsets_ok.1
  rw [packedC_eq] at hm
  rw [he] at hv
  rw [intermediateOK, he, packedC_eq, matrixRows] at hmid
  have hu := List.all_eq_true.mp hmid (right 1026 p b)
    (List.mem_map.mpr ⟨p,List.mem_range.mpr hp,rfl⟩)
  have hx := List.all_eq_true.mp hu (source k)
    (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)
  have hval := of_decide_eq_true hx
  have hpos : 0 < entry 144 1028 66 (source k).1 (source k).2
      (right 1026 p b).1 (right 1026 p b).2 := by
    exact lt_of_lt_of_le (by decide +kernel : 0 < 2^63 - 2^61) hval.1
  have eq := pre_one (b := b) hp hk hb (row_pos (f := source) hm hk)
    (row_pos (f := fun i => right 1026 i b) hv hp) hpos
  have h1 : ((2^63 - 2^61 : Nat) : ℤ) ≤ (entry 144 1028 66 (source k).1 (source k).2
      (right 1026 p b).1 (right 1026 p b).2 : ℤ) := by exact_mod_cast hval.1
  have h2 : (entry 144 1028 66 (source k).1 (source k).2
      (right 1026 p b).1 (right 1026 p b).2 : ℤ) ≤ ((2^63 + 2^61 : Nat) : ℤ) := by
    exact_mod_cast hval.2
  have hcast1 : ((2^63 - 2^61 : Nat) : ℤ) = (2:ℤ)^63 - 2^61 := by norm_num
  have hcast2 : ((2^63 + 2^61 : Nat) : ℤ) = (2:ℤ)^63 + 2^61 := by norm_num
  rw [hcast1] at h1; rw [hcast2] at h2
  rw [← eq, abs_le]
  constructor <;> omega

def field (w j : ℕ) := w / 2^(64*j) % 2^64

private theorem prod_digit (x : Row) (l : List Row)
    (h : ∀ y ∈ l, entry 144 516 62 x.1 x.2 y.1 y.2 < 2^64)
    (j : ℕ) (hj : j < l.length) :
    field (product 144 516 62 x.1 x.2 l) j =
      entry 144 516 62 x.1 x.2 l[j].1 l[j].2 := by
  induction l generalizing j with
  | nil => simp at hj
  | cons y l ih =>
    obtain ⟨y,q⟩ := y
    have hh := h (y,q) List.mem_cons_self
    change entry 144 516 62 x.1 x.2 y q < 2^64 at hh
    rw [show product 144 516 62 x.1 x.2 ((y,q)::l) =
        entry 144 516 62 x.1 x.2 y q + (product 144 516 62 x.1 x.2 l <<< (64:ℕ)) from rfl,
        Nat.shiftLeft_eq]
    cases j with
    | zero =>
      simp only [field, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hh, List.getElem_cons_zero]
    | succ j =>
      rw [field, Nat.mul_succ 64 j, pow_add, Nat.mul_comm (2^(64*j)), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (by decide +kernel), Nat.div_eq_of_lt hh, Nat.zero_add,
        List.getElem_cons_succ]
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) j (by simpa using hj)

def dot (a m : Table) (i j : ℕ) := ∑ k ∈ range 514, a k i*m k j

theorem radial_one {a m : Table} {i j : ℕ} (hi : i < 61) (hj : j < 61)
    (ha : ∀ k < 514, ∀ i < 61, |a k i| ≤ (2^60 + 1 : ℤ))
    (hm : ∀ k < 514, ∀ j < 61, |m k j| ≤ (2^61 : ℤ))
    (hmL1 : ∀ j < 61, ∑ k ∈ range 514, (m k j).natAbs ≤ 2^63)
    (hp : 0 < (left 514 i a).2) (hq : 0 < (right 514 j m).2) :
    let x := left 514 i a
    let y := right 514 j m
    let z := entry 144 516 62 x.1 x.2 y.1 y.2
    (z:ℤ) - 2^63 = dot a m i j / 2^62 ∧ z < 2^64 := by
  have hd := dot_size_l1 (n := 514) (A := 2^60+1) (L := 2^63)
    (a := fun k => a k i) (b := fun k => m k j)
    (fun k hk => by push_cast; exact ha k hk i hi)
    (by exact hmL1 j hj)
  have hl : -(2:ℤ)^(62+63) ≤ dot a m i j :=
    le_trans (by decide +kernel) (abs_le.mp hd).1
  have hu : dot a m i j < (2:ℤ)^63*2^62 :=
    lt_of_le_of_lt (abs_le.mp hd).2 (by decide +kernel)
  have hsize : (514+2)*(514+2)*(((2^60+1)+offset)*((2^61)+offset)) < 2^144 := by
    decide +kernel
  have hA : (2^60+1 : ℕ) ≤ offset := by decide +kernel
  have hB : (2^61 : ℕ) ≤ offset := by decide +kernel
  have e := product_entry_gen (n := 514) (s := 8737*(i+1)) (t := 6667*(j+1))
    (shift := 62) (A := 2^60+1) (B := 2^61)
    (a := fun k => a k i) (b := fun k => m k j)
    (by decide +kernel) (by decide +kernel) hp hq (by clear * - hi; omega)
    (by clear * - hj; omega) hA hB
    (fun k hk => by push_cast; exact ha k hk i hi)
    (fun k hk => by push_cast; exact hm k hk j hj) hsize hl
  refine ⟨e, ?_⟩
  have e' : (entry 144 516 62 (left 514 i a).1 (left 514 i a).2
      (right 514 j m).1 (right 514 j m).2 : ℤ) - 2^63 = dot a m i j / 2^62 := e
  have up := (Int.ediv_lt_iff_lt_mul (by decide +kernel : (0:ℤ) < 2^62)).mpr hu
  clear * - e' up
  omega

def readGrid (gs : List ℕ) (i j : ℕ) : ℤ :=
  (field (gs[i]?.getD 0) j:ℤ)-2^63

def multiply (xs ys : List Row) :=
  xs.map fun x => product 144 516 62 x.1 x.2 ys

private theorem assemble_radial (n : ℕ) (f g : ℕ → Row) (r : Table)
    (h : ∀ i < n, ∀ j < n,
      let z := entry 144 516 62 (f i).1 (f i).2 (g j).1 (g j).2
      (z:ℤ) - 2^63 = r i j ∧ z < 2^64)
    (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) :
    readGrid (multiply ((List.range n).map f) ((List.range n).map g)) i j = r i j := by
  have hb : ∀ y ∈ (List.range n).map g, entry 144 516 62 (f i).1 (f i).2 y.1 y.2 < 2^64 := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
    exact (h i hi k (List.mem_range.mp hk)).2
  have he := prod_digit (f i) _ hb j (by simpa using hj)
  rw [List.getElem_map,List.getElem_range] at he
  rw [readGrid, multiply, List.getElem?_map,List.getElem?_map,List.getElem?_range hi]
  simp only [Option.map_some,Option.getD_some]
  rw [he]
  exact (h i hi j hj).1

theorem radial_eq (a m : Table)
    (ha : ∀ k < 514, ∀ i < 61, |a k i| ≤ (2^60 + 1 : ℤ))
    (hm : ∀ k < 514, ∀ j < 61, |m k j| ≤ (2^61 : ℤ))
    (hmL1 : ∀ j < 61, ∑ k ∈ range 514, (m k j).natAbs ≤ 2^63)
    (hp : positive (front a) = true) (hq : positive (back 514 m) = true) :
    Bernstein.Contracted 512 60 a m (readGrid (multiply (front a) (back 514 m))) := by
  have h := assemble_radial 61 (fun i => left 514 i a) (fun j => right 514 j m)
    (fun i j => dot a m i j / 2^62)
    (fun i hi j hj => radial_one hi hj ha hm hmL1
      (row_pos (f := fun k => left 514 k a) (n := 61) (i := i) hp hi)
      (row_pos (f := fun k => right 514 k m) (n := 61) (i := j) hq hj))
  exact fun i hi j hj => h i (Nat.lt_succ_of_le hi) j (Nat.lt_succ_of_le hj)

theorem decode_contractions (i j : ℕ) (a b : Table)
    (hx : xrow i = front a) (hy : yrow j = back 1026 b)
    (ha : ∀ k < 514, ∀ p < 61, |a k p| ≤ (2^60 + 1 : ℤ))
    (hb : ∀ k < 1026, ∀ p < 61, |b k p| ≤ (2^60 + 1 : ℤ))
    (hm : ∀ k < 514, ∀ p < 61, |intermediate b k p| ≤ (2^61 : ℤ))
    (hmL1 : ∀ p < 61, ∑ k ∈ range 514, (intermediate b k p).natAbs ≤ 2^63)
    (hmid : intermediateOK (yrow j) = true) :
    Bernstein.Precontracted 512 60 Ctab b (intermediate b) ∧
    Bernstein.Contracted 512 60 a (intermediate b) (readGrid (gridTable i j)) := by
  have xp : positive (xrow i) = true := offset_at offsets_ok.2.1 i
  have yp : positive (yrow j) = true := offset_at offsets_ok.2.2.1 j
  have mp : positive (mrow j) = true := offset_at offsets_ok.2.2.2 j
  rw [hx] at xp
  rw [hy] at yp
  have hmid' : intermediateOK (back 1026 b) = true := by rw [← hy]; exact hmid
  have eq : mrow j = back 514 (intermediate b) :=
    (at_angle j).trans ((congrArg precontract hy).trans (intermediate_eq b hb yp hmid'))
  rw [eq] at mp
  refine ⟨fun _ _ _ _ => rfl, ?_⟩
  have et : gridTable i j = multiply (front a) (back 514 (intermediate b)) :=
    congrArg₂ multiply hx eq
  rw [et]
  exact radial_eq a (intermediate b) ha hm hmL1 xp mp

end Stage8Universal.D512.Basis
