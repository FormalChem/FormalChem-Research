import Stage8Universal.Core.RootInputs
import Stage8Universal.Core.AxisCheck
import Stage8Universal.Analytic.RootBound

namespace Stage8Universal.D128.Basis
open Stage8Universal.Core Contraction Finset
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
    ((encode t a).2:ℤ) = (a.sum + ((a.length/2:ℕ):ℤ)*offset)*offset := by
  unfold encode at *
  simp only [Nat.shiftLeft_eq, offset] at *
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at *
  have hz : 0 < (a.sum + ((a.length/2:ℕ):ℤ)*2^60).toNat := by
    apply Nat.pos_of_ne_zero
    intro hh
    rw [hh,zero_mul] at h
    omega
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ a.sum + ((a.length/2:ℕ):ℤ)*2^60)]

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

theorem product_entry {n s t shift : ℕ} {a b : ℕ → ℤ}
    (hn : 0 < n) (hn' : n % 2 = 0) (hnmax : n ≤ 258)
    (hs : 0 < (encode s (vec n a)).2) (ht : 0 < (encode t (vec n b).reverse).2)
    (hs' : s+1 ≤ 2^61) (ht' : t+1 ≤ 2^61)
    (ha : ∀ i < n, |a i| ≤ 2^60) (hb : ∀ i < n, |b i| ≤ 2^60)
    (hl : -(2:ℤ)^(shift+63) ≤ ∑ i ∈ range n, a i*b i) :
    let x := encode s (vec n a)
    let y := encode t (vec n b).reverse
    (entry 144 (n+2) shift x.1 x.2 y.1 y.2:ℤ) - 2^63 =
      (∑ i ∈ range n, a i*b i) / (2:ℤ)^shift := by
  let x := fun i => biased (a i)
  let y := fun i => biased (b i)
  have bound : (n+2)*(n+2)*(2^61*2^61) < 2^144 := by
    have : (n+2)*(n+2) ≤ 260*260 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have ba (i : ℕ) (hi : i < n) : x i ≤ 2^61 := by
    have := (abs_le.mp (ha i hi)).2
    unfold x biased offset
    omega
  have bb (i : ℕ) (hi : i < n) : y i ≤ 2^61 := by
    have := (abs_le.mp (hb i hi)).2
    unfold y biased offset
    omega
  have hc : n*n*(2^61*2^61) < 2^144 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_add_right n 2)
      (Nat.le_add_right n 2))) bound
  have hax (i : ℕ) (hi : i < n) : (x i:ℤ) = a i + offset := by
    have := (abs_le.mp (ha i hi)).1
    unfold x biased offset
    omega
  have hby (i : ℕ) (hi : i < n) : (y i:ℤ) = b i + offset := by
    have := (abs_le.mp (hb i hi)).1
    unfold y biased offset
    omega
  have he := entry_eq hn ba bb hc hax hby (corrections hn' hs ht) hl
  dsimp only
  rw [encode_first, encode_reverse]
  unfold entry at he ⊢
  rw [padded_middle hs' ht' ba bb bound]
  rw [middle_eq hn ba bb hc] at he
  exact he

theorem row_pos {f : ℕ → Row} {n i : ℕ} (h : positive ((List.range n).map f) = true)
    (hi : i < n) : 0 < (f i).2 := by
  exact of_decide_eq_true (List.all_eq_true.mp h (f i)
    (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))

theorem dot_size {n A B : ℕ} {a b : ℕ → ℤ}
    (ha : ∀ i < n, |a i| ≤ (A:ℤ)) (hb : ∀ i < n, |b i| ≤ (B:ℤ)) :
    |∑ i ∈ range n, a i*b i| ≤ n*((A:ℤ)*B) := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ ((A:ℤ)*B) ?_).trans_eq
  · simp
  intro i hi
  rw [abs_mul]
  exact mul_le_mul (ha i (mem_range.mp hi)) (hb i (mem_range.mp hi)) (abs_nonneg _) (by positivity)

def intermediate (b : Table) (j i : ℕ) :=
  (∑ k ∈ range 258, Ctab j (k+1)*b k i) / 2^66

theorem source_bound (j : ℕ) (hj : j < 130) (k : ℕ) (hk : k < 258) :
    |Ctab j (k+1)| ≤ 10*2^56 := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast Ctab_bound j hj k hk

theorem pre_one {b : Table} {i j : ℕ} (hi : i < 61) (hj : j < 130)
    (hb : ∀ k < 258, ∀ i < 61, |b k i| ≤ 2^59)
    (hc : 0 < (source j).2) (hv : 0 < (right 258 i b).2) :
    let x := source j
    let y := right 258 i b
    (entry 144 260 66 x.1 x.2 y.1 y.2:ℤ) - 2^63 = intermediate b j i := by
  have ha := source_bound j hj
  have hd := dot_size (n := 258) (A := 10*2^56) (B := 2^59)
    (a := fun k => Ctab j (k+1)) (b := fun k => b k i)
    (fun k hk => by push_cast; exact ha k hk) (fun k hk => by push_cast; exact hb k hk i hi)
  have hl : -(2:ℤ)^(66+63) ≤ ∑ k ∈ range 258, Ctab j (k+1)*b k i := by
    exact le_trans (by decide +kernel) (abs_le.mp hd).1
  unfold source at hc ⊢
  unfold right at hv ⊢
  unfold intermediate
  have ht (k : ℕ) (hk : k < 130) : 8737*(k+1)+1 ≤ 2^61 := by clear * - hk; omega
  have ht' (k : ℕ) (hk : k < 61) : 6667*(k+1)+1 ≤ 2^61 := by clear * - hk; omega
  exact product_entry (n := 258) (s := 8737*(j+1)) (t := 6667*(i+1)) (shift := 66)
    (a := fun k => Ctab j (k+1)) (b := fun k => b k i)
    (by decide +kernel) (by decide +kernel) le_rfl hc hv (ht j hj) (ht' i hi)
    (fun k hk => (ha k hk).trans (by decide +kernel))
    (fun k hk => (hb k hk i hi).trans (by decide +kernel)) hl

private theorem preRow_proj (i : ℕ) (v : Row) (l : List Row) :
    preRow i v l = encode (6667*(i+1))
      ((l.map fun x => (entry 144 260 66 x.1 x.2 v.1 v.2 : ℤ)-2^63).reverse) := by
  unfold preRow
  apply congrArg (encode _)
  apply congrArg List.reverse
  apply List.map_congr_left
  intro x _
  cases x
  rfl


private theorem assemble {n : ℕ} (f : ℕ → Row) (g : ℕ → Row)
    (r : ℕ → ℕ → ℤ) (h : ∀ i < n, ∀ j < 130,
      (entry 144 260 66 (f j).1 (f j).2 (g i).1 (g i).2:ℤ) - 2^63 = r j i) :
    ((List.range n).map g).mapIdx (fun i v => preRow i v ((List.range 130).map f)) =
      (List.range n).map (fun i => right 130 i r) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_mapIdx, List.length_map,List.length_range] at hi
  rw [List.getElem_mapIdx,List.getElem_map,List.getElem_map,List.getElem_range,preRow_proj]
  have e : ((fun x : Row => (entry 144 260 66 x.1 x.2 (g i).1 (g i).2:ℤ) - 2^63) ∘ f) =
      (fun j => (entry 144 260 66 (f j).1 (f j).2 (g i).1 (g i).2:ℤ) - 2^63) := rfl
  have he := List.map_congr_left (l := List.range 130)
    (f := fun j => (entry 144 260 66 (f j).1 (f j).2 (g i).1 (g i).2:ℤ) - 2^63)
    (g := fun j => r j i) (fun j hj => h i hi j (List.mem_range.mp hj))
  rw [List.map_map,e,he]
  rfl

theorem intermediate_eq (b : Table) (hb : ∀ k < 258, ∀ i < 61, |b k i| ≤ 2^59)
    (hp : positive (back 258 b) = true) :
    precontract (back 258 b) = back 130 (intermediate b) := by
  have hC := offsets_ok.1
  rw [packedC_eq] at hC
  unfold precontract back
  rw [packedC_eq, matrixRows]
  refine assemble (n := 61) source (fun i => right 258 i b) (intermediate b) ?_
  intro i hi j hj
  have hc := row_pos (f := source) (n := 130) (i := j) hC hj
  have hv := row_pos (f := fun m => right 258 m b) (n := 61) (i := i) hp hi
  exact pre_one (i := i) (j := j) hi hj hb hc hv

def field (w j : ℕ) := w / 2^(64*j) % 2^64

private theorem prod_digit (x : Row) (l : List Row)
    (h : ∀ y ∈ l, entry 144 132 62 x.1 x.2 y.1 y.2 < 2^64)
    (j : ℕ) (hj : j < l.length) :
    field (product 144 132 62 x.1 x.2 l) j =
      entry 144 132 62 x.1 x.2 l[j].1 l[j].2 := by
  induction l generalizing j with
  | nil => simp at hj
  | cons y l ih =>
    obtain ⟨y,q⟩ := y
    have hh := h (y,q) List.mem_cons_self
    change entry 144 132 62 x.1 x.2 y q < 2^64 at hh
    rw [show product 144 132 62 x.1 x.2 ((y,q)::l) =
        entry 144 132 62 x.1 x.2 y q + (product 144 132 62 x.1 x.2 l <<< (64:ℕ)) from rfl,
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

def dot (a m : Table) (i j : ℕ) := ∑ k ∈ range 130, a k i*m k j

theorem radial_one {a m : Table} {i j : ℕ} (hi : i < 61) (hj : j < 61)
    (ha : ∀ k < 130, ∀ i < 61, |a k i| ≤ 2^59)
    (hm : ∀ k < 130, ∀ j < 61, |m k j| ≤ 2^58)
    (hp : 0 < (left 130 i a).2) (hq : 0 < (right 130 j m).2) :
    let x := left 130 i a
    let y := right 130 j m
    let z := entry 144 132 62 x.1 x.2 y.1 y.2
    (z:ℤ) - 2^63 = dot a m i j / 2^62 ∧ z < 2^64 := by
  have hd := dot_size (n := 130) (A := 2^59) (B := 2^58)
    (a := fun k => a k i) (b := fun k => m k j)
    (fun k hk => by push_cast; exact ha k hk i hi)
    (fun k hk => by push_cast; exact hm k hk j hj)
  have hl : -(2:ℤ)^(62+63) ≤ dot a m i j :=
    le_trans (by decide +kernel) (abs_le.mp hd).1
  have hu : dot a m i j < (2:ℤ)^63*2^62 :=
    lt_of_le_of_lt (abs_le.mp hd).2 (by decide +kernel)
  have e := product_entry (n := 130) (s := 8737*(i+1)) (t := 6667*(j+1)) (shift := 62)
    (a := fun k => a k i) (b := fun k => m k j) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hp hq (by clear * - hi; omega) (by clear * - hj; omega)
    (fun k hk => (ha k hk i hi).trans (by decide +kernel))
    (fun k hk => (hm k hk j hj).trans (by decide +kernel)) hl
  refine ⟨e,?_⟩
  have e' : (entry 144 132 62 (left 130 i a).1 (left 130 i a).2
      (right 130 j m).1 (right 130 j m).2:ℤ) - 2^63 = dot a m i j / 2^62 := e
  have up := (Int.ediv_lt_iff_lt_mul (by decide +kernel : (0:ℤ) < 2^62)).mpr hu
  clear * - e' up
  omega

def readGrid (gs : List ℕ) (i j : ℕ) : ℤ :=
  (field (gs[i]?.getD 0) j:ℤ)-2^63

def multiply (xs ys : List Row) :=
  xs.map fun x => product 144 132 62 x.1 x.2 ys

private theorem assemble_radial (n : ℕ) (f g : ℕ → Row) (r : Table)
    (h : ∀ i < n, ∀ j < n,
      let z := entry 144 132 62 (f i).1 (f i).2 (g j).1 (g j).2
      (z:ℤ) - 2^63 = r i j ∧ z < 2^64)
    (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) :
    readGrid (multiply ((List.range n).map f) ((List.range n).map g)) i j = r i j := by
  have hb : ∀ y ∈ (List.range n).map g, entry 144 132 62 (f i).1 (f i).2 y.1 y.2 < 2^64 := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
    exact (h i hi k (List.mem_range.mp hk)).2
  have he := prod_digit (f i) _ hb j (by simpa using hj)
  rw [List.getElem_map,List.getElem_range] at he
  rw [readGrid, multiply, List.getElem?_map,List.getElem?_map,List.getElem?_range hi]
  simp only [Option.map_some,Option.getD_some]
  rw [he]
  exact (h i hi j hj).1

theorem radial_eq (a m : Table) (ha : ∀ k < 130, ∀ i < 61, |a k i| ≤ 2^59)
    (hm : ∀ k < 130, ∀ j < 61, |m k j| ≤ 2^58)
    (hp : positive (front a) = true) (hq : positive (back 130 m) = true) :
    Bernstein.Contracted 128 60 a m (readGrid (multiply (front a) (back 130 m))) := by
  have h := assemble_radial 61 (fun i => left 130 i a) (fun j => right 130 j m)
    (fun i j => dot a m i j / 2^62)
    (fun i hi j hj => radial_one hi hj ha hm
      (row_pos (f := fun k => left 130 k a) (n := 61) (i := i) hp hi)
      (row_pos (f := fun k => right 130 k m) (n := 61) (i := j) hq hj))
  exact fun i hi j hj => h i (Nat.lt_succ_of_le hi) j (Nat.lt_succ_of_le hj)


def yrow (i : ℕ) := ys[i]?.getD []

theorem offset_at {l : List (List Row)} (h : l.all positive = true) (i : ℕ) :
    positive (l[i]?.getD []) = true := by
  cases he : l[i]? with
  | none => rfl
  | some r => exact List.all_eq_true.mp h r (List.mem_of_getElem? he)

theorem at_angle (k : ℕ) : mrow k = precontract (yrow k) := by
  unfold mrow yrow
  rw [← precomputed,List.getElem?_map]
  cases ys[k]? <;> rfl

theorem decode_contractions (i j : ℕ) (a b : Table)
    (hx : xrow i = front a) (hy : yrow j = back 258 b)
    (ha : ∀ k < 130, ∀ p < 61, |a k p| ≤ 2^59)
    (hb : ∀ k < 258, ∀ p < 61, |b k p| ≤ 2^59)
    (hm : ∀ k < 130, ∀ p < 61, |intermediate b k p| ≤ 2^58) :
    Bernstein.Precontracted 128 60 Ctab b (intermediate b) ∧
    Bernstein.Contracted 128 60 a (intermediate b) (readGrid (gridTable i j)) := by
  have xp : positive (xrow i) = true := offset_at offsets_ok.2.1 i
  have yp : positive (yrow j) = true := offset_at offsets_ok.2.2.1 j
  have mp : positive (mrow j) = true := offset_at offsets_ok.2.2.2 j
  rw [hx] at xp
  rw [hy] at yp
  have eq : mrow j = back 130 (intermediate b) :=
    (at_angle j).trans ((congrArg precontract hy).trans (intermediate_eq b hb yp))
  rw [eq] at mp
  refine ⟨fun _ _ _ _ => rfl, ?_⟩
  have et : gridTable i j = multiply (front a) (back 130 (intermediate b)) :=
    congrArg₂ multiply hx eq
  rw [et]
  exact radial_eq a (intermediate b) ha hm xp mp

end Stage8Universal.D128.Basis
