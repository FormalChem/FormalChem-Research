import Stage7CClosure.PhaseGram

noncomputable section
namespace Stage7C.Phase.Vector
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def packBoxes (m : ℕ) (f : ℕ → Box) : Box :=
  ⟨encode m (fun k => (f k).lo),encode m (fun k => (f k).hi)⟩

theorem pack_add (m : ℕ) (f g : ℕ → Box) :
    (packBoxes m f).add (packBoxes m g) = packBoxes m (fun i => (f i).add (g i)) := by
  simp only [packBoxes,encode,Signed.Range.add,add_mul,Finset.sum_add_distrib]

theorem pack_sum (m l : ℕ) (f : ℕ → ℕ → Box) :
    Signed.sum (fun i => packBoxes m (f i)) l =
      packBoxes m (fun k => Signed.sum (fun i => f i k) l) := by
  induction l with
  | zero => simp [Signed.sum,Signed.point,packBoxes,encode]
  | succ l ih => simp only [Signed.sum,ih,pack_add]

theorem times_eq {n : ℕ} {f : ℕ → ℤ} (w : Box) (h : ∀ i < n*n, |f i| < digit) :
    times n w (encode (n*n) f) = packBoxes (n*n) (fun i => weight w (f i)) := by
  have hn : -encode (n*n) f = encode (n*n) (fun i => -f i) := by
    simp [encode,Finset.sum_neg_distrib]
  have hs (z : ℤ) :
      w.lo * z.toNat - w.hi * (-z).toNat = (weight w z).lo ∧
      w.hi * z.toNat - w.lo * (-z).toNat = (weight w z).hi := by
    unfold weight
    split
    · rw [Int.toNat_of_nonpos (by omega : z ≤ 0),Int.toNat_of_nonneg (by omega : 0 ≤ -z)]
      simp
    · rw [Int.toNat_of_nonneg (by omega : 0 ≤ z),Int.toNat_of_nonpos (by omega : -z ≤ 0)]
      simp
  have h' : ∀ i < n*n, |-f i| < digit := fun i hi => (abs_neg _).trans_lt (h i hi)
  simp only [times,hn,positive_eq h,positive_eq h']
  simp only [packBoxes,encode,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← mul_assoc,← sub_mul,(hs _).1,(hs _).2]

def summand (bs : List Block) (a : Box) (i j k : ℕ) :=
  let b := block bs k
  let w := waves bs a k
  (weight w.1 (gram false b i j)).add (weight w.2 (gram true b i j))

def raw (bs : List Block) (a : Box) (i j : ℕ) :=
  Signed.sum (summand bs a i j) bs.length

def Correct (n : ℕ) (bs : List Block) (bank : Bank) :=
  ∀ k < bs.length, ∀ im, bank k im = packed n (block bs k) im

def Fits (bs : List Block) :=
  bs.length ≤ 128 ∧ ∀ k < bs.length, (block bs k).rows.length ≤ 1024

def Light (bs : List Block) (a : Box) :=
  ∀ k < bs.length, (waves bs a k).1.radius ≤ unit ∧ (waves bs a k).2.radius ≤ unit

theorem sum_congr {f g : ℕ → Box} {n : ℕ} (h : ∀ k < n, f k = g k) :
    Signed.sum f n = Signed.sum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Signed.sum,Signed.sum,ih (fun k hk => h k (by omega)),h n (by omega)]

variable {n : ℕ} {bs : List Block} {bank : Bank} {a : Box}

theorem combine_eq (hb : Correct n bs bank) (hs : Fits bs) (a : Box) :
    combine n bs bank a =
      let q := packBoxes (n*n) (fun k => raw bs a (k/n) (k%n))
      ((q.lo + ↑(bias * ones (n*n))).toNat,(q.hi + ↑(bias * ones (n*n))).toNat) := by
  let f := fun i k => summand bs a (k/n) (k%n) i
  unfold combine
  dsimp only
  have eq :
      Signed.sum (fun i => (times n (waves bs a i).1 (bank i false)).add
        (times n (waves bs a i).2 (bank i true))) bs.length =
          packBoxes (n*n) (fun k => raw bs a (k/n) (k%n)) := by
    refine (sum_congr (g := fun i => packBoxes (n*n) (f i)) ?_).trans (pack_sum _ _ f)
    intro i hi
    have g (im : Bool) (k : ℕ) (_ : k < n*n) :
        |flat n (gram im (block bs i)) k| < digit := gram_bound _ (hs.2 _ hi) _ _ _
    rw [hb i hi,hb i hi,packed_eq,packed_eq,times_eq _ (g false),times_eq _ (g true),pack_add]
    rfl
  rw [eq]

theorem price_bound {w : Box} {x : ℤ} (hw : w.radius ≤ unit) (hx : |x| < digit) :
    |(weight w x).lo| ≤ 2^400 ∧ |(weight w x).hi| ≤ 2^400 := by
  have h {z : ℤ} (hz : z.natAbs ≤ unit) : |z*x| ≤ 2^400 := by
    rw [abs_mul,← Int.natCast_natAbs]
    exact (mul_le_mul (Int.ofNat_le.mpr hz) hx.le (abs_nonneg _) (by positivity)).trans
      (by norm_num [unit,digit])
  rw [Signed.Range.radius,max_le_iff] at hw
  unfold weight
  split
  · exact ⟨h hw.2,h hw.1⟩
  · exact ⟨h hw.1,h hw.2⟩

theorem raw_bound (hs : Fits bs) (hl : Light bs a) (i j : ℕ) :
    |(raw bs a i j).lo| < bias ∧ |(raw bs a i j).hi| < bias := by
  let f := summand bs a i j
  have h (l : ℕ) (hh : l ≤ bs.length) :
      |(Signed.sum f l).lo| ≤ l*(2:ℤ)^401 ∧ |(Signed.sum f l).hi| ≤ l*(2:ℤ)^401 := by
    induction l with
    | zero => simp [Signed.sum,Signed.point]
    | succ l ih =>
      have hk : l < bs.length := hh
      have h₁ := price_bound (hl l hk).1 (gram_bound _ (hs.2 l hk) false i j)
      have h₂ := price_bound (hl l hk).2 (gram_bound _ (hs.2 l hk) true i j)
      obtain ⟨h₃,h₄⟩ := ih hk.le
      rw [Signed.sum,Nat.cast_succ,add_mul,one_mul]
      exact ⟨(abs_add_le _ _).trans (add_le_add h₃ ((abs_add_le _ _).trans
        ((add_le_add h₁.1 h₂.1).trans (by norm_num)))),
        (abs_add_le _ _).trans (add_le_add h₄ ((abs_add_le _ _).trans
        ((add_le_add h₁.2 h₂.2).trans (by norm_num))))⟩
  have h' : (bs.length:ℤ)*2^401 < bias := by
    have : (bs.length:ℤ) ≤ 128 := by exact_mod_cast hs.1
    norm_num [bias]
    omega
  exact ⟨(h _ le_rfl).1.trans_lt h',(h _ le_rfl).2.trans_lt h'⟩

theorem entry_eq (hb : Correct n bs bank) (hs : Fits bs) (hl : Light bs a)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    entry n (combine n bs bank a) i j = amplitude bs (waves bs a) i j := by
  let ij := finProdFinEquiv (⟨i,hi⟩,⟨j,hj⟩)
  have hk : j+n*i < n*n := ij.isLt
  have e := (@finProdFinEquiv n n).symm_apply_apply (⟨i,hi⟩,⟨j,hj⟩)
  rw [finProdFinEquiv_symm_apply] at e
  have ei : (j+n*i)/n = i := congrArg (fun p => p.1.val) e
  have ej : (j+n*i)%n = j := congrArg (fun p => p.2.val) e
  rw [combine_eq hb hs]
  simp only [entry,packBoxes]
  rw [read_offset (fun k _ => (raw_bound hs hl (k/n) (k%n)).1) (by decide) hk,
    read_offset (fun k _ => (raw_bound hs hl (k/n) (k%n)).2) (by decide) hk,ei,ej]
  rfl

end Stage7C.Phase.Vector
