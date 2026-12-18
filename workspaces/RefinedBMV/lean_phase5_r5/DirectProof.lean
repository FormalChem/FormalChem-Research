import AffineReplay
namespace RefinedBMV.Phase5R5

set_option maxHeartbeats 1200000
theorem spread_correct (B w n v : ℕ) :
    horner B (unpack w n v) = (spread (2^w) B n v : ℤ) - offset w B n := by
  induction n generalizing v with
  | zero => simp [horner, unpack, spread, offset]
  | succ n ih =>
    rw [unpack, horner, ih, spread, offset]
    change _ = (((v % 2^w + B * spread (2^w) B n (v/2^w) : ℕ) : ℤ) - _)
    push_cast; ring

theorem unpack_mass (w n v : ℕ) : mass (unpack w n v) ≤ n * 2^w := by
  induction n generalizing v with
  | zero => simp [unpack, mass]
  | succ n ih =>
    rw [unpack,mass,Nat.succ_mul,Nat.add_comm (_ * _)]
    apply Nat.add_le_add _ (ih _)
    have hm := Nat.mod_lt v (by positivity : 0 < 2^w)
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le w 1)
    have aux (x y z : ℕ) (h : x ≤ z) (h₂ : y ≤ z) : ((x:ℤ)-y).natAbs ≤ z := by omega
    exact aux _ _ _ hm.le hp

def shifted (w : ℕ) (pre : List Strip) (y : Strip) : Slice :=
  ⟨y.a,y.b,fun i => pre.foldl
    (fun c x => adv (y.a-x.a) (y.b-x.b) c 0) (y.cell w i)⟩

theorem shifted_snoc (w : ℕ) (pre : List Strip) (x y : Strip) :
    shifted w (pre ++ [x]) y = Slice.advance (shifted w pre x) (shifted w pre y) := by
  simp [shifted, Slice.advance, List.foldl_append]

theorem shifted_mass (w K B : ℕ) (pre : List Strip) (y : Strip) (i : ℕ)
    (hy : keyOK B K y.a y.b = true) (h : ∀ x ∈ pre, keyOK B K x.a x.b = true) :
    mass ((shifted w pre y).coeff i) ≤ 13*2^w*(2*K+1)^pre.length := by
  induction pre using List.reverseRecOn with
  | nil => simpa [shifted, Strip.cell] using unpack_mass w 13
              (y.payload / 2^(w*13*i) % 2^(w*13))
  | append_singleton pre x ih =>
    have hx := h x (by simp)
    simp only [keyOK, Bool.and_eq_true, Nat.ble_eq] at hx hy
    have hm : ((y.a-x.a)+(y.b-x.b)).natAbs+(y.a-x.a).natAbs ≤ 2*K+1 := by
      rw [show (y.a-x.a)+(y.b-x.b) = (y.a+y.b) - (x.a+x.b) by ring]
      have := Int.natAbs_sub_le (y.a+y.b) (x.a+x.b)
      have := Int.natAbs_sub_le y.a x.a
      omega
    rw [shifted_snoc, List.length_append, List.length_singleton, pow_succ]
    apply (adv_mass (y.a-x.a) (y.b-x.b) ((shifted w pre y).coeff i) 0).trans
    rw [Int.natAbs_zero,mul_zero,add_zero,mul_comm,←mul_assoc]
    exact Nat.mul_le_mul (ih (fun z hz => h _ (by simp [hz]))) hm

theorem shifted_eval (w K B : ℕ) (pre : List Strip) (y : Strip) (i : ℕ)
    (hy : keyOK B K y.a y.b = true)
    (h : ∀ x ∈ pre, keyOK B K x.a x.b = true ∧ x.key B K ≤ y.key B K) :
    horner B ((shifted w pre y).coeff i) =
      (multiplier B K pre y : ℤ) * horner B (y.cell w i) := by
  induction pre using List.reverseRecOn with
  | nil => simp [shifted, multiplier]
  | append_singleton pre x ih =>
    obtain ⟨hx,hxy⟩ := h x (by simp)
    simp only [keyOK, Bool.and_eq_true, decide_eq_true_eq] at hx hy
    have he : (y.a-x.a)*(B:ℤ)+((y.a-x.a)+(y.b-x.b)) = ((y.key B K - x.key B K : ℕ) : ℤ) := by
      rw [Int.ofNat_sub hxy]
      simp only [Strip.key,keyOf,Int.toNat_of_nonneg hx.2,Int.toNat_of_nonneg hy.2]
      ring
    rw [shifted_snoc]
    change horner B (adv (y.a-x.a) (y.b-x.b) ((shifted w pre y).coeff i) 0) = _
    rw [horner_adv,he,ih (fun z hz => h z (by simp [hz]))]
    simp only [multiplier, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [Nat.mul_eq, Nat.sub_eq, Nat.cast_mul]
    ring

def combine (w : ℕ) (pre ys : List Strip) (i : ℕ) : List ℤ :=
  ((ys.map (shifted w pre)).map fun y => y.coeff i).foldr zipAdd []

theorem combine_mass (w K B : ℕ) (pre ys : List Strip) (i : ℕ)
    (hp : ∀ x ∈ pre, keyOK B K x.a x.b = true)
    (hy : ∀ y ∈ ys, keyOK B K y.a y.b = true) :
    mass (combine w pre ys i) ≤ ys.length * (13*2^w*(2*K+1)^pre.length) := by
  induction ys with
  | nil => simp [combine, mass]
  | cons y ys ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (_ * _)]
    exact (zip_mass _ _).trans (Nat.add_le_add
      (shifted_mass w K B pre y i (hy y (by simp)) hp) (ih (fun z hz => hy z (by simp [hz]))))


theorem extract_eq (w B v : ℕ) : extract w B v = spread (2^w) B 13 v := by
  dsimp only [extract]
  split
  next h => rw [Nat.beq_eq.mp h]; rfl
  next => rfl

private theorem fold_add {α : Type} (f : α → ℕ) (l : List α) (a : ℕ) :
    l.foldl (fun z y => Nat.add z (f y)) a =
      a + l.foldl (fun z y => Nat.add z (f y)) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (Nat.add a _), ih (Nat.add 0 _)]
    simp [Nat.add_assoc]

theorem raw_cons (w B i : ℕ) (y : ℕ × ℕ) (ys : List (ℕ × ℕ)) :
    rawColumn w B i (y::ys) = y.2 *
      spread (2^w) B 13 (y.1 / (2^(w*13*i)) % (2^(w*13))) + rawColumn w B i ys := by
  unfold rawColumn
  simp only [List.foldl_cons]
  rw [fold_add (fun z : ℕ × ℕ => Nat.mul z.2 (extract w B
    (Nat.mod (Nat.div z.1 (Nat.pow (Nat.pow (Nat.pow 2 w) 13) i)) (Nat.pow (Nat.pow 2 w) 13)))) ys]
  simp only [Nat.add_eq, Nat.zero_add, Nat.mul_eq, extract_eq, pow_mul]
  rfl

theorem bias_cons (w B : ℕ) (y : ℕ × ℕ) (ys : List (ℕ × ℕ)) :
    biasColumn w B (y::ys) = offset w B 13 * y.2 + biasColumn w B ys := by
  unfold biasColumn
  rw [List.foldl_cons, fold_add Prod.snd ys]
  simp [Nat.mul_add]

theorem combine_eval (w K B : ℕ) (pre ys : List Strip) (i : ℕ)
    (hp : ∀ x ∈ pre, keyOK B K x.a x.b = true)
    (hy : ∀ y ∈ ys, keyOK B K y.a y.b = true)
    (hord : ∀ x ∈ pre, ∀ y ∈ ys, x.key B K ≤ y.key B K) :
    horner B (combine w pre ys i) =
      (rawColumn w B i (weightedData B K pre ys) : ℤ) - biasColumn w B (weightedData B K pre ys) := by
  induction ys with
  | nil => simp [combine, horner, weightedData, rawColumn, biasColumn]
  | cons y ys ih =>
    change horner B (zipAdd ((shifted w pre y).coeff i) (combine w pre ys i)) =
      (rawColumn w B i ((y.payload, multiplier B K pre y)::weightedData B K pre ys) : ℤ) -
        biasColumn w B ((y.payload, multiplier B K pre y)::weightedData B K pre ys)
    rw [horner_zip, shifted_eval _ K _ _ _ _ (hy y (by simp))
      (fun x h => ⟨hp x h,hord x h y (by simp)⟩),
      ih (fun z h => hy z (by simp [h])) (fun x hx z hz => hord x hx z (by simp [hz])),
      Strip.cell, spread_correct, raw_cons, bias_cons]
    simp only [Nat.cast_add, Nat.cast_mul]
    ring

theorem directWords_eq (s : AffineSource) (K B : ℕ) (pre ys : List Strip)
    (hp : ∀ x ∈ pre, keyOK B K x.a x.b = true)
    (hy : ∀ y ∈ ys, keyOK B K y.a y.b = true)
    (hord : ∀ x ∈ pre, ∀ y ∈ ys, x.key B K ≤ y.key B K) :
    directWords s B K pre ys =
      (project s.xs (ys.map (shifted s.width pre))).map (encode B K) := by
  unfold directWords project asColumn
  rw [List.map_map]
  apply List.map_congr_left
  intro ⟨x,i⟩ _
  change Word.mk _ _ _ = encode B K ⟨x.a,x.b,combine s.width pre ys i⟩
  simp only [encode, keyOf, combine_eval s.width K B pre ys i hp hy hord]
  congr 1 <;> omega

end RefinedBMV.Phase5R5
