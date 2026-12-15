import RadixSoundness
import NewtonChain

namespace RefinedBMV.Phase5R5
set_option maxHeartbeats 1000000

def mass : List ℤ → ℕ
  | [] => 0
  | a::as => a.natAbs + mass as

def total : List Cell → ℕ
  | [] => 0
  | a::as => mass a.c + total as

theorem mass_le {a : ℤ} {cs : List ℤ} (ha : a ∈ cs) : a.natAbs ≤ mass cs := by
  induction cs with
  | nil => contradiction
  | cons x xs ih =>
    rw [mass]
    rcases List.mem_cons.mp ha with rfl | ht
    · omega
    · exact (ih ht).trans (Nat.le_add_left _ _)

theorem zip_mass (a b : List ℤ) : mass (zipAdd a b) ≤ mass a + mass b := by
  induction a generalizing b with
  | nil => simp [mass, zipAdd]
  | cons x xs ih =>
    cases b with
    | nil => simp [mass, zipAdd]
    | cons y ys =>
      rw [zipAdd, mass, mass, mass]
      have := Int.natAbs_add_le x y
      have := ih ys
      omega

theorem adv_mass (s o : ℤ) (cs : List ℤ) (p : ℤ) :
    mass (adv s o cs p) ≤ ((s+o).natAbs + s.natAbs)*mass cs + s.natAbs*p.natAbs := by
  induction cs generalizing p with
  | nil => simp [mass, adv, Int.natAbs_mul]
  | cons a as ih =>
    rw [adv, mass, mass, Nat.mul_add, Nat.add_mul _ _ a.natAbs]
    have hh := Int.natAbs_add_le ((o+s)*a) (s*p)
    rw [add_comm o s, Int.natAbs_mul, Int.natAbs_mul] at hh
    rw [add_comm o s]
    have := ih a
    omega

def Fits (B K : ℕ) (x : Cell) : Prop :=
  x.a.natAbs + (x.a+x.b).natAbs ≤ K ∧ 0 ≤ x.a * (B : ℤ) + (x.a+x.b) + K

instance (B K : ℕ) (x : Cell) : Decidable (Fits B K x) := by unfold Fits; infer_instance

theorem total_step {B K : ℕ} {x : Cell} {xs : List Cell}
    (hx : Fits B K x) (ht : ∀ y ∈ xs, Fits B K y) :
    total (xs.map (step x)) ≤ (2*K+1) * total xs := by
  induction xs with
  | nil => simp [total]
  | cons y ys ih =>
    have hy := (ht y (by simp)).1
    have h1 := hx.1
    have hm : ((y.a-x.a)+(y.b-x.b)).natAbs + (y.a-x.a).natAbs ≤ 2*K+1 := by
      rw [show (y.a-x.a)+(y.b-x.b) = (y.a+y.b) - (x.a+x.b) by ring]
      have := Int.natAbs_sub_le (y.a+y.b) (x.a+x.b)
      have := Int.natAbs_sub_le y.a x.a
      omega
    rw [List.map_cons, total, total, Nat.mul_add]
    refine Nat.add_le_add ?_ (ih fun u hu => ht _ (by simp [hu]))
    exact (adv_mass _ _ _ _).trans (by simpa using Nat.mul_le_mul_right (mass y.c) hm)

theorem zsum_mass (x : Cell) (xs : List Cell) : mass (zsum (x::xs)) ≤ total (x::xs) := by
  have aux (ys : List Cell) (c : List ℤ) :
      mass (ys.foldl (fun z y => zipAdd z y.c) c) ≤ mass c + total ys := by
    induction ys generalizing c with
    | nil => simp [total]
    | cons y ys ih =>
      rw [List.foldl_cons, total]
      exact (ih _).trans (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right (zip_mass _ _) _)
  exact aux xs x.c

theorem horner_zip (r : ℤ) (a b : List ℤ) :
    horner r (zipAdd a b) = horner r a + horner r b := by
  induction a generalizing b with
  | nil => simp [zipAdd, horner]
  | cons x xs ih =>
    cases b with
    | nil => simp [zipAdd, horner]
    | cons y ys =>
      rw [zipAdd, horner, ih, horner, horner]; ring

theorem horner_adv (r s o : ℤ) (cs : List ℤ) (p : ℤ) :
    horner r (adv s o cs p) = (s*r+(s+o))*horner r cs + s*p := by
  induction cs generalizing p with
  | nil => simp [adv, horner]
  | cons x xs ih =>
    rw [adv, horner, ih, horner]; ring

def encode (B K : ℕ) (x : Cell) : Word :=
  let v := horner B x.c
  ⟨(x.a*B + (x.a+x.b) + K : ℤ).toNat, v.toNat, (-v).toNat⟩

private theorem nat_part (a : ℤ) (m : ℕ) : (a*m).toNat = a.toNat * m := by
  by_cases h : 0 ≤ a
  · rw [Int.toNat_mul h (by omega), Int.toNat_natCast]
  · have : a * (m:ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    rw [Int.toNat_of_nonpos this, Int.toNat_of_nonpos (by omega : a ≤ 0), zero_mul]

theorem encode_step {B K : ℕ} {x y : Cell} (hx : Fits B K x) (hy : Fits B K y) :
    encode B K (step x y) = wordStep (encode B K x) (encode B K y) := by
  let i := (encode B K x).key
  let j := (encode B K y).key
  have e : (y.a-x.a)*(B:ℤ)+((y.a-x.a)+(y.b-x.b)) = (j:ℤ)-i := by
    simp only [i,j,encode,Int.toNat_of_nonneg hx.2,Int.toNat_of_nonneg hy.2]
    ring
  unfold wordStep
  split
  next h =>
    have hij : i ≤ j := Nat.ble_eq.mp h
    rw [← Int.ofNat_sub hij] at e
    simp only [encode, step, horner_adv, e, mul_zero, add_zero, mul_comm ((↑(j-i) : ℤ)),
      ← neg_mul, nat_part]
    rfl
  next h =>
    have hji : j ≤ i := le_of_not_ge (fun he => h (Nat.ble_eq.mpr he))
    rw [show (j:ℤ)-i = -((i-j:ℕ):ℤ) by rw [Int.ofNat_sub hji]; ring] at e
    simp only [encode, step, horner_adv, e, mul_zero, add_zero, neg_mul, neg_neg]
    rw [mul_comm ((↑(i-j) : ℤ)), ← neg_mul, nat_part, nat_part]
    rfl


theorem encoded_zsum (B K : ℕ) (x : Cell) (xs : List Cell) :
    horner B (zsum (x::xs)) =
      (((xs.map (encode B K)).foldl (fun s y => Nat.add s y.pos) (encode B K x).pos : ℕ) : ℤ) -
      (((xs.map (encode B K)).foldl (fun s y => Nat.add s y.neg) (encode B K x).neg : ℕ) : ℤ) := by
  have aux (ys : List Cell) (c : List ℤ) (p q : ℕ) (h : horner B c = (p:ℤ)-q) :
      horner B (ys.foldl (fun z y => zipAdd z y.c) c) =
      (((ys.map (encode B K)).foldl (fun s y => Nat.add s y.pos) p : ℕ) : ℤ) -
      (((ys.map (encode B K)).foldl (fun s y => Nat.add s y.neg) q : ℕ) : ℤ) := by
    induction ys generalizing c p q with
    | nil => exact h
    | cons y ys ih =>
      simp only [List.foldl_cons, List.map_cons]
      apply ih
      rw [horner_zip, h]
      change _ = ((p + (horner B y.c).toNat : ℕ) : ℤ) - ((q + (-horner B y.c).toNat : ℕ) : ℤ)
      omega
  exact aux xs x.c _ _ (by simp only [encode]; omega)

def checkColumn (B K d : ℕ) (xs : List Cell) : Bool :=
  Nat.ble 2 B && xs.all (fun x => decide (Fits B K x)) &&
    Nat.ble (2 * total xs * (2*K+1)^xs.length + 1) B &&
      wordSweep B d xs.length (xs.map (encode B K))

theorem packed_trace {B K d : ℕ} (hb : 2 ≤ B) (k : ℕ) (xs : List Cell)
    (hfit : ∀ x ∈ xs, Fits B K x)
    (hh : 2 * total xs * (2*K+1)^k < B)
    (hs : wordSweep B d k (xs.map (encode B K)) = true) :
    ∀ z ∈ trace k xs, ∀ a ∈ z, 0 ≤ a := by
  induction k generalizing xs with
  | zero => simp [trace]
  | succ k ih =>
    cases xs with
    | nil => simp [trace]
    | cons x xs =>
      have hx := hfit x (by simp)
      have ht : ∀ y ∈ xs, Fits B K y := fun y hy => hfit _ (by simp [hy])
      simp only [List.map_cons, wordSweep, Bool.and_eq_true, Nat.ble_eq] at hs
      obtain ⟨⟨hle,hcheck⟩,hs⟩ := hs
      intro z hz
      rw [trace, List.mem_cons] at hz
      rcases hz with rfl | h
      · apply laneCheck_sound hb _ _ hcheck
        · rw [encoded_zsum B K]; exact (Int.ofNat_sub hle).symm
        · intro a ha
          have hm := (mass_le ha).trans (zsum_mass x xs)
          have hp := Nat.le_mul_of_pos_right (2 * total (x::xs))
            (by positivity : 0 < (2*K+1)^(k+1))
          omega
      · have he : (xs.map (encode B K)).map (wordStep (encode B K x)) =
            (xs.map (step x)).map (encode B K) := by
          rw [List.map_map, List.map_map]
          exact List.map_congr_left (fun y hy => (encode_step hx (ht y hy)).symm)
        rw [he] at hs
        refine ih _ ?_ ?_ hs z h
        · intro y hy
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
          exact ht a ha
        · apply lt_of_le_of_lt _ hh
          have hle := total_step hx ht
          have hle' : total xs ≤ total (x::xs) := by rw [total]; omega
          calc
            _ ≤ 2 * ((2*K+1)*total (x::xs)) * (2*K+1)^k :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hle.trans (Nat.mul_le_mul_left _ hle')))
            _ = _ := by ring

theorem checkColumn_sound {B K d : ℕ} {xs : List Cell}
    (h : checkColumn B K d xs = true) {M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) :
    0 ≤ expSum M xs t := by
  simp only [checkColumn, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb,hfit⟩,hh⟩,hs⟩ := h
  exact chain_nonneg (expSum_chain M xs xs.length le_rfl (fun z hz =>
    polyVal_nonneg hM (packed_trace hb _ _ hfit hh hs z hz))) ht

end RefinedBMV.Phase5R5
