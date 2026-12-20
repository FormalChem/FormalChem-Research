import Mask

namespace RefinedBMV.Phase7H
set_option maxHeartbeats 1000000

noncomputable def Form.val (f : Format) (t : Coord) : Form → ℝ
  | .zero => 0
  | .lit n => n
  | .X => t.x
  | .Y => t.y
  | .add a b => a.val f t + b.val f t
  | .neg a => -a.val f t
  | .mul a b => a.val f t * b.val f t
  | .pow a n => a.val f t ^ n
  | .times n a => n * a.val f t

def Word.Valid (f : Format) (t : Coord) (u : Word) (v : ℝ) :=
  Sound f.stride f.base t u.d u.mass u.raw v

theorem Word.lit_valid (f : Format) (t : Coord) (n : Nat) :
    Valid f t (.lit n) n := by
  simpa [lit, Valid, mon, Exponents.key] using
    (Sound.mono (stride:=f.stride) (B:=f.base) (r:=t) ⟨0,0⟩ n)

theorem Form.run_sound (f : Format) (t : Coord) (a : Form) :
    Word.Valid f t (a.run f) (a.val f t) := by
  induction a with
  | zero => simpa [run, val] using Word.lit_valid f t 0
  | lit n => exact Word.lit_valid f t n
  | X =>
    simpa [Word.Valid, mon, Exponents.key, run, val] using
      (Sound.mono (stride:=f.stride) (B:=f.base) (r:=t) ⟨1,0⟩ 1)
  | Y =>
    simpa [Word.Valid, mon, Exponents.key, run, val] using
      (Sound.mono (stride:=f.stride) (B:=f.base) (r:=t) ⟨0,1⟩ 1)
  | add _ _ ha hb => exact Sound.sum ha hb
  | neg _ ha => exact Sound.neg ha
  | mul _ _ ha hb => exact Sound.mul ha hb
  | pow a n ha =>
    rw [run, val]
    induction n with
    | zero => simpa [Word.pow] using Word.lit_valid f t 1
    | succ k ih => rw [pow_succ]; exact Sound.mul ih ha
  | times n _ ha => exact Sound.mul (Word.lit_valid f t n) ha

theorem Form.check_sound (f : Format) (a : Form) (h : a.check f = true)
    (i : Coord) (hi : i.Valid) : 0 ≤ a.val f i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hx,hy⟩,hm⟩,hz⟩,he⟩ := h
  have eq : f.base = 2^f.width*2 := by rw [Format.base,pow_succ]
  have hp : 0 < 2^f.width := by positivity
  rw [flat] at he
  obtain ⟨e,hb⟩ := mask_sound (f.width+1) (2^f.width-1) f.count (a.run f).raw.toNat
    (by change _ < f.base; omega) he
  have hv := Sound.to_expansion (a.run_sound f i) hx hy
  apply Expansion.nonneg hv _ hm (a := digit f.base (a.run f).raw.toNat)
  · change _ = (pack f.base f.count _ : ℤ)
    rw [show pack f.base f.count (digit f.base (a.run f).raw.toNat) = _ from e.symm,
      Int.toNat_of_nonneg hz]
  · intro j hj
    have hb' : digit f.base (a.run f).raw.toNat j ≤ 2^f.width-1 := hb j hj
    omega
  · intro j
    exact mul_nonneg (pow_nonneg hi.1 _) (pow_nonneg hi.2 _)

end RefinedBMV.Phase7H
