import BoxSeedRows
import BoxRawEval
import BoxLane

namespace RefinedBMV.AllNCubic.Interior

theorem box_horner_congr (b : ℤ) (n : ℕ) {f g : ℕ → ℤ} (h : ∀ i < n, f i = g i) :
    boxHorner b n f = boxHorner b n g := by
  have aux (t : List ℕ) (ht : ∀ i ∈ t, i<n) :
      t.foldr (fun i z => f i+b*z) 0 = t.foldr (fun i z => g i+b*z) 0 := by
    induction t with
    | nil => rfl
    | cons i t ih => simp only [List.foldr_cons,h i (ht _ (by simp)),ih (fun j hj => ht j (by simp [hj]))]
  exact aux _ (fun _ => List.mem_range.mp)

theorem box_shift_as_power (w p : ℕ) : (((1 <<< (w*p) : ℕ):ℤ)) = (((1 <<< w : ℕ):ℤ))^p := by
  simp only [Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul]

private theorem no_bias (b : ℤ) (n : ℕ) : boxBias b 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [boxBias,ih]

theorem box_cell_digit (b x : ℤ) (hb : 0 < b) (a d j : ℕ) (hj : j ≤ d) :
    (((x/b^a) % b^(d+1))/b^j) % b = (x/b^(a+j)) % b := by
  have h : (x/b^a)%b^(d+1) ≡ x/b^a [ZMOD b^(d+1)] := Int.emod_emod _ _
  have dv : b^(j+1) ∣ b^(d+1) := by
    use b^(d-j)
    rw [← pow_add]
    congr 1; omega
  have he := box_packed_digit_modEq b 0 hb j _ _ (h.of_dvd dv)
  simpa [boxPackedDigit,no_bias,Int.ediv_ediv_of_nonneg (pow_nonneg hb.le a),pow_add] using he

theorem box_read_source_cell (c : BoxSeedLayout) (s : List BoxAtom) (k l j : ℕ)
    (hw : 0 < c.sourceWidth) (hr : c.degree < c.sourceStride)
    (hmax : ∀ a ∈ s, 2*c.degree+a.epsDegree < c.sourceStride)
    (hm : c.groupMass s k < c.sourceBase/2) (hl : l<c.qCap+1) (hj : j<c.degree+1) :
    let b := c.sourceBase
    let x := c.groupPacked s k + boxLaneBias c.sourceWidth (c.sourceStride*(c.qCap+1))
    (((x/b^(c.sourceStride*l))%b^(c.degree+1))/b^j)%b-b/2 =
      boxRaw s c.betaCap c.qCap k l j := by
  let b := c.sourceBase
  let slots := c.sourceStride*(c.qCap+1)
  have hb : 0 < b := by
    change (0:ℤ) < ((1 <<< c.sourceWidth : ℕ):ℤ)
    exact_mod_cast (show 0 < (1 <<< c.sourceWidth : ℕ) by simp [Nat.shiftLeft_eq])
  rw [box_grouped_raw_mass] at hm
  change boxBoundRaw s c.betaCap c.qCap k c.degree < b/2 at hm
  have hpos : c.sourceStride*l+j < slots := by
    dsimp [slots]
    have h₁ : c.sourceStride * (l+1) ≤ c.sourceStride * (c.qCap+1) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at h₁; omega
  have read := box_raw_lane s b (b/2) c.sourceStride c.betaCap c.qCap k c.degree l j
    (by omega) (by omega) hr hmax hb hm.le (by omega)
  have hread : boxLane c.sourceWidth slots (c.sourceStride*l+j) (c.groupPacked s k) =
      boxRaw s c.betaCap c.qCap k l j := by
    refine (box_lane_eq_digit _ _ _ hw hpos _).trans ?_
    rw [box_grouped_raw_eval]
    exact read
  unfold boxLane at hread
  simp only [box_shift_as_power] at hread
  let x := c.groupPacked s k + boxLaneBias c.sourceWidth slots
  change (x / b^(c.sourceStride*l+j))%b-b/2 = _ at hread
  change (((x/b^(c.sourceStride*l))%b^(c.degree+1))/b^j)%b-b/2 = _
  rw [box_cell_digit b x hb _ _ _ (by omega)]
  exact hread

theorem box_make_row_sound (c : BoxSeedLayout) (s : List BoxAtom) (k : ℕ)
    (hw : 0 < c.sourceWidth) (hr : c.degree < c.sourceStride)
    (hmax : ∀ a ∈ s, 2*c.degree+a.epsDegree < c.sourceStride)
    (hm : c.groupMass s k < c.sourceBase/2) :
    c.makeRow s k =
      boxHorner (((1 <<< c.jetWidth : ℕ):ℤ)^c.jetStride) (c.qCap+1) (fun l =>
        boxHorner ((1 <<< c.jetWidth : ℕ):ℤ) (c.degree+1) (fun j =>
          boxSeed s c.betaCap c.qCap c.precision k l j)) := by
  unfold BoxSeedLayout.makeRow
  apply box_horner_congr; intro l hl
  apply box_horner_congr; intro j hj
  simp only [box_shift_as_power]
  exact congrArg (fun z => c.round z k l j) (box_read_source_cell c s k l j hw hr hmax hm hl hj)

end RefinedBMV.AllNCubic.Interior
