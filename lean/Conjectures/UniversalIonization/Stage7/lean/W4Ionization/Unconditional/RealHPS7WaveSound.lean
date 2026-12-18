import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard00
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard01
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard02
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard03
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard04
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard05
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard06
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard07
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard08
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard09
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard10
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard11
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard12
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard13
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard14
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard15
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard16
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard17
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard18
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard19
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard20
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard21
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard22
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPS7WaveShard23
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.FourChannelLower
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.VariationalBridge

namespace W4Ionization.Unconditional.HPS7Wave

open W4Ionization.Universal
open private expSquare expBase expTaylor from Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.IntervalArith
open private rationalBounds from Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.ResidualArith
open private FourChannel.stepsOK FourChannel.transition FourChannel.firstWave
  FourChannel.restWaves FourChannel.channelSums FourChannel.fastEndpoint
  FourChannel.Bernstein FourChannel.Bernstein.mk FourChannel.Bernstein.check FourChannel.Bernstein.left
  FourChannel.Bernstein.right FourChannel.channelBernstein FourChannel.localCurvature
  FourChannel.expUpper FourChannel.fastRate FourChannel.weightScale
  from Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.FourChannelArith

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/- The value map is a homomorphism into the rational arithmetic of FourChannel. -/
def val (x : Q) : ℚ := x.n / (x.d : ℚ)

private theorem denom_pos (x : Q) : (0 : ℚ) < x.d := by exact_mod_cast x.pos

@[simp] private theorem val_nat (n : Nat) : val (OfNat.ofNat n : Q) = (n:ℚ) := by
  change ((n:Int):ℚ) / 1 = _
  simp

@[simp] private theorem val_add (x y : Q) : val (x+y) = val x + val y := by
  change ((x.n*(y.d:Int)+y.n*(x.d:Int):Int):ℚ) / ((x.d*y.d:Nat):ℚ) = _
  simp only [val, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp [(denom_pos x).ne', (denom_pos y).ne']

@[simp] private theorem val_neg (x : Q) : val (-x) = -val x := by
  change ((-x.n:Int):ℚ)/x.d = _
  simp [val, neg_div]

@[simp] private theorem val_sub (x y : Q) : val (x-y) = val x - val y := by
  change val (x + -y) = _
  simp [sub_eq_add_neg]

@[simp] private theorem val_mul (x y : Q) : val (x*y) = val x * val y := by
  change ((x.n*y.n:Int):ℚ)/((x.d*y.d:Nat):ℚ) = _
  simp [val, div_mul_div_comm]

@[simp] private theorem val_inv (x : Q) : val x.inv = (val x)⁻¹ := by
  obtain ⟨n,d,hd⟩ := x
  cases n with
  | ofNat n => cases n <;> simp [Q.inv, val]; rfl
  | negSucc n => simp [Q.inv, val, Int.negSucc_eq, Nat.cast_add, neg_div, ←div_neg, add_comm]

@[simp] private theorem val_div (x y : Q) : val (x/y) = val x / val y := by
  change val (x*y.inv) = _
  simp [div_eq_mul_inv]

private theorem ceil_val (x : Q) : x.ceil = ⌈val x⌉ :=
  (Rat.ceil_intCast_div_natCast x.n x.d).symm

private theorem halve_eq (p q : ℤ) (n k : ℕ) : halve p q n k = halveSteps p q n k := by
  induction n generalizing q k with
  | zero => rfl
  | succ n ih => simp only [halve, halveSteps, ih]

private theorem taylor_eq (p q : ℤ) (n : ℕ) : taylor p q n = expTaylor p q n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [taylor, expTaylor, ih]; rfl

private theorem baseExp_eq (p q : ℤ) : baseExp p q = expBase p q := by
  unfold baseExp expBase
  rw [taylor_eq]
  generalize expTaylor p q 10 = z
  obtain ⟨t,s⟩ := z
  simp only [Int.natCast_natAbs]
  rfl

private theorem squares_eq (k : ℕ) (x : Code) : squares k x = expSquare^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [squares, ih, Function.iterate_succ_apply]; rfl

private theorem upperExp_eq (x : Q) : val (upperExp x) = (rationalBounds false (val x)).2 := by
  have he : val x = Rat.normalize x.n x.d x.pos.ne' := by
    rw [Rat.normalize_eq_mkRat, Rat.mkRat_eq_div]; rfl
  unfold upperExp rationalBounds
  rw [he, Rat.num_normalize, Rat.den_normalize]
  dsimp only
  split
  · rw [halve_eq]
    unfold expFixed
    generalize halveSteps _ _ 20 0 = z
    obtain ⟨k,d⟩ := z
    dsimp only
    rw [baseExp_eq, squares_eq]
    rfl
  · decide +kernel

private theorem exp_bound (r a : Q) :
    val (upperExp (-r*a)) = FourChannel.expUpper (val r) (val a) := by
  have hzero : rationalBounds true 0 = (1,1) := by decide +kernel
  rw [upperExp_eq, val_mul, val_neg]
  simp [FourChannel.expUpper, termEstimate, hzero]

private theorem radius_eq (i : ℕ) : val (radius i) = 3*(i:ℚ)/8192 := by
  simp [radius, val]

private theorem radius_jump (h : Fin 6) : val (radius (2^h.val)) = gridJump h := by
  simp [radius_eq, gridJump]

private theorem radius_next (i : ℕ) (h : Fin 6) :
    val (radius (i + 2^h.val)) = val (radius i) + gridJump h := by
  simp only [radius_eq, gridJump, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  ring

private theorem error_eq (i : ℕ) : val (error i) = (i:ℚ) * waveIncrement := by
  unfold error
  rw [val_mul, show val (1/1000000000 + 6/1099511627776) = waveIncrement by decide +kernel]
  simp [val]

private theorem error_next (i : ℕ) : val (error (i+1)) = val (error i) + waveIncrement := by
  simp [error_eq, add_mul]

private theorem penalty_eq (c : Params) (i : ℕ) (h : Fin 6) :
    val (penalty c i h) =
      FourChannel.localCurvature (val c.slow, val c.fast) (val (radius i)) * gridJump h ^ 2 / 8 := by
  unfold penalty
  dsimp only
  simp only [val_div, val_mul, exp_bound, radius_jump, val_add, FourChannel.localCurvature,
    ← pow_two, show val (2 : Q) = 2 by decide +kernel,
    show val (69 : Q) / val (20 : Q) = FourChannel.fastRate by decide +kernel,
    show val (8 : Q) = 8 by decide +kernel]

/- Interpret the packed digits and verify the complex multiplication error. -/
def toTerm (t : Term) : FourTerm :=
  ⟨t.degree, val t.rate, val t.frequency, val t.coefficient⟩

def decode (r : Row) : WaveCode := (r.1 - scale, r.2 - scale)

def toEntry (v : Entry) : FourChannel.Entry :=
  ⟨toTerm v.term, v.weight, fun h => decode (v.rotations h)⟩

def toRow (p : Row) : PackedWaveRow := ⟨p.1,p.2⟩

def toStep (x : Step) : WaveStep := (x.1, toRow x.2)

private theorem first_eq (p : Option Row) :
    decode (first p) = FourChannel.firstWave (p.map toRow) := by
  cases p <;> rfl

private theorem rest_eq (p : Option Row) :
    (rest p).map toRow = FourChannel.restWaves (p.map toRow) := by
  cases p <;> rfl

private theorem distance_eq (x y : ℕ) : (distance x y : ℤ) = |(x:ℤ) - y| := by
  unfold distance
  rw [abs_eq_max_neg]
  omega

private theorem transition_eq (a b r : Row) :
    transition a b r = FourChannel.transition (decode a) (decode b) (decode r) := by
  unfold transition FourChannel.transition
  dsimp only
  congr 1
  apply propext
  rw [← Nat.cast_le (α := ℤ), Nat.cast_add, distance_eq, distance_eq]
  simp only [decode, bias, scale, scaleS, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring_nf

private theorem moves_eq (h : Fin 6) (vs : List Entry) (a b : Option Row) :
    moves h vs a b = FourChannel.stepsOK h (vs.map toEntry) (a.map toRow) (b.map toRow) := by
  induction vs generalizing a b with
  | nil => rfl
  | cons v vs ih =>
    rw [moves, List.map_cons, FourChannel.stepsOK, ih, transition_eq, first_eq, first_eq,
      rest_eq, rest_eq]
    rfl

private def digit : Option ℕ → ℤ
  | none => scale
  | some r => (r % 4398046511104 : ℕ) - scale

private def rawSum : List (Fin 4 × ℤ) → Option ℕ → Fin 4 → ℤ
  | [], _, _ => 0
  | (j,w)::xs, p, l =>
    (if j = l then w*digit p else 0) + rawSum xs (skipDigits 1 p) l

private theorem skip_next (n : ℕ) (p : Option ℕ) :
    skipDigits (n+1) p = skipDigits n (skipDigits 1 p) := by
  cases p <;> simp [skipDigits, Nat.div_div_eq_div_mul, pow_succ']

private theorem weighted_cons (w : ℕ) (ws : List ℕ) (p : Option ℕ) :
    weighted (w::ws) p =
      w * digit p +
        weighted ws (skipDigits 1 p) := by
  cases p <;> simp [weighted, dot, skipDigits, scale, bias, digit] <;> ring

private theorem block_sum (v : Block) (xs : List (Fin 4 × ℤ)) (p : Option ℕ) (l : Fin 4) :
    rawSum (v.expand ++ xs) p l =
      (if v.degree = l then signed v.negative (weighted v.weights p) else 0) +
        rawSum xs (skipDigits v.weights.length p) l := by
  obtain ⟨j,neg,ws⟩ := v
  induction ws generalizing p with
  | nil => cases p <;> simp [Block.expand, signed, weighted, skipDigits, dot]
  | cons w ws ih =>
    simp only [Block.expand, List.map_cons, List.cons_append, rawSum, List.length_cons, weighted_cons]
    rw [skip_next ws.length]
    unfold Block.expand at ih
    rw [ih]
    by_cases hj : j = l
    · cases neg <;> simp [hj, signed, add_assoc]
      exact add_left_comm _ _ _
    · simp [hj]

private theorem grouped_eq (bs : List Block) (p : Option ℕ) (l : Fin 4) :
    sums bs p l = rawSum (bs.flatMap Block.expand) p l := by
  induction bs generalizing p with
  | nil => rfl
  | cons v vs ih => rw [sums, List.flatMap_cons, block_sum, ih]

private theorem rawSum_eq (vs : List Entry) (p : Option Row) (l : Fin 4) :
    rawSum (vs.map fun v => (v.term.degree, v.weight)) (p.map Prod.fst) l =
      FourChannel.channelSums (vs.map toEntry) (p.map toRow) l := by
  induction vs generalizing p with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons, rawSum, List.map_cons, FourChannel.channelSums, ← rest_eq, ← ih]
    cases p <;> rfl

/- The integer bounds and every de Casteljau subdivision coincide. -/
private def toBernstein (v : Cubic) : FourChannel.Bernstein :=
  FourChannel.Bernstein.mk v.a v.b v.c v.d

private theorem cubic_eq (n : ℕ) (p : Cubic) (m : ℤ) :
    p.check m n = FourChannel.Bernstein.check (toBernstein p) m n := by
  induction n generalizing p m with
  | zero => rfl
  | succ n ih =>
    rw [Cubic.check, FourChannel.Bernstein.check, ih, ih]
    rfl

private theorem endpoint_eq (c : Params)
    (hb : c.blocks.flatMap Block.expand = c.entries.map fun v => (v.term.degree, v.weight))
    (pen e : Q) (p : Option Row) :
    endpoint c pen e p = FourChannel.fastEndpoint (val c.kappa) (val pen) (val e) (val c.total)
      (FourChannel.channelSums (c.entries.map toEntry) (p.map toRow)) := by
  have hscale : val (32985348833280000000000 : Q) =
      3*((FourChannel.weightScale:ℚ)*scaleS) := by decide +kernel
  unfold endpoint FourChannel.fastEndpoint
  dsimp only
  rw [cubic_eq, ceil_val]
  simp only [grouped_eq, hb, rawSum_eq]
  simp only [val_mul, val_add, val_sub, val_div, hscale,
    show val (1 : Q) = 1 by decide +kernel, show val (2 : Q) = 2 by decide +kernel]
  rfl

/-- The arithmetic checks imply the original check on the entire path, with
exactly the same grid points and cumulative error at the end of the path. -/
theorem checkWavePart_sound {c : Params} {s t : State} {xs : List Step}
    (hb : c.blocks.flatMap Block.expand = c.entries.map fun v => (v.term.degree, v.weight))
    (hc : checkWavePart c s t xs = true)
    (finish : ℚ → ℚ → Option PackedWaveRow → Bool)
    (hf : finish (val (radius t.index)) (val (error t.count)) (t.row.map toRow) = true) :
    FourChannel.checkWavePath (val c.kappa) (val c.total) (val c.slow, val c.fast)
      (c.entries.map toEntry) finish (val (radius s.index)) (val (error s.count))
      (s.row.map toRow) (xs.map toStep) = true := by
  induction xs generalizing s with
  | nil =>
    have h : s = t := of_decide_eq_true hc
    subst s
    exact hf
  | cons x xs ih =>
    obtain ⟨h,b⟩ := x
    simp only [checkWavePart, Bool.and_eq_true] at hc
    have hstep := hc.1
    have hrest := ih hc.2
    simp only [checkWaveCell, moves_eq, endpoint_eq c hb, penalty_eq, error_next, Option.map_some]
      at hstep
    simp only [advance, radius_next, error_next, Option.map_some] at hrest
    rw [List.map_cons, toStep, FourChannel.checkWavePath]
    exact Bool.and_eq_true_iff.mpr ⟨hstep, hrest⟩

/-- The rational certificate uses the checked, biased rotations and the
original dictionary. The six rotation bounds per entry use the analytic
checker directly. Split this one-time computation into bounded groups. -/
def entries : List FourChannel.Entry := waves.map toEntry
def terms : List FourTerm := dictionary.map toTerm

section
set_option maxHeartbeats 0

private theorem rotations0 :
    ((entries.drop 0).take 20).all FourChannel.Entry.check = true := by
  decide +kernel

private theorem rotations1 :
    ((entries.drop 20).take 20).all FourChannel.Entry.check = true := by
  decide +kernel

private theorem rotations2 :
    ((entries.drop 40).take 20).all FourChannel.Entry.check = true := by
  decide +kernel

private theorem rotations3 :
    ((entries.drop 60).take 20).all FourChannel.Entry.check = true := by
  decide +kernel

private theorem rotations4 :
    ((entries.drop 80).take 20).all FourChannel.Entry.check = true := by
  decide +kernel

private theorem rotations5 :
    ((entries.drop 100).take 20).all FourChannel.Entry.check = true := by
  decide +kernel

private theorem rotations6 :
    ((entries.drop 120).take 20).all FourChannel.Entry.check = true := by
  decide +kernel

private theorem rotations7 :
    (entries.drop 140).all FourChannel.Entry.check = true := by
  decide +kernel

private theorem rotations_next {i : ℕ}
    (h : ((entries.drop i).take 20).all FourChannel.Entry.check = true)
    (t : (entries.drop (i+20)).all FourChannel.Entry.check = true) :
    (entries.drop i).all FourChannel.Entry.check = true := by
  have h' : ((entries.drop i).drop 20).all FourChannel.Entry.check = true := by
    rwa [List.drop_drop]
  rw [← List.take_append_drop 20 (entries.drop i), List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,h'⟩

private theorem rotations : entries.all FourChannel.Entry.check = true := by
  have h := rotations_next rotations0 (rotations_next rotations1 (rotations_next rotations2
    (rotations_next rotations3 (rotations_next rotations4 (rotations_next rotations5
      (rotations_next rotations6 rotations7))))))
  rw [List.drop_zero] at h
  exact h

private theorem curvature_eq :
    FourChannel.curvature (entries.map FourChannel.Entry.term) = (val params.slow, val params.fast) := by
  decide +kernel

private theorem total_eq : FourChannel.absWeight entries = val params.total := by
  decide +kernel

private theorem tail_ok :
    FourChannel.tailCheck (189667/200000) (fourResidualTerms (89/20) (189667/200000) terms) = true := by
  decide +kernel

private theorem terms_ok :
    decide (entries.map FourChannel.Entry.term =
      fourResidualTerms (89/20) (189667/200000) terms) = true := by
  decide +kernel

theorem terms_valid : ∀ d ∈ terms, 0 ≤ d.rate ∧ 0 ≤ d.coefficient := by
  have h : terms.all (fun d => decide (0 ≤ d.rate ∧ 0 ≤ d.coefficient)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

end

def path : List Step :=
  part00 ++ (
    part01 ++ (part02 ++ (part03 ++ (part04 ++ (part05 ++ (
    part06 ++ (part07 ++ (part08 ++ (part09 ++ (part10 ++ (
    part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15 ++ (
    part16 ++ (part17 ++ (part18 ++ (part19 ++ (part20 ++ (
    part21 ++ (part22 ++ (part23)))))))))))))))))))))))

theorem path_ok : checkWavePart params state00 state24 path = true :=
  checkWavePart_append part00_ok
    (checkWavePart_append part01_ok
    (checkWavePart_append part02_ok
    (checkWavePart_append part03_ok
    (checkWavePart_append part04_ok
    (checkWavePart_append part05_ok
    (checkWavePart_append part06_ok
    (checkWavePart_append part07_ok
    (checkWavePart_append part08_ok
    (checkWavePart_append part09_ok
    (checkWavePart_append part10_ok
    (checkWavePart_append part11_ok
    (checkWavePart_append part12_ok
    (checkWavePart_append part13_ok
    (checkWavePart_append part14_ok
    (checkWavePart_append part15_ok
    (checkWavePart_append part16_ok
    (checkWavePart_append part17_ok
    (checkWavePart_append part18_ok
    (checkWavePart_append part19_ok
    (checkWavePart_append part20_ok
    (checkWavePart_append part21_ok
    (checkWavePart_append part22_ok
    (part23_ok)))))))))))))))))))))))

private theorem grid_pass :
    FourChannel.checkWaveGrid (189667/200000) entries (path.map toStep) = true := by
  unfold FourChannel.checkWaveGrid
  rw [rotations, Bool.true_and, total_eq, curvature_eq]
  have h := checkWavePart_sound (c := params) blocks_eq path_ok
    (fun a _ _ => decide (a = 3)) (by decide +kernel)
  rw [show val params.kappa = 189667/200000 by decide +kernel,
    show val (radius state00.index) = 0 by decide +kernel,
    show val (error state00.count) = 0 by decide +kernel] at h
  exact h

def certificate : FourChannel.Certificate :=
  { exponent := 89/20, kappa := 189667/200000, dictionary := terms,
    waves := entries, path := path.map toStep }

theorem certificate_ok : FourChannel.checkWaveCert certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨tail_ok, terms_ok⟩, grid_pass⟩

theorem residual_nonneg (u t : ℝ) (hu : 0 ≤ u) (ht : |t| ≤ 1) :
    0 ≤ scaledFourResidual (89/20) (189667/200000) terms u t :=
  FourChannel.checkWaveCert_sound certificate certificate_ok u t hu ht

end W4Ionization.Unconditional.HPS7Wave

namespace W4Ionization.Unconditional

open W4Ionization.Universal
open scoped ENNReal

theorem beta3D_s445_v2_ge : (189667/200000 : ℝ≥0∞) ≤ beta3D (89/20) := by
  have h := beta3D_ge_of_four_channel (s := (89/20 : ℚ)) (κ := (189667/200000 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    HPS7Wave.terms HPS7Wave.residual_nonneg HPS7Wave.terms_valid
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  rw [ENNReal.ofReal_div_of_pos (by norm_num)] at h
  norm_num at h
  exact h

theorem beta3D_s445_v2_ge_toReal : (189667/200000 : ℝ) ≤ (beta3D (89/20)).toReal := by
  have hfinite := (variational_ceiling_bound (89/20) (by norm_num)).trans_lt
    (show (4769/5000 : ℝ≥0∞) < ⊤ from ENNReal.div_lt_top (by simp) (by norm_num))
  have h : ENNReal.ofReal (189667/200000 : ℝ) ≤ beta3D (89/20) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simpa using beta3D_s445_v2_ge
  exact (ENNReal.ofReal_le_iff_le_toReal hfinite.ne).mp h

end W4Ionization.Unconditional
