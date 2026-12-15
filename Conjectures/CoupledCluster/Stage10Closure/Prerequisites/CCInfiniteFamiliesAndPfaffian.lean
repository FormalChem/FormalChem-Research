import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCResolventDegree

/-! Exterior coordinates, integer intersection polynomials, and minors for the CCD quadrics.
Indices in the finite certificates use lexicographic order on increasing subsets. -/

set_option autoImplicit false
open scoped BigOperators Matrix Polynomial
open Polynomial Matrix
namespace W4_CoupledCluster.CCInfiniteFamiliesAndPfaffian
open W4_CoupledCluster.CCResolventDegree

/- Closed coefficient tables use balanced lookup for reduction in the kernel. -/
local syntax "lookupTable%[" term,* "]" : term
local macro_rules
  | `(lookupTable%[$xs,*]) => do
    let xs := xs.getElems
    if xs.isEmpty then Lean.Macro.throwError "empty table"
    let rec select : Nat → Nat → Nat → Lean.MacroM (Lean.TSyntax `term)
      | 0, start, _ => return xs[start]!
      | fuel+1, start, count => do
        if count ≤ 1 then return xs[start]!
        let half := count/2
        let cut := Lean.quote (start+half)
        let lo ← select fuel start half
        let hi ← select fuel (start+half) (count-half)
        `(if i < $cut then $lo else $hi)
    let body ← select xs.size 0 xs.size
    `(fun (i : ℕ) => $body)

private def subsets : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (subsets k xs).map (x :: ·) ++ subsets (k + 1) xs

private def basis (n k : ℕ) := (subsets k (List.range n)).toArray
private def inversions (xs : List ℕ) : ℕ :=
  match xs with
  | [] => 0
  | x :: ys => ys.countP (· < x) + inversions ys
private def permSign (xs : List ℕ) : ℤ := (-1) ^ inversions xs
private def remaining (n : ℕ) (xs : List ℕ) := (List.range n).filter (fun i => !xs.contains i)

private theorem permSign_cons (x : ℕ) (l : List ℕ) :
    permSign (x::l) = (-1 : ℤ)^(l.countP (· < x)) * permSign l := by
  simp [permSign, inversions, pow_add]

private theorem permSign_swap (pre post : List ℕ) (a b : ℕ) (hn : a ≠ b) :
    permSign (pre ++ a :: b :: post) = -permSign (pre ++ b :: a :: post) := by
  induction pre with
  | nil =>
    rcases lt_or_gt_of_ne hn with h | h <;>
      simp [permSign_cons, h, h.not_gt, pow_succ] <;> ring
  | cons t pre ih =>
    simp only [List.cons_append, permSign_cons, List.countP_append, List.countP_cons]
    rw [ih]
    ring_nf

private theorem permSign_pair_swap (w : List ℕ) (a b c d : ℕ)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    permSign (w ++ [a,b,c,d]) = permSign (w ++ [c,d,a,b]) := by
  have h₁ := permSign_swap (w++[a]) [d] b c hbc
  have h₂ := permSign_swap w [b,d] a c hac
  have h₃ := permSign_swap (w++[c,a]) [] b d hbd
  have h₄ := permSign_swap (w++[c]) [b] a d had
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂ h₃ h₄
  omega

open Classical in
private noncomputable def wedgeEntry {R : Type*} [CommRing R] (x : Fin 90 → R) (a b : ℕ)
    (u v : List ℕ) : R :=
  if a = b ∨ ¬ List.Disjoint u v then 0 else
    let h := remaining 4 [a,b]
    let w := remaining 6 (u ++ v)
    let k := (basis 4 2).toList.idxOf h * 15 + (basis 6 2).toList.idxOf w
    (permSign (h ++ [a,b]) * permSign (w ++ u ++ v) : ℤ) • x (Fin.ofNat 90 k)

noncomputable def z511FiberMatrix {R : Type*} [CommRing R] (x : Fin 90 → R) : Matrix (Fin 60) (Fin 60) R :=
  .of fun i j => wedgeEntry x (i.val/15) (j.val/15)
    (basis 6 2)[i.val%15]! (basis 6 2)[j.val%15]!

private theorem pair_shape (i : ℕ) : ∃ u v : ℕ, (basis 6 2)[i%15]! = [u,v] := by
  have h : ∀ k : Fin 15, (basis 6 2)[k.val]! =
      [((basis 6 2)[k.val]!)[0]!, ((basis 6 2)[k.val]!)[1]!] := by decide +kernel
  exact ⟨_,_,h (Fin.ofNat 15 i)⟩

theorem z511FiberMatrix_skew_symmetric {R : Type*} [CommRing R] (x : Fin 90 → R) :
    (z511FiberMatrix x)ᵀ = -(z511FiberMatrix x) := by
  ext i j
  obtain ⟨a,b,hu⟩ := pair_shape i.val
  obtain ⟨c,d,hv⟩ := pair_shape j.val
  let A := i.val/15
  let B := j.val/15
  change wedgeEntry x B A (basis 6 2)[j.val%15]! (basis 6 2)[i.val%15]! =
    -wedgeEntry x A B (basis 6 2)[i.val%15]! (basis 6 2)[j.val%15]!
  rw [hu,hv]
  have hh : remaining 4 [B,A] = remaining 4 [A,B] := by
    simp [remaining, Bool.or_comm]
  have hp : remaining 6 ([c,d] ++ [a,b]) = remaining 6 ([a,b] ++ [c,d]) := by
    simp only [remaining, List.contains_append, Bool.or_comm (([c,d] : List ℕ).contains _)]
  by_cases he : A = B
  · simp [wedgeEntry, he]
  by_cases hd : List.Disjoint [a,b] [c,d]
  · have ne : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
      simpa [List.disjoint_left, and_assoc] using hd
    have H := permSign_swap (remaining 4 [A,B]) [] B A (Ne.symm he)
    have P := permSign_pair_swap (remaining 6 ([a,b] ++ [c,d])) c d a b
      ne.1.symm ne.2.2.1.symm ne.2.1.symm ne.2.2.2.symm
    change remaining 6 [c,d,a,b] = remaining 6 [a,b,c,d] at hp
    change permSign (remaining 6 [a,b,c,d] ++ [c,d,a,b]) =
      permSign (remaining 6 [a,b,c,d] ++ [a,b,c,d]) at P
    simp [wedgeEntry, he, Ne.symm he, hd, hd.symm, hh, hp, List.append_assoc, H, P]
  · have hd' : ¬ List.Disjoint [c,d] [a,b] := fun h => hd h.symm
    simp [wedgeEntry, hd, hd']

noncomputable def geomPoly (M : ℕ) : ℤ[X] :=
  ∑ b ∈ Finset.range (M + 1), (-1 : ℤ[X])^b * (1 + X)^(M - b)

theorem geomPoly_exact_division (M : ℕ) :
    (X + 2) * geomPoly M = (1 + X)^(M + 1) - (-1 : ℤ[X])^(M + 1) := by
  have h := (Commute.all (-1 : ℤ[X]) (1 + X)).mul_geom_sum₂ (M + 1)
  simp only [Nat.add_sub_cancel] at h
  unfold geomPoly
  linear_combination -h

noncomputable def c55Poly : ℤ[X] :=
  ∑ a ∈ Finset.range 56, ((a + 3).choose 3 : ℤ) • ((-X)^a * geomPoly (55-a))

private def sumUp {R : Type*} [AddMonoid R] (f : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => sumUp f n + f n

private theorem sumUp_eq {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i = sumUp f n := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih => rw [Finset.sum_range_succ, sumUp, ih]

private theorem geomCoeff (m k : ℕ) : (geomPoly m).coeff k =
    sumUp (fun b => (-1 : ℤ)^b * ((m-b).choose k : ℤ)) (m+1) := by
  simp only [geomPoly, finsetSum_coeff]
  rw [← sumUp_eq]
  apply Finset.sum_congr rfl
  intro b _
  rw [show (-1 : ℤ[X])^b = C ((-1 : ℤ)^b) by simp, coeff_C_mul, coeff_one_add_X_pow]

private theorem c55Coeff (k : ℕ) : c55Poly.coeff k =
    sumUp (fun a => ((a+3).choose 3 : ℤ) * ((-1 : ℤ)^a *
      (if a ≤ k then sumUp (fun b => (-1 : ℤ)^b * (((55-a-b).choose (k-a)) : ℤ)) (55-a+1)
       else 0))) 56 := by
  rw [c55Poly, finsetSum_coeff, ← sumUp_eq]
  apply Finset.sum_congr rfl
  intro a _
  rw [AddMonoidAlgebra.coeff_smul_apply, show (-X : ℤ[X])^a = C ((-1 : ℤ)^a) * X^a by
    rw [map_pow, ← mul_pow]; simp, mul_assoc, coeff_C_mul, coeff_X_pow_mul', geomCoeff]
  rfl

theorem z511_c55_pushforward_pfaffian_deg_24 : c55Poly.coeff 0 = 0 ∧ c55Poly.coeff 1 = 24 := by
  rw [c55Coeff, c55Coeff]
  decide +kernel

theorem z511_pfaffian_degree_product :
    (c55Poly.coeff 1 - 4 * c55Poly.coeff 0) * 2^15 = 786432 := by
  rw [z511_c55_pushforward_pfaffian_deg_24.1, z511_c55_pushforward_pfaffian_deg_24.2]
  norm_num

private theorem geomEval (m : ℕ) :
    (geomPoly m).eval 1 = (2^(m+1) - (-1 : ℤ)^(m+1)) / 3 := by
  have h := congrArg (Polynomial.eval (1 : ℤ)) (geomPoly_exact_division m)
  simp only [eval_mul, eval_add, eval_X, eval_ofNat, eval_pow, eval_one, eval_sub, eval_neg] at h
  norm_num at h
  omega

theorem z511_skew_kernel_total_degree : (2 : ℤ)^15 * c55Poly.eval 1 = 155468855397912084480 := by
  rw [c55Poly, eval_finsetSum]
  simp only [eval_intCast, eval_mul, eval_pow, eval_neg, eval_X,
    geomEval, zsmul_eq_mul]
  rw [sumUp_eq]
  decide +kernel

theorem z511_full_component_degree_and_delta71 :
    (155468855397912084480 : ℤ) - 5092002496512 = 155468850305909587968 ∧
    (2 : ℤ)^71 - 155468855397912084480 = 2205714386036910522368 ∧
    (2205714386036910522368 : ℤ) < 2^71 := by norm_num

noncomputable def c3Poly := geomPoly 3

theorem skew_toy_4x4_degree_checks :
    c3Poly.coeff 0 = 0 ∧ c3Poly.coeff 1 = 2 ∧ c3Poly.coeff 1 + c3Poly.coeff 2 = 4 ∧
    c3Poly.eval 1 = 5 := by
  simp only [c3Poly, geomCoeff, geomEval]
  decide +kernel

theorem skew_toy_cubic : c3Poly = X^3 + 2*X^2 + 2*X := by
  simp [c3Poly,geomPoly,Finset.sum_range_succ]
  ring

private theorem choose_bound (n A B : ℕ) (ha : A ≤ n-2) (hb : B ≤ n-3) :
    A*B*n.choose 2 ≤ 12*n.choose 4 := by
  have h₂ := Nat.choose_succ_right_eq n 2
  have h₃ := Nat.choose_succ_right_eq n 3
  have f := Nat.mul_le_mul_left (n.choose 2) ha
  have g := Nat.mul_le_mul_left (n.choose 3) hb
  nlinarith [Nat.mul_le_mul_right B f, Nat.mul_le_mul_right B h₂.le,
    Nat.mul_le_mul_right B h₂.ge]

theorem d4_v_ge_9_swept_hole_exceeds_ci {v : ℕ} (hv : 9 ≤ v) :
    6 * v.choose 2 - v.choose 4 < 3 + 3 * v.choose 2 ∧
    3 * v.choose 2 < v.choose 4 ∧ (6 * v.choose 2 < v.choose 4 ↔ 12 ≤ v) := by
  have p := Nat.choose_pos (show 2 ≤ v by omega)
  have h := choose_bound v 7 6 (by omega) (by omega)
  constructor
  · omega
  constructor
  · omega
  constructor
  · contrapose!
    intro h'
    interval_cases v <;> decide
  · intro h'
    have g := choose_bound v 10 9 (by omega) (by omega)
    omega

theorem z412_swept_v7_matches_ci_dim :
    7 + (126 - 35 : ℕ) = 168 - 70 ∧ 168 - 70 = (98 : ℕ) := by decide

theorem universal_syzygy_count_ge_five {d v : ℕ} (hd : 5 ≤ d) (hv : 6 ≤ v) :
    5 ≤ 5 * d.choose 5 * v.choose 6 := by
  have a := Nat.choose_pos hd
  have b := Nat.choose_pos hv
  nlinarith [Nat.mul_le_mul a b]

theorem infinite_quadrant_d5_v6_non_regularSeq (R : Type*) [CommRing R] [Nontrivial R]
    {d v : ℕ} (hd : 5 ≤ d) (hv : 6 ≤ v) (e : Fin (ccdQuads d v) ≃ QuadExc d v) :
    5 ≤ 5 * d.choose 5 * v.choose 6 ∧ ¬IsRegularSeq (fun i => ccdQuad R d v (e i)) :=
  ⟨universal_syzygy_count_ge_five hd hv, d_ge_5_ccd_not_regularSeq R hd hv e⟩

theorem d_ge_5_equation_count_exceeds_vars {d v : ℕ}
    (h : (d = 5 ∧ 8 ≤ v) ∨ (6 ≤ d ∧ 7 ≤ v)) :
    d.choose 2 * v.choose 2 < d.choose 4 * v.choose 4 := by
  rcases h with ⟨rfl,hv⟩ | ⟨hd,hv⟩
  · have p := Nat.choose_pos (show 2 ≤ v by omega)
    have a := choose_bound v 6 5 (by omega) (by omega)
    change 10 * _ < 5 * _
    omega
  · have a := choose_bound d 4 3 (by omega) (by omega)
    have b := choose_bound v 5 4 (by omega) (by omega)
    exact Nat.mul_lt_mul_of_le_of_lt (by omega) (by have := Nat.choose_pos (show 2 ≤ v by omega); omega)
      (Nat.choose_pos (show 4 ≤ d by omega))

noncomputable def z612HoleRow (R : Type*) [CommRing R] (c : Fin 6) (a : Fin 5) :=
  syzCoeffGen R 6 6 (Fin.succAboveOrderEmb c) a (RelEmbedding.refl _)

theorem z612_hole_rows_linear_syzygies (R : Type*) [CommRing R] (c : Fin 6) (a : Fin 5) :
    (∀ α, (z612HoleRow R c a α).IsHomogeneous 1) ∧
    ∑ α, z612HoleRow R c a α * ccdQuad R 6 6 α = 0 :=
  ⟨fun _ => syzCoeffGen_isHomogeneous_one .., d_ge_5_exterior_contraction_syzygy ..⟩

theorem det_ne_zero_of_zmod_right_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin n) (ZMod 10007))
    (h : (Int.castRingHom (ZMod 10007)).mapMatrix A * B = 1) :
    ((Int.castRingHom ℚ).mapMatrix A).det ≠ 0 := by
  rw [← RingHom.map_det]
  intro hz
  change (A.det : ℚ) = 0 at hz
  have hi : A.det = 0 := by exact_mod_cast hz
  have e := congrArg Matrix.det h
  rw [det_mul, ← RingHom.map_det, hi, map_zero, zero_mul, det_one] at e
  exact (by decide : (0 : ZMod 10007) ≠ 1) e

/- In K-theory the coefficient of t^k in (1+t)^8/(1+[O(1)]t) gives
the signed line-bundle multiplicities of the exterior powers of S. -/
private def lineCoeff (j : ℕ) (e : ℤ) (i : ℕ) : ℤ :=
  match e with
  | .ofNat m => (m.choose i : ℤ) * (j : ℤ)^i
  | .negSucc m => ((m+i).choose i : ℤ) * (-(j : ℤ))^i

private def convolution (f g : ℕ → ℤ) (i : ℕ) := sumUp (fun a => f a * g (i-a)) (i+1)

private def exteriorProduct (k : ℕ) (s : ℤ) : ℕ → ℕ → ℤ
  | 0 => fun i => if i = 0 then 1 else 0
  | j + 1 => convolution (exteriorProduct k s j)
      (lineCoeff (j+1) (s * (-1)^(j+1) * ((8 : ℕ).choose (k-(j+1)) : ℤ)))

private noncomputable def throughSeven (f : ℕ → ℤ) : ℤ[X] :=
  ∑ i ∈ Finset.range 8, C (f i) * X^i

private theorem coeff_throughSeven (f : ℕ → ℤ) (n : ℕ) :
    (throughSeven f).coeff n = if n < 8 then f n else 0 := by
  simp [throughSeven, coeff_X_pow, mul_ite]

private theorem coeff_conv (p q : ℤ[X]) (n : ℕ) :
    (p*q).coeff n = convolution p.coeff q.coeff n := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, convolution, sumUp_eq]

noncomputable def c_L2_S7 := throughSeven (exteriorProduct 2 1 2)
noncomputable def s_L2_S7 := throughSeven (exteriorProduct 2 (-1) 2)
noncomputable def c_L4_S7 := throughSeven (exteriorProduct 4 1 4)

/-- The fiber equations are quadrics. The i-th Chern coefficient contributes with
the fiber hyperplane factor 2^(35-i) in the top Chern class of the twisted bundle. -/
noncomputable def c35_L4_S7 := throughSeven (fun i => 2^(35-i) * exteriorProduct 4 1 4 i)

private def segreCoeffs : Array ℤ := #[1,6,16,24,22,12,4,0]
private def chernTwoCoeffs : Array ℤ := #[1,-6,20,-48,90,-132,132,0]
private def chernFourCoeffs : Array ℤ := #[1,-20,200,-1328,6560,-25616,82112,-221552]

private theorem exterior_values : ∀ i : Fin 8,
    exteriorProduct 2 1 2 i = chernTwoCoeffs[i.val]! ∧
    exteriorProduct 2 (-1) 2 i = segreCoeffs[i.val]! ∧
    exteriorProduct 4 1 4 i = chernFourCoeffs[i.val]! := by decide +kernel

private theorem coeff_full (i : ℕ) :
    s_L2_S7.coeff i = segreCoeffs[i]?.getD 0 ∧
    c_L2_S7.coeff i = chernTwoCoeffs[i]?.getD 0 ∧
    c_L4_S7.coeff i = chernFourCoeffs[i]?.getD 0 ∧
    c35_L4_S7.coeff i = 2^(35-i) * chernFourCoeffs[i]?.getD 0 := by
  simp only [s_L2_S7, c_L2_S7, c_L4_S7, c35_L4_S7, coeff_throughSeven]
  by_cases hi : i < 8
  · let t : Fin 8 := ⟨i,hi⟩
    have h := exterior_values t
    simpa [hi, t, segreCoeffs, chernTwoCoeffs, chernFourCoeffs] using
      And.intro h.2.1 (And.intro h.1 (And.intro h.2.2 (congrArg ((2:ℤ)^(35-i) * ·) h.2.2)))
  · simp [hi, segreCoeffs, chernTwoCoeffs, chernFourCoeffs]

theorem z412_chern_segre_coefficients (i : Fin 8) :
    c_L4_S7.coeff i = (#[1,-20,200,-1328,6560,-25616,82112,-221552] : Array ℤ)[i.val]! ∧
    s_L2_S7.coeff i = (#[1,6,16,24,22,12,4,0] : Array ℤ)[i.val]! := by
  rw [(coeff_full i).2.2.1,(coeff_full i).1]
  revert i
  decide +kernel

theorem z412_segre_inverse_mod_h8 : ∀ i : Fin 8,
    (c_L2_S7 * s_L2_S7).coeff i = (1 : ℤ[X]).coeff i := by
  simp only [coeff_conv, coeff_one, funext (fun i => (coeff_full i).1),
    funext (fun i => (coeff_full i).2.1)]
  decide +kernel

theorem z412_segre_inverse_remainder :
    (c_L2_S7 * s_L2_S7) %ₘ (X^8) = 1 := by
  have h : (X : ℤ[X])^8 ∣ c_L2_S7*s_L2_S7 - 1 :=
    X_pow_dvd_iff.mpr fun j hj => by rw [coeff_sub, sub_eq_zero]; exact z412_segre_inverse_mod_h8 ⟨j,hj⟩
  rw [modByMonic_eq_of_dvd_sub (monic_X_pow 8) h, modByMonic_eq_self_iff (monic_X_pow 8)]
  simp

private def powCoeff (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => fun i => if i = 0 then 1 else 0
  | e+1 => convolution (powCoeff f e) f

private theorem coeff_power (p : ℤ[X]) (e : ℕ) : (p^e).coeff = powCoeff p.coeff e := by
  induction e with
  | zero => funext i; simp [powCoeff, coeff_one]
  | succ e ih => funext i; rw [pow_succ, coeff_conv, ih, powCoeff]

theorem z412_schubert_deg_Z_V7 :
    (s_L2_S7^6 * c35_L4_S7).coeff 7 = 22064556964577280 ∧
    (s_L2_S7^6 * c_L4_S7).coeff 7 = 1824 ∧
    (2 : ℤ)^70 - 22064556964577280 = 1180569556160446726144 ∧
    (22064556964577280 : ℤ) < 2^70 := by
  simp only [coeff_conv, coeff_power, funext (fun i => (coeff_full i).1),
    funext (fun i => (coeff_full i).2.2.1), funext (fun i => (coeff_full i).2.2.2)]
  decide +kernel

/- A row of the proposed modular inverse is encoded in base 2^40. Dot products
in a 70-column minor are below 70·10007², so summing packed rows introduces no carries. -/
private def radix : ℕ := 1099511627776
private def digit (x j : ℕ) := (x >>> (40*j)) % radix

private theorem digit_eq (x j : ℕ) : digit x j = x / radix^j % radix := by
  rw [digit, Nat.shiftRight_eq_div_pow, pow_mul]; rfl

private def digitBase (r x j : ℕ) := x / r^j % r

private theorem sum_digit {n : ℕ} (radix : ℕ) (hr : 0 < radix) (u v : Fin n → ℕ) (j : ℕ)
    (bound : ∀ s ≤ j, ∑ k, u k * digitBase radix (v k) s < radix) :
    digitBase radix (∑ k, u k * v k) j = ∑ k, u k * digitBase radix (v k) j := by
  have splitSum (s : ℕ) : (∑ k, u k * (v k / radix^s)) =
      (∑ k, u k * digitBase radix (v k) s) + radix * ∑ k, u k * (v k / radix^(s+1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    simp only [digitBase]
    have h := Nat.mod_add_div (v k / radix^s) radix
    nlinarith [congrArg (u k * ·) h]
  have divSum (s : ℕ) (hs : s ≤ j) : (∑ k, u k * v k) / radix^s =
      ∑ k, u k * (v k / radix^s) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ih (by omega), splitSum,
        Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt (bound s (by omega)),
        Nat.zero_add]
      simp only [pow_succ]
  unfold digitBase
  rw [divSum j le_rfl, splitSum j, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bound j le_rfl)]
  rfl

private theorem packed_digit {n : ℕ} (u v : Fin n → ℕ) (j : ℕ)
    (bound : ∀ s ≤ j, ∑ k, u k * digit (v k) s < radix) :
    digit (∑ k, u k * v k) j = ∑ k, u k * digit (v k) j := by
  simp only [digit_eq] at bound ⊢
  exact sum_digit radix (by decide) u v j bound

private def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allBelow p n && p n

private theorem allBelow_iff {p : ℕ → Bool} {n : ℕ} :
    allBelow p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h,g⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
      · exact h _ h'
      · exact g
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

private def residue (a : ℤ) := (a % 10007).toNat

private theorem cast_residue (a : ℤ) : (residue a : ZMod 10007) = a := by
  have h : (0 : ℤ) ≤ a % 10007 := Int.emod_nonneg _ (by decide)
  rw [residue, ← Int.cast_natCast, Int.toNat_of_nonneg h]
  exact ZMod.intCast_mod a 10007

/-- Each 40-bit field retains fourteen bits for inverse entries and twenty-four
for the integral quotient of a product coefficient by 10007. -/
private def inverseMask : ℕ := 0x3fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff
private def quotientMask : ℕ := 0xffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff
private def diagonalWord (i : ℕ) := 1 <<< (40*i)
private def quotientWord (i p : ℕ) := (p-diagonalWord i)/10007

private theorem mask_digit {x m : ℕ} (h : x &&& m = x) (j : ℕ) : digit x j ≤ digit m j := by
  have e : digit (x &&& m) j = digit x j &&& digit m j := by
    simp only [digit, Nat.shiftRight_and_distrib]
    exact Nat.and_mod_two_pow (n := 40)
  rw [h] at e
  exact e.trans_le Nat.and_le_right

private theorem mask_values : ∀ j : Fin 70, digit inverseMask j = 16383 ∧
    digit quotientMask j = 16777215 := by decide +kernel

private theorem diagonal_digit (i j : ℕ) :
    digit (diagonalWord i) j = if i=j then 1 else 0 := by
  rw [digit_eq, diagonalWord, Nat.shiftLeft_eq, one_mul, pow_mul]
  change radix^i / radix^j % radix = _
  rcases lt_trichotomy i j with h|rfl|h
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]
    simp [h.ne]
  · simp [radix]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    rw [hk,show j+1+k = j+(k+1) by omega,pow_add,Nat.mul_div_cancel_left _ (pow_pos (by decide : 0 < radix) j),
      pow_succ,Nat.mul_mod_left]
    simp

private def rowTerm (a : ℤ) (b : ℕ) := if a = 0 then 0 else residue a * b
private theorem rowTerm_eq (a : ℤ) (b : ℕ) : rowTerm a b = residue a * b := by
  by_cases h : a=0 <;> simp [rowTerm,h,residue]

private def packedOK (n : ℕ) (entry : ℕ → ℕ → ℤ) (b products : ℕ → ℕ) :=
  allBelow (fun i =>
    let q := quotientWord i (products i)
    (sumUp (fun k => rowTerm (entry i k) (b k)) n == products i) &&
    ((b i &&& inverseMask == b i) && ((q &&& quotientMask == q) &&
    (diagonalWord i + 10007*q == products i)))) n

private theorem packed_right_inverse {n : ℕ} (hn : n ≤ 70)
    {entry : ℕ → ℕ → ℤ} {b products : ℕ → ℕ} (h : packedOK n entry b products = true) :
    (Int.castRingHom (ZMod 10007)).mapMatrix
      (Matrix.of (fun i j : Fin n => entry i j)) *
      (Matrix.of (fun i j : Fin n => (digit (b i.val) j : ZMod 10007))) = 1 := by
  have H := allBelow_iff.mp h
  have row (i : Fin n) := Bool.and_eq_true_iff.mp (H i i.isLt)
  have masks (i : Fin n) := Bool.and_eq_true_iff.mp (row i).2
  have quot (i : Fin n) := Bool.and_eq_true_iff.mp (masks i).2
  ext i j
  let u (k : Fin n) := residue (entry i k)
  let v (k : Fin n) := (b k.val)
  have bound (s : ℕ) (hs : s ≤ j) : ∑ k, u k * digit (v k) s < radix := by
    have hs' : s < n := lt_of_le_of_lt hs j.isLt
    calc
      _ ≤ ∑ _ : Fin n, 10007 * 16383 := by
        apply Finset.sum_le_sum
        intro k _
        apply Nat.mul_le_mul
        · dsimp [u, residue]; have := Int.emod_lt_of_pos (entry i k) (by decide : (0:ℤ)<10007); omega
        · exact (mask_digit (beq_iff_eq.mp (masks k).1) s).trans_eq (mask_values ⟨s,hs'.trans_le hn⟩).1
      _ < radix := by simp [radix]; omega
  have r : ∑ k, u k * v k = (products i.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => residue (entry i k) * (b k)), sumUp_eq]
    simpa only [rowTerm_eq] using (beq_iff_eq.mp (row i).1)
  have hj := (packed_digit u v j bound).symm
  rw [r] at hj
  let q := quotientWord i (products i)
  have qbound (s : ℕ) (hs : s ≤ j) : digit q s ≤ 16777215 :=
    (mask_digit (beq_iff_eq.mp (quot i).1) s).trans_eq (mask_values ⟨s,(hs.trans_lt j.isLt).trans_le hn⟩).2
  have pd := packed_digit (![1,10007] : Fin 2 → ℕ) ![diagonalWord i,q] j (fun s hs => by
    simp only [Fin.sum_univ_succ, Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.sum_univ_zero,add_zero,one_mul,diagonal_digit]
    have hb := qbound s hs
    split <;> unfold radix <;> omega)
  simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.sum_univ_zero,
    add_zero,one_mul,diagonal_digit] at pd
  have prod : diagonalWord i + 10007*q = products i := beq_iff_eq.mp (quot i).2
  have val : digit (products i.val) j % 10007 = (if i.val = j.val then 1 else 0) := by
    rw [← prod,pd,Nat.add_mul_mod_self_left]; split <;> decide
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ k : Fin n, (entry i k : ZMod 10007) * (digit (b k.val) j : ZMod 10007)) = _
  simp_rw [← cast_residue (entry i _), ← Nat.cast_mul]
  rw [← Nat.cast_sum, hj, ← ZMod.natCast_mod, val]
  split <;> simp_all [Fin.ext_iff]

private theorem rank_lower_of_packed {K : Type*} [Field K] [CharZero K] {m w n : ℕ} (A : Matrix (Fin m) (Fin w) ℤ)
    (r : Fin n → Fin m) (c : Fin n → Fin w) (entry : ℕ → ℕ → ℤ)
    (he : ∀ i j : Fin n, entry i j = A (r i) (c j)) (hn : n ≤ 70)
    (b p : ℕ → ℕ) (h : packedOK n entry b p = true) :
    n ≤ (A.map (Int.castRingHom K)).rank := by
  have hd := det_ne_zero_of_zmod_right_inv _ _ (packed_right_inverse hn h)
  let M := Matrix.of (fun i j : Fin n => entry i j)
  have hi : M.det ≠ 0 := by
    rw [← RingHom.map_det] at hd
    exact fun e => hd (by change (Int.castRingHom ℚ) M.det = 0; rw [e,map_zero])
  have hk : ((Int.castRingHom K).mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]; change (M.det : K) ≠ 0; exact_mod_cast hi
  have hM : (A.map (Int.castRingHom K)).submatrix r c =
      (Int.castRingHom K).mapMatrix (Matrix.of (fun i j : Fin n => entry i j)) := by
    ext i j; change (A (r i) (c j) : K) = (entry i j : K); rw [he]
  have hR := Matrix.rank_submatrix_le (A.map (Int.castRingHom K)) r c
  rw [hM, Matrix.rank_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr hk),
    Fintype.card_fin] at hR
  exact hR

private def basis8_2 : Array (List ℕ) := #[[0, 1],[0, 2],[0, 3],[0, 4],[0, 5],[0, 6],[0, 7],[1, 2],[1, 3],[1, 4],[1, 5],[1, 6],[1, 7],[2, 3],[2, 4],[2, 5],[2, 6],[2, 7],[3, 4],[3, 5],[3, 6],[3, 7],[4, 5],[4, 6],[4, 7],[5, 6],[5, 7],[6, 7]]
private theorem basis8_2_eq : basis 8 2 = basis8_2 := by decide +kernel
private def basis8_4 : Array (List ℕ) := #[[0, 1, 2, 3],[0, 1, 2, 4],[0, 1, 2, 5],[0, 1, 2, 6],[0, 1, 2, 7],[0, 1, 3, 4],[0, 1, 3, 5],[0, 1, 3, 6],[0, 1, 3, 7],[0, 1, 4, 5],[0, 1, 4, 6],[0, 1, 4, 7],[0, 1, 5, 6],[0, 1, 5, 7],[0, 1, 6, 7],[0, 2, 3, 4],[0, 2, 3, 5],[0, 2, 3, 6],[0, 2, 3, 7],[0, 2, 4, 5],[0, 2, 4, 6],[0, 2, 4, 7],[0, 2, 5, 6],[0, 2, 5, 7],[0, 2, 6, 7],[0, 3, 4, 5],[0, 3, 4, 6],[0, 3, 4, 7],[0, 3, 5, 6],[0, 3, 5, 7],[0, 3, 6, 7],[0, 4, 5, 6],[0, 4, 5, 7],[0, 4, 6, 7],[0, 5, 6, 7],[1, 2, 3, 4],[1, 2, 3, 5],[1, 2, 3, 6],[1, 2, 3, 7],[1, 2, 4, 5],[1, 2, 4, 6],[1, 2, 4, 7],[1, 2, 5, 6],[1, 2, 5, 7],[1, 2, 6, 7],[1, 3, 4, 5],[1, 3, 4, 6],[1, 3, 4, 7],[1, 3, 5, 6],[1, 3, 5, 7],[1, 3, 6, 7],[1, 4, 5, 6],[1, 4, 5, 7],[1, 4, 6, 7],[1, 5, 6, 7],[2, 3, 4, 5],[2, 3, 4, 6],[2, 3, 4, 7],[2, 3, 5, 6],[2, 3, 5, 7],[2, 3, 6, 7],[2, 4, 5, 6],[2, 4, 5, 7],[2, 4, 6, 7],[2, 5, 6, 7],[3, 4, 5, 6],[3, 4, 5, 7],[3, 4, 6, 7],[3, 5, 6, 7],[4, 5, 6, 7]]
private theorem basis8_4_eq : basis 8 4 = basis8_4 := by decide +kernel
private def basis8_6 : Array (List ℕ) := #[[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4, 6],[0, 1, 2, 3, 4, 7],[0, 1, 2, 3, 5, 6],[0, 1, 2, 3, 5, 7],[0, 1, 2, 3, 6, 7],[0, 1, 2, 4, 5, 6],[0, 1, 2, 4, 5, 7],[0, 1, 2, 4, 6, 7],[0, 1, 2, 5, 6, 7],[0, 1, 3, 4, 5, 6],[0, 1, 3, 4, 5, 7],[0, 1, 3, 4, 6, 7],[0, 1, 3, 5, 6, 7],[0, 1, 4, 5, 6, 7],[0, 2, 3, 4, 5, 6],[0, 2, 3, 4, 5, 7],[0, 2, 3, 4, 6, 7],[0, 2, 3, 5, 6, 7],[0, 2, 4, 5, 6, 7],[0, 3, 4, 5, 6, 7],[1, 2, 3, 4, 5, 6],[1, 2, 3, 4, 5, 7],[1, 2, 3, 4, 6, 7],[1, 2, 3, 5, 6, 7],[1, 2, 4, 5, 6, 7],[1, 3, 4, 5, 6, 7],[2, 3, 4, 5, 6, 7]]
private theorem basis8_6_eq : basis 8 6 = basis8_6 := by decide +kernel

private def particleSlot (k : ℕ) (row pair : List ℕ) : ℤ :=
  if pair.all row.contains then
    let rest := row.filter (fun k => !pair.contains k)
    permSign (rest ++ pair) * (((basis 8 k).toList.idxOf rest : ℤ) + 1)
  else 0

private def slotValue {R : Type*} [AddGroup R] (a : ℕ → R) (s : ℤ) : R :=
  if s = 0 then 0 else if 0 < s then a (s.natAbs-1) else -a (s.natAbs-1)
private def slot412Bits : ℕ :=
  0xcc4d7607871c71c71c71c71c71c71c71c71c71c71cc07c9c71cd81e1c71c71c71c71c71c71c71c71c71cbdc707c9cd0373871c71c71c71c71c71c71c71c71c72f708732cdc0f771c71c71c71c71c71c71c71c71c71cbdc23173313671c71c71c71c71c71c71c71c71cb0bb9c71c71c71cd81e1c71c71c71c71c71c71c71cadc70bb9c71c71cd0373871c71c71c71c71c71c71c72b70c72e71c71ccdc0f771c71c71c71c71c71c71c71cadc32d71c71c73313671c71c71c71c71c71c71ca9c71c71c2ee71cc4671ce1c71c71c71c71c71c71c72a71c71c31cb9cc1c19cddc71c71c71c71c71c71c71ca9c71c70cb5c7301dcd9c71c71c71c71c71c71c71c72a71c35c72ebdc706d5c71c71c71c71c71c71c71c71ca9c70d72d72f707d1c71c71c71c71c71c71c71c71c72a71c36c71cbc8cdc71c71c71c71c71c71c9d0a5c71c71c71c71c71c73607871c71c71c71c71c99c710a5c71c71c71c71c7340dce1c71c71c71c71c72671172971c71c71c71c733703ddc71c71c71c71c71c99c46871c71c71c71c71ccc4d9c71c71c71c71c95c71c71c42971c71c71c73119c73871c71c71c71c72571c71c45ca5c71c71c73070673771c71c71c71c71c95c71c711a1c71c71c71cc0773671c71c71c71c71c72571c49c72971c71c72f71c1b571c71c71c71c71c71c95c71272871c71c71cbdc1f471c71c71c71c71c71c72571c4a771c71c71c72f23371c71c71c71c91c71c71c71c71c42971c72d29c71ce1c71c71c71c72471c71c71c71c45ca5c72c70a71cddc71c71c71c71c91c71c71c71c711a1c71cb0b71cd9c71c71c71c71c72471c71c71c49c72972b71c29cd5c71c71c71c71c71c91c71c71c71272871cadc2dcd1c71c71c71c71c71c72471c71c71c4a771c72b31ccdc71c71c71c71c71c71c91c71c4dc71ca6a71c70ac9c71c71c71c71c71c71c72471c71371ca1ca9c70bc5c71c71c71c71c71c71c71c91c71c4dc9dc72a70cc1c71c71c71c71c71c71c71c72471c71399c71ca8dbdc71c71c71c8568dc71c71c71c71c71c71c71c71c73607871c71c81c7168dc71c71c71c71c71c71c71c7340dce1c71c72071772371c71c71c71c71c71c71c733703ddc71c71c81c5e271c71c71c71c71c71c71c71ccc4d9c71c7dc71c71c5a371c71c71c71c71c71c73119c73871c71f71c71c5dc8dc71c71c71c71c71c73070673771c71c7dc71c71789c71c71c71c71c71c71cc0773671c71c71f71c61c72371c71c71c71c71c72f71c1b571c71c71c7dc71872271c71c71c71c71c71cbdc1f471c71c71c71f71c62171c71c71c71c71c71c72f23371c79c71c71c71c71c5a371c71c71c71c72d29c71ce1c71e71c71c71c71c5dc8dc71c71c71c72c70a71cddc71c79c71c71c71c71789c71c71c71c71cb0b71cd9c71c71e71c71c71c61c72371c71c71c72b71c29cd5c71c71c79c71c71c71872271c71c71c71cadc2dcd1c71c71c71e71c71c71c62171c71c71c71c72b31ccdc71c71c71c79c71c65c71c8dc71c71c72a71c70ac9c71c71c71c71e71c71971c89c71c71c71ca9c70bc5c71c71c71c71c79c71c65c85c71c71c71c72a70cc1c71c71c71c71c71e71c71981c71c71c71c71ca8dbdc75c71c71c71c71c71c71c7168dc71c7283dc71c73871d71c71c71c71c71c71c71772371c72770f71c73771c75c71c71c71c71c71c71c5e271c71c9d071c73671c71d71c71c71c71c71c71871c8dc72671c3dc73571c71c75c71c71c71c71c71c61c89c71c99c41c73471c71c71d71c71c71c71c71c71885c71c72645c73371c71c71c75c71c71c71c71971c72372571c70f73271c71c71c71d71c71c71c71c65c72271c95c71073171c71c71c71c75c71c71c71c71972171c72571173071c71c71c71c71d71c71c71c71c66071c71c95272f71c71c71c71c71c75c71c71a71c71c8e471c71c3ee71c71c71c71c71c71d71c71c69c71c89c91c71c42d71c71c71c71c71c71c75c71c71a71c85c72471c46c71c71c71c71c71c71c71d71c71c69c81c71c91c4ab71c71c71c71c71c71c71c75c71c71a7dc71c7244ea
private def slot412 (i j : ℕ) : ℤ := (((slot412Bits >>> (6*(28*i+j))) % 64 : ℕ) : ℤ) - 28

theorem z412_wedge_coordinates : ∀ i : Fin 70, ∀ j : Fin 28,
    slot412 i j = particleSlot 2 (basis 8 4)[i.val]! (basis 8 2)[j.val]! := by
  have h : allBelow (fun i => allBelow (fun j => slot412 i j ==
      particleSlot 2 (basis 8 4)[i]! (basis 8 2)[j]!) 28) 70 = true := by
    simp only [particleSlot,basis8_2_eq,basis8_4_eq]
    decide +kernel
  exact fun i j => beq_iff_eq.mp (allBelow_iff.mp (allBelow_iff.mp h i i.isLt) j j.isLt)

private def jac412Entry {R : Type*} [AddGroup R] (x : ℕ → R) (i j : ℕ) : R :=
  slotValue (fun k => x (((j / 28 + 3) % 6) * 28 + k)) (slot412 i (j % 28))

def z412Jacobian {R : Type*} [AddGroup R] (x : ℕ → R) : Matrix (Fin 70) (Fin 168) R :=
  .of fun i j => jac412Entry x i j

private def quadSlotBits : ℕ :=
  0xdeb38bdb7acd693de2f5a4b58b5672cded49cb7acc60fde2f183b58b45eecded07bb75a460dd56717b7349c1edc5651736f4941cdb4e4f7377acb16ade2ec5a758b3149cdecb52775a3168d566c523349ad48c564c4a2f492d28b4e4a4a37183167d45ec51f307ad47c45cc49ef072d27b3dca49eb16b107a41ab41e6f6a907939a941f7ac98a4de2e628f58b1883cdec520f75a18a2d566620b3499482c564618af491462b4e4418b71818a1d45e62073079481c45c6186f071461b3dc4186b169841a41a51066f69041939a31076c598a0d31462032b51480c3126182eb49460b2924182ac41840a2d051026a41040925031022c3982082ce5081ea39020724e3081a838820
private def quadSlot (i j : ℕ) : ℕ := (quadSlotBits >>> (5*(6*i+j))) % 32

/-- The U coordinates are in the first 84 slots and the V coordinates in the next 84.
Each coefficient is the sum of the three products of two exterior two-forms. -/
def z412Quadrics {R : Type*} [CommRing R] (x : ℕ → R) (i : Fin 70) : R :=
  sumUp (fun h => sumUp (fun u =>
    let term := x (28*h + quadSlot i u) * x (28*(h+3) + quadSlot i (5-u))
    if u = 1 ∨ u = 4 then -term else term) 6) 3

private def unfold412Entry (x : ℕ → ℤ) (i j : ℕ) : ℤ :=
  let h := j / 8
  let q := j % 8
  if i = q then 0 else
    let u := min i q
    let k := u*(15-u)/2 + max i q - u - 1
    if i < q then x (h * 28 + k) else -x (h * 28 + k)

def z412ParticleUnfolding (x : ℕ → ℤ) : Matrix (Fin 8) (Fin 48) ℤ :=
  .of fun i j => unfold412Entry x i j
private def full412Data : ℕ :=
  0x849a428600000008000000200000008000000224d214280000002000000080000002000000080000002000000071b48b1664188637f7939f9f348c5a90b417ae1d1b24270cfaee5166f4347ea5426e1709d418692f2b5eb516cf92774169dfd28ec819dfa05fc310cf80000011fffffff7d3eb1922000818873493ee1a2052e7af06b2a2d5055986912fa1cdb731580fa7549d6a5c2183bc24d9c145a1c74febe062984f8194d552862fc8cd0902eb101a7184997c1616d24ed3c8d7ffe3cee0f7deae8d6922b5f9153c47c85c24244d4c1b60e522f5e1030477ea1ccf9bedf1158cfb4b421c19d3171b4259e12e0edf9d9a0789e12940e79ad81b1b6c5c3f8f9736698ec160e7b156c6de098451844badfa35d0aa19548c896413093c8a703a1dfa3ea8b76c2b03e00864b385d5f5a60025052827fc1c9efdcd0c8000000600000018000000200000007ffffffe00000008000000200000007ffffffe000000080000002000000080000002000000180000002000000180000001fffffff7ffffffe000000180000002000000080000002000000080000002000000080000002000000080000006000000080000002000000180000001fffffff7ffffffe00000007ffffffdfffffff8000000200000017ffffffe000000180000002000000080000006000000080000002000000080000002000000080000006000000080000002000000080000002000000080000002000000180000002000000080000002000000080000002000000080000001fffffff80000001fffffff8000000200000007ffffffe000000180000006000000080000001fffffff800000020000001800000020000000800000060000000800000020000001
def full412 (i : ℕ) : ℤ :=
  (((full412Data >>> (30*(i%168))) % 1073741824 : ℕ) : ℤ) - 536870912
private def full412JacRows (i : ℕ) : ℕ :=
  if i < 70 then (lookupTable%[
  0, 1, 2, 3, 4, 5, 15, 7, 8, 9, 10, 16, 35, 13, 14, 6, 17, 36, 18, 19, 21, 37, 22, 25, 38, 39, 45, 55, 28,
  29, 30, 31, 32, 33, 40, 12, 11, 20, 24, 41, 42, 23, 34, 43, 44, 26, 46, 47, 48, 49, 50, 56, 57, 58, 54, 27,
  51, 52, 53, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69]) i else 0
private def full412JacCols (i : ℕ) : ℕ :=
  if i < 70 then (lookupTable%[
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28,
  29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56, 57,
  58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71]) i else 0
private def full412JacB : ℕ → ℕ :=
  lookupTable%[
  0x1232000000042f0000000a2b0000001730000000067800000011990000001303000000019500000005570000000eeb00000012d40000000b59000000149b00000003500000001c050000000f4d000000043a00000024160000000e77000000104c0000000d010000000fe900000005430000000fc00000000cba00000006cf00000023a60000000e300000000b530000000b050000000d1600000001ce0000001f3c0000000c430000000d4d000000046b000000191200000026cf00000013150000001e260000001d3600000025f4000000018e00000025ca00000019620000000ef900000004f20000001699000000059b00000005c20000001b3d000000049a00000001800000000ff80000000608000000243d0000000c330000000a960000000e5200000020a2000000052e000000249400000010980000002292000000226f000000118c000000268000000023dc000000119f0000000c46,
  0x18d000000133200000006c9000000203900000015cd00000022f900000023c000000026ad00000022cc00000020ff0000000bec00000024850000000ac60000000299000000051b00000009f3000000030e0000000e4000000020360000001f720000000d48000000051a00000003e900000022bc00000020c50000001b5800000000b60000001e390000001c0f000000196b0000000e5400000022dc00000001cc00000019230000001c79000000108f000000095e00000012b5000000188a000000003f0000001ae3000000187100000008fc000000028f0000002671000000058a0000000ecd00000024e60000000db50000000ac10000000f620000001dd2000000024e0000001544000000134500000015a0000000139d000000187400000016d30000001f8f0000000f5c0000001b4700000005c000000004500000000ebf00000005d7000000148e00000016910000001b330000001787,
  0x13060000000a40000000118f0000000f2600000014b5000000158b00000018b500000010580000000ad600000003000000000b8c000000261c00000003f100000006b00000000c2f000000249d0000000d8b000000174a000000264c0000000b4000000021a300000019b500000004b800000001ac00000013b3000000261800000011050000000a5f00000025ed0000000d7c000000175b000000061d000000236700000012eb0000001ed60000001b35000000069300000007d900000021e000000016db000000156a00000000a20000001eae000000025800000018d30000000a5800000021cb0000000d0800000025840000000bec000000219e00000007cd000000150100000007970000001cee000000241d00000011420000001d9d000000193b00000006d000000023610000001fbb00000015fb0000000e7b00000000cb0000001db200000022a00000000ea70000001614000000224a,
  0x22bb000000230600000000c90000001dcb00000017bc000000158200000019400000000bc600000014d30000000bea000000030b000000188c00000003d700000026c10000001ddf0000001af700000004c700000014e4000000055a00000018930000000a350000001066000000085200000022d800000000f0000000242b0000001fa0000000008b0000001cd100000009d4000000179000000006b700000021c400000012aa0000000ce300000000fb0000000cdb00000013d30000000824000000108d0000000e4400000020840000001108000000088400000004e500000017d900000004a100000022940000001b520000001594000000045300000000c300000009d500000007c800000012f7000000158e00000009dd0000000e5b00000018760000001830000000081200000018400000000c70000000220c0000001ffb000000219d00000001060000000bb60000001a2100000012bd,
  0x1316000000074a0000001b6c000000185100000013af00000008430000000aca0000001e950000001708000000109000000007f2000000118800000005e1000000265900000018e10000002011000000159c0000001ab90000000dcf000000129400000012df0000001dc80000001f340000001c170000000a290000000e610000001f5c000000243e000000182d0000001d9400000021a50000001c330000002657000000141300000020b700000015a300000009bd000000261c000000078c00000015f7000000185a0000001a79000000062e00000011e400000025150000001f3900000026260000001dfa00000015b600000024530000001fac00000018cb000000199a0000001b8000000026e50000002626000000045600000002680000000a2b00000011d100000025bd000000232d000000015e0000001fed0000000711000000127300000023360000002337000000060c0000000703,
  0x26910000001651000000254d0000000eba000000172d0000000ad10000001b690000001e7d0000001e120000001f080000001bd6000000215c00000007eb0000000a42000000192500000024e60000000a4e000000078200000003aa000000083000000016e600000016ac0000000f83000000009d000000154200000011b100000018bd0000001d530000000999000000137a00000018100000000e50000000193100000014880000001604000000097c000000256c00000021b40000000f6e0000000d15000000208a0000000af7000000181d00000009d30000000b0e00000006a3000000068200000022b00000001fc00000000428000000168c0000001c9f000000111800000014ef0000000fce0000000d9d0000000ca30000001da800000015140000001e2b00000004ea00000018aa000000030f00000008060000001b010000001cbe00000014a00000000f1c00000024de000000148f,
  0x1e600000024360000001edf0000001fa700000024dc00000003f3000000054400000008250000001bd3000000077e00000009c50000001f2000000002a60000000f780000000e690000000eda0000001cbe0000000e3a0000000f570000000d16000000039c0000000c4c00000014ef000000179a00000001d5000000015900000006d3000000042200000004ba00000004060000000ed300000005b90000000f6d00000007ca0000000bfa0000000fab000000254d00000018d900000010c2000000226b00000020850000000621000000089400000007e2000000089400000015fd0000001d1d0000000ca1000000009a00000014d60000001ba7000000200b0000001e0600000015960000000da10000000de0000000223e0000000c770000001b4e000000204b000000034a00000020a60000000dbc0000001a6a00000000fa000000153b00000001c100000007e30000000a490000001478,
  0x3700000012cb00000010d50000000ad70000000da500000024610000000e7700000020650000000a8a000000093d00000009ab000000147a00000021aa00000026d300000008bb0000001ada00000008f20000000fe2000000207d0000000d660000001d22000000267b000000158d0000000d9d00000025200000000079000000134700000024b300000008330000000c96000000081900000019570000001f870000001b4e0000000f8200000008ce000000125c0000001bd90000001a5100000025ef00000020fa00000002af000000025700000023d20000000d5d0000001dc400000001770000001dc9000000229b00000023af00000000eb00000022bb0000000aff000000187a0000000bb900000017b9000000141f00000014d500000004e800000000690000001e880000000d4a00000006940000000da60000001c4a0000000b9b00000020ad0000002581000000201d0000000a65,
  0x725000000095b00000015780000000fb30000000c240000001bb700000019a900000000340000001a2b00000003f200000009cc00000014440000000822000000071a00000010610000001078000000258b0000000a370000001af5000000209000000023580000002279000000022500000010c90000000c7c000000137e000000251500000019bc000000129800000012450000000c4e00000023320000001c2c000000101c0000000e860000001ed80000000a7a0000001811000000091700000020b0000000167200000021c2000000255500000002f70000000110000000149500000000090000001517000000261b00000002740000000136000000170200000001520000001e5000000008a40000000be80000001c88000000139b00000017ef0000000fd6000000165000000021cb000000129300000020470000001c26000000227e000000005f0000000bb50000000a0e00000006ff,
  0x1b4e0000000c6100000019550000001edb0000001fb9000000082f00000017d10000001772000000076b0000001e8b0000000982000000059b00000007ca0000000f890000000ac80000000a5900000024c1000000206400000021230000001c800000000bc90000001cdf00000013560000001111000000093c00000021e800000013d00000000b6c000000013f0000001d540000001a960000000a67000000182100000013480000001fd90000000d570000001b7e0000001f5100000022a20000001d18000000265900000005e900000013950000001e7e00000008ac00000023ba00000010e8000000171500000024b500000006bb0000001692000000222000000019b5000000033c000000055300000001b2000000227d00000025ff00000023b900000014670000002568000000086a00000012a50000000d430000001ed50000001f3a000000180400000004ba0000000fa70000001d8c,
  0x199a0000001e3f00000001b100000002f200000003260000000a7d00000002930000000db2000000032a0000000dff000000006e00000023dc0000000f2a00000006f400000019870000001ab9000000001a0000000d4b000000184800000021bc000000155a0000001780000000264a0000001dac00000022c100000001af00000026fb000000141e000000174e0000000bdf0000000d7800000019b00000002149000000191e0000000ee70000001eda00000002f200000008440000001ebc00000020010000001daa00000006e100000007520000000a300000000f2d0000000003000000022f00000025ab00000024730000000e52000000221700000013b20000001d760000000e9a00000012a20000000a4e0000001bee0000001b9b00000015f300000008fd00000022b60000001f25000000197a000000258d0000001fe60000000fea0000001a1000000007fa00000008ed0000000610,
  0x24bb000000101500000004800000001abf00000001d000000015a20000000887000000096200000006e700000008c50000001ed6000000117700000005c5000000149800000015ee0000000e420000001ba30000001ca80000001c33000000138a00000017200000001c890000001e7e000000136000000000300000001f760000000aec00000019ef00000020800000001230000000236c00000002f000000026f600000022b0000000192200000013620000000a73000000091f00000024520000000e92000000209a000000095a0000001b5d00000021dc0000001ad100000017280000000ca500000000630000001d620000001be80000001f2d00000023890000001c39000000149d000000213f00000001fd00000013980000000f150000000e920000001df200000014fb000000172500000000ce0000001dad000000217200000004b800000006670000000c5900000007150000001aa6,
  0x3f5000000098900000010a10000000143000000244e000000035c000000152f000000225100000022090000000d3200000000420000000c45000000105d000000043e00000015d80000000ca20000002187000000037000000000f70000000bb400000009aa00000021db000000144f00000021fe000000170e00000018a200000021f200000016ff0000000ae400000017ba0000000b690000000cce00000008050000000acb0000000d7300000006cb000000211c0000001f41000000174a00000002d90000000be3000000106c00000020a000000009d900000016330000001bde00000018f600000007cb000000118500000017e600000006bb00000002a200000025490000000b4700000019c000000010420000000c780000001d590000001f0a00000021b100000026ee00000006fb00000001f90000002026000000147a0000000b9600000000e90000000b16000000119900000017ff,
  0x265a0000001541000000176c00000022b00000000f41000000212a000000027f00000020b100000000eb000000209f0000002587000000012800000011c00000001743000000252e0000000d6c00000004f80000001ffa0000001f6c00000017ee0000001f360000000af9000000033c0000000d190000001ce200000008e7000000009d0000000aa4000000266100000021da0000001c1900000004350000001351000000106c000000072f000000064500000000cd000000237c000000169d00000002790000000fd900000007c300000000ed00000010f400000009480000001dd50000000f0500000022a800000016ed0000001898000000160b0000000aa90000001aa200000022dc00000016d100000006ed00000010ed00000017430000001a81000000196c00000022cc000000009d00000013e0000000146000000022ea000000138000000018c4000000186000000001f600000000b0,
  0x1fb1000000222000000024be00000014840000000df2000000265300000022aa000000023b00000003af000000227e0000000cba00000008ec000000107900000019b5000000209300000005d600000019080000000d60000000070000000005b00000001864000000182900000017ce0000001382000000094b00000001d90000000a1d00000025fa00000021b300000020e70000000dc8000000143a00000019be0000001fcc00000010d000000019ef00000015e0000000035b000000019900000010d7000000266d000000104000000022a200000012160000001e830000000b8f0000000133000000230b000000047f0000000e2900000014d90000001a8c00000024d300000023920000000ed20000001a30000000263a00000024d400000016ba0000001441000000240300000004e300000025db00000019d5000000199100000025300000000ebb00000005550000000c12000000203f,
  0x1fe60000001cb80000000a64000000182a00000011c900000013100000000eb90000001ec9000000048500000017890000000f2c00000013cc000000255a0000001bde000000167a00000006dc0000000e1e00000023340000001bad00000021ea0000000aba0000000ca50000000847000000127b000000235e0000001b9500000009e50000000b8c0000000e950000000ad20000000f4100000019320000001d2200000014b10000000af300000020ff0000000a5d0000000a4a0000001ced00000007e400000000d800000020bf00000018bc00000022d500000010c100000011d800000019f0000000104e00000014a80000001bb70000001e5d00000023d200000005920000001cdf000000233c0000000d46000000173000000003fa0000000ce70000000ea700000003600000000d1e00000026b30000000be200000017da000000066500000016b5000000254b00000019d00000001ae0,
  0x2561000000057c00000025db0000000b2b00000020d10000001672000000127300000002be00000013b10000001180000000085000000026ac00000022860000000c6d0000000c950000000eeb00000004ff00000001e9000000241c0000001b6400000010fa00000009d100000001d400000013c00000001af100000024b50000001b4d0000000e52000000003000000026b0000000255100000001a600000016450000001319000000119900000016dd0000000e820000001e89000000127c00000023d1000000233c000000263b00000005660000000eec000000219e00000010690000001bd900000003760000000136000000206100000012f20000002266000000242600000022f8000000182200000016b4000000225e0000000ce9000000048c000000136e00000023860000000dfa000000203800000002ee0000001635000000135a00000015690000000b6200000024df0000000e14,
  0x3a5000000104200000019dc000000098d00000014e700000018a100000015a100000011a30000001e450000001b570000002026000000012c00000002cd00000000d600000010bd000000115e000000117f000000006a000000175700000013480000000d97000000108c0000001b20000000134f0000000e9000000004060000000c410000002297000000061e000000141d00000023f80000000e280000000d3400000000e900000007a90000000fb100000025660000000e4d00000002bb00000003c400000004fb00000026130000001da40000000990000000232c00000008a30000001fd00000000acb0000000161000000229300000010ee0000001f4e00000007ef000000078700000009c8000000065a0000001cbf00000016e70000000b15000000063f0000001e05000000199000000015bc0000001c750000001593000000213a0000001e220000001c1c0000001a750000000903,
  0x21d1000000130f00000002f2000000255000000011140000001e1900000008da0000000c1a000000212c000000093c00000005140000000bc1000000027c000000258f0000000de30000000db8000000132e000000144600000005db0000001ff800000005ca0000001d550000001dd1000000194b0000001a07000000076300000017e100000012540000001bda00000014900000001f4e0000001e150000000f07000000053800000011320000001dfb000000249500000002b1000000250a0000001e9e00000021fb00000019e30000000009000000039900000004fc0000000b0700000024f0000000037900000010a2000000113e0000002468000000144500000004b600000020e300000006390000001d510000001e9f00000016c30000001a170000001a170000000b030000001537000000225f0000001e1100000019e00000001e41000000180e00000002d500000021730000002030,
  0x205000000016a200000019ae00000016bd0000001c2c00000012b50000000e740000001db40000001fbb00000015d6000000055e00000004eb00000002ac0000002205000000107c0000001f770000000e7b000000126300000000e400000025570000001f120000000cf9000000102400000021e500000005a100000002390000001e2300000025620000001c330000001fe2000000076000000027010000000b830000000f8800000025b300000016620000001aad00000000280000001c290000000dfc00000012270000001cef00000008170000000c5800000020d8000000000300000026ec00000013b00000001225000000216700000002610000001965000000239b000000015b0000001a69000000027d000000087e00000009f0000000235100000010aa000000052a00000019d3000000229500000017cc0000000ba00000001fc20000001f62000000019800000002620000001f4e,
  0x1e4d00000011ee0000001fbc000000239b00000015a10000000f6300000001b400000013c0000000231100000020a800000006a7000000107100000002c40000000f7200000011630000000fc20000000c4900000015c50000000596000000059600000001cd00000000230000000c46000000080b00000022640000000ac5000000101900000001c200000008e800000004c8000000017e0000000e3100000015e80000001358000000186b00000025bd00000014c200000005e20000000f770000000f9d00000012bb00000003f30000001c340000001b93000000055c000000181b000000220c00000004810000001ee900000020ae000000087f0000002505000000112c00000021eb0000000b6700000025b9000000226300000023f700000001270000002698000000216a00000020260000000c41000000147400000004ab000000097f0000001ff3000000051600000021a80000000328,
  0x437000000201c0000001d5500000025260000001a8a00000015de000000007e000000000000000008980000000ae300000026c9000000194700000008280000001bff0000000ecb000000251c0000001b59000000196300000017c600000023d00000000e5f000000038d00000016b0000000124800000024cd0000000dad000000105d000000238a0000000d83000000174f00000025db00000013e900000007a000000026990000001ab00000001a6b0000002399000000217a000000143700000024c20000001c71000000125f000000253a000000092c0000001ca00000001491000000251c00000015a100000006a600000001b6000000136f000000147a000000118300000008430000001bce0000000efd00000000570000000c2f00000025a600000023200000001f1e000000114b0000001b2e000000230c00000005d900000010550000000bd00000000bdf00000019c600000020a8,
  0x54b0000000a3f000000215b000000032a000000258100000004a00000000b800000001002000000095000000012d00000001efd000000250800000011f50000001e300000000584000000033d00000016b200000025750000000c5700000001d200000011c80000001b00000000152a000000236100000015be000000096900000012370000001045000000002c00000011140000000cbb0000000d29000000014900000007a100000013de0000001ccc000000109d0000001b8000000005860000000ee2000000121000000005ad0000001f0500000007a70000000de900000014cc00000015e600000009a300000007100000001d8a0000001d3b0000001c410000001f0600000001c30000000590000000132b000000157c00000013a400000004c70000000be300000021bb0000000f63000000242d00000010e6000000201c0000000a8400000002a300000013330000000d110000000f2e,
  0x1fb000000024b30000000f39000000042a000000065a000000222a00000008d400000000ca000000225100000023890000001b9c00000026d10000000610000000140100000008b20000002714000000267b00000012fc00000019cf000000201b00000026d4000000064d0000000d6f000000039400000021b40000001fc50000001b8a00000006fd00000018ef0000001fb4000000000c00000013cf0000002588000000141f00000015f100000017880000001f7400000016ea000000142f000000194000000026a800000019eb0000001c4d000000006900000001200000001f8900000009c40000000714000000077d0000002266000000258b000000099b0000001bd600000023750000001f680000000eda000000236d0000000bab00000010ec0000001ffa000000245800000006ea0000001cc800000024de00000011aa00000014ec000000237200000007bc00000024cf000000049a,
  0x1b30000000ad500000016c7000000007f000000132f0000000e7a00000007bf0000001f9700000014790000000f19000000112600000006fe0000001ed300000021fa00000018910000002131000000152a0000001b7b000000242d0000000d140000001f2f000000068d0000001fec0000000f8500000013ba0000001b7600000025df00000014ae00000025fa00000000be000000068800000004b20000001a0f00000010c800000023530000000f2f0000000da4000000251d000000196e0000000fc500000021d20000001ea60000000bf40000001cba000000231d00000016fb000000002c00000024520000002492000000104d00000022460000001d450000000cdd000000248000000017df0000001bd90000002046000000239100000010ab000000158e000000038f00000009140000001e070000001dac00000000d800000019b000000012ce00000023d90000001b4000000005b8,
  0xb2900000007d60000000ecf0000001cb70000001b7000000011830000001f510000001bf800000006080000001c1e000000111f00000018ae00000008cb000000237200000005170000001c1d0000001c3400000026770000001b640000000e7900000002b2000000166f0000000de5000000158d00000019bf0000000d0700000004e30000001aef000000123e00000019730000001b5e00000022f2000000190f0000000bd000000017f90000001f0500000013eb00000011a20000002651000000017d00000011c000000022ea000000093d0000001fda0000002545000000170600000006790000000d5d0000001719000000120b00000016cb00000004d8000000078600000014840000000abc0000002243000000192d00000011f000000011050000001b95000000267f00000018050000001531000000232200000025e200000021da000000260800000008ae0000001144000000139e,
  0x1e0800000002760000000444000000052a000000178300000022770000001b90000000127f0000000ec900000016a30000001cd700000016c700000025f5000000115a000000050b00000005190000001f28000000055e000000227900000014b10000000b43000000060400000006480000001aff00000027010000001a3800000005f000000006a700000024040000000c800000001af10000000aad0000000637000000167d00000007e00000000b20000000186c00000025c100000020e600000004ff0000000c93000000268f0000001d160000000a7c00000001670000001a4e00000025220000000dac0000000e0e0000001c4500000022880000000d23000000112d00000014ca000000265800000000140000001d2d0000001e1b00000000490000001284000000075900000020fb000000045c0000000e1800000007040000002581000000097d000000155800000010150000001fd3,
  0x1d0300000014a20000001324000000039b00000002df00000018340000000d5c000000227a000000126f00000008e00000001e880000000845000000154000000025190000000bda000000240d000000008c0000000add000000105800000023b0000000262b00000000ef00000016080000000bd300000009360000001fbe00000007fe00000019cf0000000bce00000005bf00000006db00000010a20000001f67000000076b00000015df0000000f2d000000093c0000000db0000000239c000000187d00000025530000001b320000000f24000000129d00000011b30000001bc80000000c0200000022e20000001d85000000231200000006210000000ae5000000244c0000001bc800000019d600000022ee00000016fb00000011ba00000016220000000ce0000000223800000000df0000001c9300000018de000000201e00000018730000001936000000270400000017ab00000015bd,
  0x26c5000000256400000026e700000021b7000000187f0000001c510000000313000000250000000022520000000e3d00000022d600000017b40000001f15000000251200000023df00000002ac00000025d3000000032e00000012260000001a890000000c420000001a60000000142c0000001ca700000021d9000000119a00000005f3000000215f0000000f1e00000019f400000025d600000026160000001f75000000022d0000001b750000001e980000000d270000000f3a000000102a00000008bd000000193e00000026dc000000102d0000001b0300000021570000001ac50000000b1a000000182d00000008c900000007db000000271200000021da00000012e700000014ec00000021870000001c6c00000014240000001728000000223100000008110000000398000000043000000015f2000000048800000012020000000dce000000188900000018cb00000003070000000858,
  0x19600000019510000000e37000000255e0000001e57000000165800000009c0000000095a0000001542000000078b0000000499000000057f000000184d00000024b3000000114f00000007570000000e960000001fde0000001f1500000000cc0000001a8500000000ec00000014f1000000258e00000016fa000000230100000007fc0000000744000000070e0000000b3700000020d200000010730000002209000000056900000019310000001dec0000000e48000000044e00000008dd0000000310000000213f000000021600000000b000000017b600000021670000001bb100000012b800000015e400000019ec00000019090000001ef70000000f25000000052e00000000f6000000172e0000000a4700000013230000001ed5000000025800000019df000000063100000006020000001b8d0000001d570000002389000000053a0000000f9400000017c6000000227b0000002078,
  0x1d8500000007250000000e3100000000590000001f9b0000001c98000000163300000013a500000009610000000949000000072700000020d1000000072b00000021fd00000019a90000001ab300000000dc0000001b0d00000015a70000000ff800000021780000001031000000193600000013610000001aab0000000d8f00000005660000001082000000090300000016b600000015b70000000be50000001211000000015b00000009060000001a150000000ca100000021e100000015ff0000001cd20000001049000000031b0000000a0800000003af0000001fc900000021660000001730000000060400000018d60000000cc300000012b0000000218200000026ba0000000b14000000151a000000047d00000005eb000000045d0000001d5100000023b40000000ca90000000d9c000000203800000014040000001f1300000007bb000000231b0000001ab8000000009e0000001643,
  0xf300000013570000001f05000000174100000019e7000000173b0000000ea50000001fe100000023dc0000000f0d00000026e400000000e800000009fa000000004000000005f80000001c2c00000026a80000000cbf00000011f300000017b70000001ed800000002640000001a2600000015ce0000000db800000018f90000000d810000000929000000245a0000001afc0000000505000000057b00000005680000000fef000000044b00000021410000000fe600000014f30000001e73000000253b0000001603000000111e0000001a8000000005ee0000000abf000000081f00000021ab00000016e500000008000000001cad000000270d000000099d000000184f0000001cc000000024330000000a4e0000000f8300000003c400000005fd00000014030000000b5d00000013290000000cdb000000125d00000014f1000000032d0000001e760000000eb2000000108b0000001ded,
  0x14050000001ef3000000178100000004b10000001de100000013950000000c71000000160c00000022820000001f53000000248e00000004ae0000002177000000253a00000000540000000d5200000011d70000001c310000000bb100000002fb000000094700000018e90000000d78000000054e0000001bdf0000000204000000051100000012d20000001476000000239e0000001240000000051e00000011a00000002702000000010300000018b40000001e8900000025c00000000db700000020c10000000d0400000023970000000d550000001ffe000000057b00000016bc00000004bd0000000ed8000000113d00000018aa00000009ff00000000570000001ef30000000a2c0000000ae90000000f290000000f380000001dae0000000917000000209b0000000c280000000c5200000006210000000c3200000017a900000002710000001e4500000001b1000000151a0000002598,
  0x194a000000186800000019d000000019d20000000765000000125d0000001837000000011500000008990000002054000000081f00000002fe00000011bf000000236a00000014a50000000ea200000008e50000000ec0000000250000000004d80000000fe600000025780000000de7000000242b00000026f2000000199b0000002702000000163f00000017ef0000001abc0000000a950000001f24000000180000000011be0000001a9a0000001b130000000a81000000250d00000007350000000099000000220e0000000a4a000000082900000018f80000002035000000164200000022a1000000229600000020980000000b97000000230600000011ce0000000be10000000922000000191f00000009e10000000c5400000018b800000023e400000015df00000004fb0000001dfa0000000ea90000000ea500000015e4000000231b000000019600000004e8000000023c00000018fd,
  0x161000000024c5000000002c0000000abf0000000e650000000e64000000212d0000000a6e0000000302000000121700000009570000001826000000113800000016060000000d11000000268000000021ac0000000c1d00000008a8000000041400000016a0000000077300000021f100000008da00000025d9000000224200000003640000001e2500000020340000000be800000012830000000236000000158800000020e30000000b5f000000055f000000083c0000000f6100000004a2000000033b0000001a0d0000000640000000198500000024c700000016cf0000001554000000107d00000003b300000001ed00000020ea000000035f0000000b0e00000019020000000555000000261400000025660000001bf00000000d1900000015180000001a3a0000001d3d00000016fa000000145f0000001abb000000245900000001fd00000006bd000000206c000000232f0000001964,
  0xa170000000a740000002535000000210100000007ca0000001106000000125b000000070400000007e8000000138700000007cf000000126e0000000df80000000a8200000006d400000009370000001ccf0000001295000000221900000013c10000000ae00000000a5e0000000d77000000050300000018a2000000086300000020d600000014da000000135c000000082c000000024000000019bd0000000a0f00000023ed00000025fd000000072500000004370000001c6c00000013a900000007c300000020e7000000016000000022e500000009bd00000003d7000000250100000001e0000000101800000018ed00000021140000000201000000000b000000226a00000009c100000012210000001fdd00000008e00000001d880000000c32000000182e0000000d4700000019ce00000014fe00000017ac00000023740000000f4a00000024fb0000000cf4000000257100000011ba,
  0x1887000000091a000000106f00000006cd0000000e6d00000020a400000016cf0000001c420000000b31000000220a0000000258000000121900000009f50000000a00000000132d0000001dee0000001d26000000134d000000220900000014d40000001ea40000000592000000213300000026c800000006f80000000d9300000019470000001899000000106a00000016cc0000000a55000000005d0000002588000000056600000011ab00000013ab00000013350000002301000000175f00000026ae00000010cf00000004b100000014ab00000021a30000000daa00000006e90000001c310000001e3b0000000a4b000000128d00000002dc00000009fe0000001153000000096200000016e40000001292000000156a000000257e0000000c600000001c2e0000000793000000059b000000130f00000012740000001a8d000000066b0000001d790000000ab30000001c330000001cf4,
  0x192a000000150a00000008bb000000180400000012ff0000002681000000228f0000000c570000000832000000079200000024fd00000025710000000524000000127a0000001d0500000025e20000000937000000130100000014a9000000255a00000016e70000000d330000000e15000000265b00000005bf00000020280000001fdf0000000d1f000000012300000009ac0000000edc0000001a70000000176a0000001bb60000001f8500000000ee0000001acb000000219600000001e6000000136b0000001aa700000024390000000cac000000103800000019830000000e5d00000000060000000c80000000264f000000023200000021a30000001b79000000201f000000087c0000001ec10000001d5a0000001e9a00000014b20000000cda0000002089000000164c0000000e3e00000021ce0000000d6200000010930000000bc10000001a6f0000001d36000000189c00000014e0,
  0x1c6300000005c000000019820000001b9a00000008fb0000000f490000001f280000000ca400000008c3000000181600000025630000000e4d00000021ae0000000424000000017f0000000586000000075500000000b700000003d300000008c6000000205e0000001c1e00000025f5000000122500000009c600000000c20000001252000000082f0000000fc7000000178700000012b4000000094b000000213a000000125200000017c700000020fb0000001999000000162500000005bd000000046f000000245b0000001fae00000007fc00000019810000000131000000241e0000001a580000000cb9000000264800000000050000001fc100000019fa00000019f8000000146f00000010310000000792000000234d0000000e8d000000014300000004200000000e9c00000007db00000013740000001bdf0000000c8b000000192f0000000ae60000001a430000000e290000000c43,
  0xd9f0000000073000000044e000000078f00000020cc00000010dc000000058000000015e400000010810000000f5300000024ec0000001fad00000006b100000018900000000593000000209c00000005130000000f3400000000950000001b1700000005be000000143d00000024ff00000004550000000f7a00000019eb0000001f6200000016f8000000093f00000016b50000000ca00000001cfe00000019270000001e2400000002d90000000f17000000245300000022a000000013690000001c3100000008550000000575000000000500000006cd00000015ae000000111d000000057a0000001b2f000000260b0000001caf000000219600000022cb000000221b0000001d4d000000118300000022ed00000004950000000457000000113800000011a0000000254d0000001dd500000002b300000025bb00000000e40000000a7c000000158f00000000420000001f6900000014d5,
  0x94f0000001f3100000004de00000025870000001a7f00000004f500000007ed000000152b00000017e60000000956000000112a0000000d4700000016eb00000010f7000000051b00000005b6000000117300000009c500000018c70000001df000000008a40000000ab60000001d700000000c290000000fdb0000001d31000000046800000003d5000000140000000019d3000000165600000000d10000001d6400000005a000000000c40000000c7a00000003c40000002551000000194a0000001fb20000001418000000261a000000054400000018670000000d63000000035e0000001cd20000000b8f00000020dd00000014f00000001b8e0000000c78000000039f0000000a5c000000027b0000001ddd0000000bb80000001da50000000bc6000000117b00000002e10000001ad400000015c9000000166e0000000c5e00000022e30000001c4b0000001943000000182d0000000754,
  0xaaa000000249b000000191500000016c3000000088e0000000ed10000002606000000020b00000008900000000af1000000175f00000012d10000000b3900000022550000000a9900000010bd000000235800000009f700000012d300000012a300000005be0000000fed00000020ad0000001f8400000019e70000001f0b000000100e00000002850000001cb60000001093000000033c0000001046000000047a00000001460000001f1500000011f1000000135f00000000a60000000c7c000000109c0000001a37000000007a00000021d00000001a2000000009f300000015c200000018c900000024740000001f5000000009c300000005790000001761000000085600000021390000001efd0000000793000000014300000020d10000000fca000000270100000026c50000001172000000006a00000025b90000000f5100000022310000001ad2000000176b0000001d4c00000003fe,
  0x110200000015bd00000013130000001281000000132c0000000281000000058e00000008550000001f26000000087d00000007b100000008b600000005d100000007cc0000000b28000000156b0000001f010000001bdc0000001ba800000009a800000021490000001e94000000196d00000019bf00000025f800000013c800000001290000000ce000000019af0000001b42000000061f0000001bda0000000a8000000018e3000000134c000000182d000000150100000011e500000000890000000a37000000250d00000002fb000000036c00000001690000002221000000209600000007c20000000fe00000000e9000000014cb000000258100000013830000000ac7000000029b0000001b1d00000021000000001fd700000017ba00000012bc000000115900000018950000000d3f00000024050000001dbe00000000cb0000000de80000001d4d000000065800000011f800000012fc,
  0x207e000000184f000000031900000018330000000bcf000000191e00000007c4000000158d00000015f8000000231d0000001b2400000019430000001fc60000000b5a0000001f680000001927000000092f00000019150000001f8b0000000d8c00000001ed00000001aa0000002379000000169d0000001641000000116c0000001a100000001d05000000162d00000004f300000003aa0000000270000000036300000018950000000eee0000000e3100000006f900000004e900000018ed000000194b0000001e7f0000001df30000000d4e0000001a2700000011f000000003c7000000032d00000001ac000000082900000009930000001a5500000000a100000022670000000013000000241a000000189000000026f2000000195e000000052500000006e200000014e30000001382000000269c0000001074000000058b0000001d7b0000001934000000067d0000000a3b000000235c,
  0x1c900000002453000000110a00000016270000001f000000000ce4000000225e0000001a640000001bcc0000001e5800000015af00000013f600000021b400000017f80000001d8000000008120000001ab40000001a6600000024190000000bdd000000200b00000022ee00000019300000000aa70000001c4a0000001b5b000000080000000014ce0000000d1800000003bf00000026610000000f32000000054a000000226e000000244500000010b1000000250500000025ab0000000fd90000000ac100000009a60000000bce0000000b360000002044000000092b00000025e3000000087f00000001eb0000000d51000000130f000000247500000012380000001fec000000071f0000001ef300000007350000000b560000001b1000000015cd000000212200000022900000001d080000001a4d000000156100000015a00000000498000000068f0000000fb8000000133d000000224b,
  0x15bc0000002326000000075700000009610000001ebe0000001f690000000cbf0000001446000000223d00000005150000000f000000001f98000000061f00000016d300000007590000001e660000001c6e0000001d3100000021db0000000b370000001ddd00000004e0000000238a00000003e50000000db7000000001e00000013bb000000143300000015e30000000bfa00000013e800000004ae000000185900000025fd0000000fa30000000a8700000019e7000000268c000000070800000016f90000000d3e00000022a200000022940000002213000000110e000000146400000011100000001de2000000163c00000011ba000000150b0000002245000000130800000003650000000db10000001f370000001ad70000000128000000065a00000000cf000000137a00000018cb0000001c680000000954000000177f00000023c200000005e80000000ade000000256e0000001707,
  0x18e40000001490000000191f00000009f400000017640000000c640000000fea000000040c000000038c000000135c00000000980000000b0a00000020cc0000001cf300000001ba000000013800000006cd000000104a00000016910000000dcb000000017f00000019f20000000e9700000026b90000000ae50000000e41000000117f000000164c0000001d6e0000001f8c0000001d030000001967000000259e0000001e5000000013e3000000160d000000055600000015b600000003140000000cb30000001e130000000ad40000000eed00000014d20000002556000000049e000000050600000004130000001e21000000202b0000000d8f000000221e0000000cb300000011bf0000000cfd000000193c00000025c40000001a6f0000000aad000000175d00000000760000001c1600000018b200000010df000000076400000014e00000000ccc0000000a9d00000005240000001422,
  0x186500000021b00000001a830000000bdd00000012fa0000001dc900000002300000000a290000000b4400000009fb00000012100000000e3700000014980000001dd800000019c1000000167300000004c0000000127b0000000a3d0000000349000000156f00000024470000002008000000094500000020150000000a0900000022940000000af900000000f400000020cc00000020ef0000000fda0000001603000000091d0000001ab800000017770000000c52000000120d00000020e10000001fc10000000b5100000013b90000001ae900000024810000001aad0000001d150000001e610000001032000000266d0000001d6c0000001bc1000000262e0000000bef0000000e6e0000000ee40000000e440000001b510000001496000000100300000003ef00000010d20000002257000000023100000012df000000173a000000253600000025dc000000140400000016310000001e1e,
  0x1f7000000005a30000000e1200000017970000001c3e0000001873000000227200000001b5000000111a0000000d86000000093600000000e000000000cb0000001a180000001d6200000006cc000000018e00000015a30000001f5400000025e500000013cb000000001500000005cb00000020e40000000bea00000008c10000000a28000000176e000000001900000012b10000000733000000044600000018040000000d3f00000007d200000003380000002707000000213b00000018df0000001f3a0000001bb20000000de700000007aa0000002011000000071c00000006d30000000e410000001e910000000dbd000000060d0000001b68000000125900000009270000000c6400000017840000000d03000000022e000000081b00000014ad0000000ddc0000001268000000111800000003e70000001f190000001d9300000003c500000017ea0000002381000000252d000000021e,
  0x5f300000009df00000003600000002176000000086700000013db00000023100000001a4600000012680000001bbb00000023c400000020020000000ee90000001104000000152d000000031100000002870000001e6c000000163200000015a30000001f4a0000000c9c0000001cb5000000138100000013cd0000000c4b000000085d00000017e20000001c6900000025d6000000230e00000026ee00000011230000000735000000035600000018920000001d740000001697000000039f0000001696000000206000000006a100000025830000001769000000150300000021ff0000000431000000111900000014b200000007aa00000002f10000001eb100000025e10000000bf800000001b800000013ea0000000c4000000026f800000023370000000baf000000259f00000010e800000013670000001e4b0000001a4400000006980000001fa50000000add00000015960000001bc1,
  0x1ee400000004f10000001b6c000000270b00000016eb0000002707000000169f00000017cc00000001d6000000062c00000016610000000cda00000023340000001127000000021b00000013f20000001b950000000f040000000806000000104400000025da00000024d500000014a2000000259b000000270d000000206a00000011ac00000024150000002164000000011d0000000e160000000a93000000062c00000019f0000000032b00000020430000000afd0000001c720000000ba50000001a38000000262900000009fa0000000e650000000fff00000009b2000000103f0000001a120000000bb30000001b7700000015700000001665000000041f0000001dd20000000d3f00000019bf0000001b040000000cb300000006a40000001983000000127b000000212c000000008b0000000d3200000019de00000010980000001ab60000001b3b0000001e57000000006e00000009fb,
  0x225f0000000d290000001e1b0000002196000000051b00000022410000000e040000002678000000091800000013f3000000172400000022a40000001da40000000db6000000009e00000020c50000001c160000001ba900000025e200000022bd000000265a000000126b0000000dcc0000000092000000220d00000016910000001b7500000003d50000002086000000000e0000000eed0000002156000000174c00000007fc0000000aa90000001ddb00000008cf0000002388000000054f0000000120000000099100000000cc0000001d5a000000026d0000000a9a000000208300000015c800000016740000000d0d000000034a0000000432000000039600000016b2000000130e00000019c3000000101b0000000f64000000139900000022fe000000115100000026a100000019590000001dcb00000001f90000000e630000000ad30000000bb00000001baf0000001fb20000001f68,
  0x24460000002278000000243100000021ac000000089c0000000ada0000001ba00000001f720000000984000000107900000014a100000006170000002224000000078f0000001d31000000120d000000056800000026060000001cd70000001c4000000019ee0000001fd00000000ded000000003a00000007d2000000215b000000208e0000001c1500000007fe0000000a4800000003a5000000187a0000000c540000001628000000104f000000158d0000001dad0000001256000000170d00000007180000000bb0000000182800000025420000001bb60000001e8700000025f500000009f400000010bd000000140a00000005c100000016910000000bc00000001df70000000eaf000000026f0000000df6000000270800000012840000001d7200000014c5000000009a00000017480000001c930000001677000000103400000017e30000001cda00000019a9000000063c00000021f6,
  0x3c40000001b6c000000046c000000157700000022a9000000122e00000004c900000007b400000011bb000000039d000000170300000023fa000000101600000025a8000000044100000021ef00000010ca00000011130000000b6500000025ee000000178b0000000df600000024230000000b690000001a930000001a1300000021c9000000048f000000157a0000000f6400000003a3000000040b00000013f90000001122000000017400000009fd000000118000000012b0000000054d000000035300000024880000001e42000000229500000001790000001c820000000cac00000004980000001c4b0000000ed40000000553000000179d0000000a11000000081b0000000d5000000009a70000000360000000105800000025840000001eb9000000261e000000165000000008cb0000001ce6000000135f00000021800000001a20000000189300000012b400000020e300000026c3,
  0x37a0000001600000000229d00000012390000001ad70000000a4f000000048f00000025ab0000000efb000000248900000012fd0000001dcd00000004a20000001b12000000173c0000001696000000267f00000021d900000011610000000b54000000227d000000157d00000002bd0000001aaf000000216c0000001b5b000000264b000000018900000005c4000000015e0000000ed60000001a91000000217c0000000006000000035b000000214c0000001d300000001d4e0000001ba700000000f0000000142500000024670000000aaa00000007d200000013f50000001b1600000020a0000000066f0000000260000000084c0000002242000000227a0000001b98000000056a00000016e40000000f3d0000001742000000144d00000022630000000c760000000eaf00000012920000000c6c000000182d000000080500000003950000001c2e0000000f5c0000001e9a0000001ec2,
  0x5e1000000149b000000270600000017f4000000212100000020250000001b7f0000002343000000177c0000000dbf000000036200000006b700000002b90000002088000000101f000000182700000007b800000017aa0000001b26000000000700000006450000000451000000265f000000259000000025f600000023d500000007e30000001edf0000001aa800000026d0000000073e0000001acb000000032800000018e50000000ab40000001dba000000020400000011fa00000007a300000005220000000f230000000752000000105f0000001f170000000cde00000025e000000023de00000025dc0000000d4f0000000599000000050400000024ad000000235b000000132900000003d600000004ed000000115000000008c20000001bab00000000cf000000136c000000119d00000005370000001cee00000002af0000000687000000049a000000130d0000001f8d0000001bb9,
  0x1040000000044b000000175c0000000f530000001a4b0000002560000000201400000017810000001d970000000f3000000016b400000011fd0000001df100000021ea000000242100000024900000002415000000036400000016ec00000013f90000001b9000000001c9000000173900000019440000000b62000000092f0000001cde000000168900000011c800000002d6000000041900000013190000000b1e00000011a00000000451000000030c00000018340000001c26000000170f00000025f80000000bf800000004f70000000cef0000001b10000000025a000000023e000000068200000005eb0000000d9000000011a300000016d300000015390000001cbb00000022900000001ae300000010ba0000000501000000040700000024da0000000d11000000010500000006e000000017940000000c190000001ac4000000187b00000003070000000bad00000024d3000000025f,
  0x1fe400000019ba0000000c19000000246d00000020cc000000206a0000001b770000000df00000000abb00000019c300000020c200000015a8000000116500000017f900000007f7000000226b00000017ef0000001a3d00000023bf000000171d00000018c00000000481000000021a0000001be800000001cf00000002890000000053000000240600000020e200000024e500000017a90000001e3e000000102b00000019fd00000009170000000e9e000000130e000000104700000009660000001eaf0000001b9e000000065400000001e60000001e7c00000005ec0000001f1900000015c40000000eef0000000e7d00000015710000001472000000091300000010b400000022e9000000134f00000025e000000004170000001abe00000009730000000b4e00000017b9000000025800000004fb0000001040000000250f00000026af0000000db900000006de000000023d0000001d2c,
  0x12c60000001aba000000044c0000001dd00000000b050000001c420000001cbc0000000cd80000001f320000000f760000000d96000000145c000000234500000024b60000000fc100000020b10000002507000000175d000000243700000001c4000000046400000009ef0000000bcc000000013200000026cb0000001fa80000001ddf0000000bfb0000001a250000002048000000231500000002600000001f0500000014870000000085000000139f000000014300000005c100000019c800000001470000000edd0000000e060000000d8f00000019b30000001eac000000009e0000000686000000151c00000025f90000000d7600000009ba000000237f000000125000000004320000001302000000145100000005d400000018210000001be00000000a1d00000021d20000000758000000158900000023a200000002100000000c4f0000001ab8000000232700000007ba00000018d2,
  0x20fe0000001bf500000025e200000021aa0000001ea00000000b540000001127000000228c000000227f00000007730000000ac800000021a600000016810000001679000000010c0000001bad000000114900000013f700000002c500000026680000000e60000000109f0000001f41000000172200000001c40000000f1c000000116f0000000f9d0000001ad20000001b3700000021bb00000023c500000008660000000b07000000125a0000000ca900000019530000002326000000263d0000001ce2000000059f00000009d500000024e100000004f9000000009700000002870000001f570000001f3a0000001c0e00000018db00000020ad0000001b04000000070e000000159a00000010200000001e7f00000011d10000001a530000002595000000165b00000004ed0000000ce60000001b3d000000212d000000257600000014940000000cc500000025d10000001b02000000057e,
  0x16f5000000087e000000242d0000001a3100000004ef00000024610000001161000000238800000007a600000023dd00000015240000002232000000164f000000181d000000268a000000193f000000230700000007d90000000e8c00000021dd0000002436000000258e0000001bb80000001e3600000010b70000001dc30000000c020000001f8700000000a800000002a80000002705000000205100000003e7000000068c0000000abe00000009aa00000005da0000001f880000001e13000000143c000000125d00000009bf000000129100000008b9000000066700000026ec0000000e40000000186c000000026800000014140000000929000000062900000022cf0000002665000000089d0000000eb30000001fdf00000022780000000b9d00000018700000000bb50000001c8200000008c00000000bbb000000047e000000046b000000085800000014ee00000026a00000000839,
  0x1cd5000000236f00000025a30000001ca100000013f90000001c2000000009f60000000d4c0000001a0a000000068e00000023c00000000caa00000014fa000000191300000015bc00000006f50000000a6e0000000a350000001f1b0000001fcf00000009ad000000225300000018c6000000106f0000000f79000000269f00000016f50000000ae500000011cd000000029d00000012bb00000002540000001ef50000001c6f00000011c80000000d250000000c5e0000002655000000210e0000000bfc0000001ff9000000169500000017680000000bd50000001ae800000010e500000004d10000000018000000004f0000001f3600000021d20000000f63000000134800000011e600000008700000000b380000000849000000230b0000000e420000001cb900000008a600000011160000000fa6000000162300000008d9000000154600000017e00000000dbb00000016a30000000d67,
  0xb750000001c9a00000004a400000025e2000000145000000016d9000000268700000019f1000000066e00000012a000000000bf00000020bf0000001ec70000000ce800000012c300000006d30000001c540000000b2d000000020900000014f900000023220000001c7900000005e00000001d9b00000003be00000020610000000593000000218c000000048a0000000365000000072f000000259f0000000a2600000022400000001e2f00000000bd00000025e800000009e600000004fa00000025590000000b7700000019b200000007610000000ba500000007fc0000001943000000120f00000001ef00000018de00000015ed00000013f60000000744000000147c0000002656000000166c0000001d300000000c3800000006be000000062d0000001ba5000000052e0000000af40000000df4000000168c0000000f840000000c310000001e6a0000001f1c00000018930000000d27,
  0x67900000024c00000002647000000036c0000001682000000212600000000b000000005f800000004d5000000087d00000008a300000017a600000017bd00000022550000000a7e00000000810000002362000000036e0000000869000000003800000001400000001e2c00000000eb000000147800000025aa00000017b300000015ed0000000007000000053e000000028b0000001232000000087d0000001c150000001eac0000001c8000000007630000000e3b00000023390000001aec0000002255000000183a00000000f700000021d00000000cc800000017150000001bb60000000b62000000028a00000010b3000000065d000000026d0000001dfe00000004010000001f5e00000021e7000000261c0000000bc700000018d400000010eb00000003cf00000026ff0000001675000000261100000002c400000004b200000019ea0000001e7600000006ce0000000dfe00000017e6,
  0xb770000000fe600000001a90000000d940000001c1d00000022d0000000022a0000000d71000000195900000006e50000000e6d000000250b000000036200000015e900000022a60000001b7b00000016b4000000105c0000001c1d000000120b00000008080000001f0d00000017bf000000188400000003810000001ed30000000988000000259b000000176c00000018f200000005af0000000e600000000d460000000d1f0000001a9c00000003b600000001ae0000001484000000270200000022bb000000076a00000015e0000000086500000024280000000734000000037400000014af0000002005000000142b00000024bc0000001c77000000245f00000003b800000008ef000000030400000003d100000015b00000000b47000000217a000000149b00000026d90000001247000000161400000001c30000001e4d000000112a00000013620000000cb600000022bb0000000270,
  0x1d0700000013860000001635000000049600000019090000000ebb00000026e00000000601000000057b000000253d00000013ce00000005b300000009430000001efe0000000e8d000000073d00000017220000001cfd00000008f300000017610000001f2c000000076800000020260000000a5b00000012bc000000167d000000183f00000022120000001905000000096f0000000ecb00000016b500000014da000000137a00000014cf0000000d18000000139300000022220000000f4700000017cb0000001ce20000001c5d00000011fd0000001f380000000af50000000805000000096b000000095c00000010780000001ab10000000b6200000003be000000218c000000174b00000003c800000015b700000005870000001634000000242c0000001037000000238100000005c7000000117f000000054b0000000f760000000e170000000fe00000000da400000000460000000616,
  0x80900000002c400000013ab0000000520000000103d0000000d520000000e210000001ad60000001eaf00000010f200000002c600000011a70000000f630000001cb2000000185900000010db000000195500000007800000000fa90000001a230000000bd0000000184000000006280000000e5d00000017df000000054d00000006b60000000a3f0000001cde0000001cfe00000000df000000176900000026f30000000a0f0000001397000000239200000008d60000000ca000000019e00000000e2200000014d700000001630000001e210000000d980000001dd300000025f30000000045000000104e0000001f88000000124000000002fb00000007fd000000084800000006eb000000125b000000006700000002df000000154a000000193e00000020990000000447000000161e00000002ef00000017bd00000024b900000001b40000000cb60000000dde0000000f660000001b8a,
  0x1e070000002446000000255f000000228c0000001d33000000002d00000002b500000016bb000000134d0000000a4e0000000be50000000aab0000000c4a0000001305000000217c000000164200000022a500000000aa0000001dc3000000249600000022f500000008840000001acd0000000e7a00000007e1000000215c000000006e000000145c00000021210000001f3e000000103800000009de0000001cbd0000001a99000000149d0000000e1a0000001346000000051e0000000ffc0000000dcf00000018cd0000001b9b0000000039000000110000000018a2000000233700000010850000000d540000001d94000000151f0000001c4000000009c30000001c7b000000207e0000002640000000173600000005300000002334000000211f000000056000000018420000001a23000000113f0000000f490000000cca0000001c43000000157100000003fb0000001bae0000001135,
  0x2aa0000000ee60000000d4e00000002c40000000bd000000026a50000001b4d00000014b8000000212000000018e50000000c4e00000013930000001795000000254a000000250c000000216f000000250d000000236300000014a50000001b8900000009920000000c0800000004df00000000060000001f950000001b6500000020d70000001ab40000000f6b0000001acb00000007e50000001c290000001e500000000e55000000103d000000240a0000000be00000000c740000001fcf00000017a10000001c3100000021170000000dd200000014ba0000001e6000000001e10000000b840000000ed10000001199000000026a00000000e800000017ae000000023b000000187200000013b400000003dc000000264e000000153a000000111d0000000d8f000000238200000012d50000001b900000000634000000029c000000027f000000145b00000004ef00000004210000000792,
  0xd5e00000026250000001aff00000024ca00000025b10000001dd20000000c74000000112100000003e90000000d47000000183b00000025f000000005020000001bb40000000757000000138d000000158500000017e20000000e0d00000022e000000011f300000009eb0000000c7a0000001f1700000010c70000000cd30000000f290000001de300000022c200000018ac000000071800000026bf00000021ba000000170b000000179d0000000d7e000000032c00000016040000000dff000000024c000000223000000008fe0000000b6a00000000b1000000014400000023620000000f0c0000001c2b0000000b8900000004b0000000054f0000001ab400000006bc000000261a0000000e2a000000195a0000000d26000000244f00000016d2000000118000000024680000002705000000086700000016ff000000262c0000001ba100000016590000001cb900000005860000000462]
private def full412JacP : ℕ → ℕ :=
  lookupTable%[
  0x12c7bed200184aa4fa001d4508d0001b1c95c2001a8ce637001a6d23870015386b5f00177ccfde00153276de001072675a000e562b7c00138e18870010c9bebe001bf51b2800191b39b400159345d400193b98c000147a5084001dafebb40014ecaecf001ae1cc2b0010315b140019011d57001d8971100018921b06001c965a080011ee00b400169b965900155dfb790016c56cf70012678c38001536e479001a661d6500111e2f6d0014e9ef310018526e8f00118a4b090016c370cc0013185e4200146b59b6001a64bd96001274fc2000100a92420017377d140016d2b5c8001d5118e900153c15870017b3ef4d001738679e001179cd550015bbbca3001829344d00175c49bb001626032b0017bf630a0012a4c73f00109054f600198f45fc0019145aa9001587f92e00119d6144001404e46d0013e82f89001a61fdf800178ed47800123eee520018166c40001560bb17001b92ec6300162abef5,
  0x106d364c001adfd000001dcceec60020040a74001a6692aa0024505bde001b625dd1001c577104001b03b21d0019986f6000184d64980019f0d865001701482f001bf51b280017881c84001aebb902001d0c144d001f441a8500245369aa001dd7c62700197db6a70018c1e6250013aa5826001bcc2f140020f3ec99001de9cac1001d689cbf001af8dabc0016db1bb90017f39bc4001273ea7f001c5526ab001e288cae001e25099d001c9484f400180bbbf60016e30c6500232a44d4001f0446f7001ab116820028e7a6650019846e9b0013e5be19001973c9d0001dd6182a001cf7c55a001055b276001b9ed5650019b4aeff0018adbe49001a77fae8001cdbacd20015fe76e600179194160019a36dd8001c83e029001c6184f20020047fb900169d9284001bfc968f001bb7b90a001a5b1eed001912d3c30018dbdb6b001c25d0d10012a2a3fd00251afc170019be4da8001f3f85d4001b309687,
  0x1592d08f001ff896b7001c01c79d001f40705d001aa5f0f3001f0cd3ff0010d951e80018e181be0016170c5d0015c61ebf001a347d32001a22c6c6001c9a7975002117f5cd00163dd52f0015da1f84001566133c001b6c71bf001e4ae7e50016a163c3001809236f001a5c308e001ac2097b001c6f6a1f001fd17fb70015e321d1001b260d54001a42febb0016e46c340015386b5f0015fd65450017c6de71002532a704001a48f33c00171373e00019e6eb8e0012f1202b001e067fa5001aafddca00156a59c000250b90040019280d40000de57b2e001c49b2ee0016f73441001e0e9768000f7e3eb1001a2ab7720018cbabe50017f68279001c8bf7ec001b2f0fa100173559d2001511063100162b82670018c653c0001889b5150020cef8db0013d7d8ec00163f0de70018f953c200190cb82b00164d8f70001de89209001ead64d8001417101e00213e9788001cd14ab7001add85a70017514b43,
  0x1702a7fe001a135ab3001adf5abb001f8b4263001a2e136c001cbaff980015a54a6e0018b4763d0018697d2000147ac5c9001625dc14001454e78100164e52e3001f27b3cf00177c81b000123aa7ce00122dfb5900199f4e6b001d5426b50013d8ea8d0014407177001701482f001b0a9128001dcdb239001dd86283001dd15c6100155a9f7f001be9a76b0015ba83eb00180998b4001a3938fb001a229faf001c2f486300178a3fc60019542e37001872cd9b00145387b2001dffc7b100166cdcdb0010b56fcb001eef0d7a001489bc97000e724404001dbf0999001d6bd1a2001bf457b5001356aaea001c80f97400177e56c40015761bab001fa2c639001d5846220015ced2de0014787b700016a77f5b0016be18a70012d10f4d0018de4cdb001928d0b3001904040c0012267ff200182e8c720011fbbeca001b5b0981001a5cccea000fd08c1e0016253fb900190abc000019c6656b0019034099,
  0x8e7e275001459f1780011ab6d88001569bd640014426da200163ee6d0001364901700172970d000138d7c2b001006e81a000a1574e6001415622100116f6b390013ea2bb4000cd141a70011c4c6720013b68f56000f9fd67500181225bc00107af462001177f84100104cfe57001540f86700138c1c5c001a5d905d0012df69bf000eda191c00172020550011c562ce0010d72ea6000ea7dc8d00125e14a6001220d99f0015a4fc4000122a0303000d3741ab000d0c3255001892b762001299c8c7000e6aefb400187517f4000d8bb25a0011707cda0014c87e840012d57ce800180180f1000e748e5d0014f1b8c6001388240600174cb691000b555a1f001222aeb30012c01c54000e27e7430010b6cf9a00167829810011e329530015f266cd000f8285350013353a3d00123d8e830014315392000db9f6930013d407ad0017087568000cfbdbb90012e7f6c7001605cb36001d4c0ef20013048494,
  0x1fd6b0c5001c755ea0001b947349001df6501f001dfe19b4002477e823001f3c50f0001867f63a001535d2d800153c8acc00138ba71700217f7cb700153b792b001cac08ca001d829205001b61e88c0021a09f36001945fadc001ed40693001fcbb24d001e9d8380001fd131890012e621b30023b1b585001556f55700234572d2001fc919c600194e87e40016feafa80017e9d604001c35b2290019d86a0500289b9ba700199c67b6002096a0b4001725c6a80019ebce6e00236e10b80019db50ba0026332df4002119076e001cf97357001cb6b914001902560f00199d7957001cbc11390013d8271a0019cafa1d0023fa8b60001175ade8001b7833aa001c4cc0ba00182849c300192d1737001eddf36a0021dd8c0f001d6f54b3002006069f001ee4f98c001d11e1b700191d840d001b40c60d001fac8bf9001b0a1be3001ddf1a78001edc1e5600211116c20018ee554a001937ee98001cd5df68,
  0x1f5d4c58002398aac9001f9444b000242ffcd2002182b19a00262a0490001ee743e50019f0ff7c001c4e47a0001b6a276600180579470017fd3a6d00175d0d2e00283ffdbf0021fa680a001e17247000205cc1a700201c038f00244955bc001d961d8500235de13200160d94cb001d1e671500248026fd00215334a900201636250011f9c29f001b13e1a300280310e60024f45a5c001b601378001c18fd45001f676046001994c538001b139375002091217800183592940018a2e6e8001a035244001a9bdd050028ccc6950013781b970013ab90de0017916cff0022fc75e0001f95f2ad001985ce6a00210fb6f30020853876001c1616900021a2261c001eb83c39001c64e0ec00234c51dd00248de513001af5097d001d31cb7e0024975ca500202469800023ba1b7600217e6b160016cf32b70022f1776800220fa18800212a96c3001ed4a2ef002160083500171c4f16001c89384e001d92252f,
  0x1d01b231000e76b19f00146193f60011c64d580019990bbc001a6707ef001b55632e0013e08d0b0012ee608d00138a6e5f00168e9bb6001ac936b4000de505e9001a0fd7a200192fd6d5001b416269001494bb0f0014d9717d0014feda8000171c00e8001d1824660014bc6e6b001828bf080012ba00bc001242987a0017d8bbf400174dc832001ba6ed2800137338b70012430dbf0014410dd3001401132e001bd72d8c001648ac900012c5264b0011ee9d10001a1a12a7001e94f67800187342e0001d9eaa8d00190d5487000e85815600131948cc001492e5fb001390ff3c00123cf227000f8f7fd80011c6c29d001d8886860013319015001b1e91ed001ac58c8c001ca577ed00197d687900180021220014cf3678000cd7d2840011068480001c1308c40019a3bc06001441831800162195900010f962c700175ce61700195ff022001348c5bd00168b18a500131502480016dcc9b60012f53f98,
  0x1474f85f0015ae4cbb001959fba10019ba0724001d5eafe80019e5b2d600193caa61001a58ad7d001d80e4080012e0061b00125783c9001dcb8ef70014885cc80016192f9f001c68b22b00188d38260020c5cf770014cb8c50001c86036b001c32a45d001b45d004001a8a26990017fa7acf001ca2913800177c0c6b00171f0eb40019bcedd90018959e1700188b8a29001a362b2f00174f762f0014d63c9a002398aac9000e5b357300148835b1001a954c28001967e0ce00237a47e8001b7a7e0300224d51d3001e4ac0ce0018ae0c77001bdfe1ab0018b6243a0019892a64001ac82513001752f940001692bb23001adb897c0013aacd6b00186eae2e001721a73b0019372b250015d31962001861172f001c440c9b00173a8ae0001e5fd334002125dafa001f6e3f5100140028a4001cd7b47d00174e8ba5001ff62547001d0583700018d4871b001a5f174300180cf4ae0017c35b6000196c003b,
  0x13ac062300177294d9001908bfd50017fc01b5001860c9010019c553ca00110328860015165e560014b9aecd0012e0f0a500183804040010a7b1b50015e6f3100017f99045000fdbffdb0012d555d1001f7fcea60014e0779f00159fa41b0010dbea6f00105319ef0016057d08000ffde5cd0014a22af70018acaca800185fb760001495f3c700108fdfb10012712ae10016b0337a00157b9ae7000c8fc01c0017a3236b00156a32a90010c8d43400147790e60012a5639b001bb56eb10018aad794001a052758001a183d930014e1b05700129645b60017e393550012da86df0014843d5b0010883d33001333da6e00163c4e49000fb0a25700182a45ee0017bf3bf30014c7e2280010a7d8cc0016a338d70015a1ee740012c770a400160d6db400167ce54a0012e4e8fb00192b4224000f3568d60014e5a8ad001259ce2200141f27e10011a9232f001d3cc9f60012e5d385000f7da255001843c5ef,
  0x1567e850001561ccb800159b84ae0017a56dc4001533133a0014494cad00120cd8da0011cbf3ab0010a9d4f7001166b71a001286d9a3001011bf7b000deb6faf0013853d51000a0e6ec400155c4d7c0014ead9bb0011cc68f000127e73b20014fb576f00123f3c80000e52a86b000ef2877c0014afe90d000d6389b90012fc1ea30011e5e8f1000e67bad10016ac623b0013d120f80010d24bc60012fb0d020010c2b89c0010ac6d7e000e7d90aa000ff383b100104003b400191481c00011ea2f750015a3ea9f0013d80003000bdb1cd30011e8a88f000e4cdb01000a94588f00119c288c0013e1507e001480ba4a0012b1e8f90010997e5a00152c5b46000dd54ba8000f27d1d700136924c90014169ad90013f6d829000c7be66e001269614c0014adece20010a2ced60010e33ebf000ef0b268000ff754f00010802570001702f62c0014b2a8ab000f05ebe5000dd5c0ed000e1a50440014035d87,
  0x1fc87d6a00200b37ad001a3c94f50020221f27001dd1d1a6001dc796a10011ed3d41001cec519d0014fda1c80018dfacaa0018c08656001758c6aa001923edd300231e82e9001e02874f001b9ab5f800167c7005001d5d9e47001f79b30e001b4f95c4001ba8e9530010d2e8220018afe18b001a238a39001d6eb857001918c84400133efffd0018c3bb39001f2df67e001d1b80600017d70df7001515259e001d0f221900181904c70016ebe79b0018e15aa7000fe8853900169aabcf001bd9c613001499ec1d001a1fb8fa001705679c000fe2428a0019e5d9ed0019a6f0e9001be168910018b90aef001881c469001d7c766d001a29cce8001bfdf65e0019df4910001c63811d001abead810022c66812001643a29900143fd51b001be7d257001b189d6d00172ad09f001b4fe3f20018868032001be6999f001a0e028e001b9a40b3001ac257a9002134356c0019c37eb60015a08ea5001a5b4604,
  0x15257c3b001ba3912e001db40b210019e760d300168e9bb6001c3dc9ec001a543fe2001498b3650013bcaaee001709d537000d8bb25a00174737550015d87187001c10be6b00175ac2d500190bcda100248ecf9d0017e281b4002098279a001c2d734f001abc3c1100198335e300184cc83c001be75d12001aabbe5d001b7faf1100196484d4001adce94b001855f1a0001a69795f000f2eb0e2001b75740c001e52634c001d36fc8c001f37e355001654e3c000170d0a1a001a89ff82001607c761001d520373002469669a00120eadee00161d4f0c001865abe100192b9051001cc401e5000fe48ce300177b21e100200b85db0017f9de730011dac362001923edd300169553aa001a36a074001d680063001c6d950b001c8874db00237df211001629ad53001a0d6632001d5adea90017585165001c7f2460001978fade0016926cf5001715700b00221bd8b70011f70301001cc030a60016aed3ab,
  0x198ab14a001a460c87001a5418cb001df31b3c0015381d31001527c69400103de07200187c452d001755b8de0015f1f188001793692a001b8443c30019e16c5200193de319001a03eea00014e92bbe001972b82f0012a00b7600152e09430019595f450014e81a1d001bfbac05001e2e0bea001aab491800180615a3000ff27210001754802600175d0d2e00137003d40016ed476a001d7597620014b6c81800210ecc690011a355c5001368fdb200194697380013d42ec4001fef946a00181ef948001b5b3098001fdc5718001d94969f000cc558a50019f4a9a400162a97dd001a244dac001555e3b6001adbb0930017623e3c001405f60e0020ba0d8c0018ce6b83001af8dabc00182abb330015c66ced001a35dd01001a8914f900191ff57d00161250940017b947720012c0436b001d3798e80013c3d827001e3671db0013db34e60015431ba9001b0894fd001b564db80012e42588001054a0d5,
  0x14a315810011764a440012260aad00157a622f00162fa1d4000dc6a308000f6841c100147fa8a90015a3272c00110e752c001420126b0015c97ab9000e4e13b9001301289a00125d784a00148ec68e0012eb2baa0011b8dd70000f548f2a001547d772000f0c2e9400171c762d001724dc1e0011ac7f2900102f5ee900155dad4b001641f49c0012ee608d0012a207a100155d86340013d71579000f2f2627001bebf1c4001222aeb3000f731922001066302a0017a8c9be001ef0bb770018df104e00157f933d001893f01a00117e6207001177aa130013e82f890014e162290012bf31ca0011305b1e0013cd018b001ad546cd001435c12d001a5e05a2001606b5c000141031130012776d9000124ef6c10014ae13fa000e8113bb00152f1ae400170259d0001c24e647000f515a47001a4ac850000a6f16a3001bfda83000176c522a0012df90d60011a68aa80011957098001563effa001450ef2b,
  0x18c7daa60014312c7b001415b04f0014de545d0015b3cbf7001af5ccf000151069d500155dd46200133a1d1d0011028c2a000fbc1614001d5efe160013d392680017de895e001a2ed6df00177bbe3d0015de8d1f0012293f900014e9a10300183b8715001e0323ab001ebd6d47001b435e94001b8cf7e200141feb540011f68dbc001946be4f001d1e18e70012e25074001821dffd0015a8a668001a8f0979001e52b17a0013679de30018f0034700199da06e001217b03b001b291b20001531da8200202b6fa200188239ae001a0c2d7a00106210bd001596a1ce0013d2a7de0019558e06001561ccb80017abb073001fbd09ad0014669ded001b95fa2f001c9e239d0018197a0c001888554600172d42100013ca1ad60016b479fe00117698720016b00c6300158931e60017993694001860c9010015bd4389001b6f315d001ab55d060016644fd3001c65a45f001907d54b0010f802f7000f01cc78,
  0x174e648e0010c3f15400152c0d1800133b7cec0013e96841000e1e489a00101086c3000ded92f10010e190c2001188c423000ba1da22000fc1200b000ebeeb1e0010450dab0010f0aea7000ce0d4d1000ab4deb2000ce93ac20014fe8c5200101765ce0010df1f52000c6f6110000b8b67ed000ec926230012d3ceeb0012821dda000c23f2ae000d823ac8000c3b9d9b00112bed8300129a6523000aea290d000ee2cd3b000fa41cf900112f97ab000e5827a700113a47f50015252e0d000eb32933000d926a4e00127dd756000c73324f0009e24dcd000fbd27b5000e2527a50010b0db19001047f460000e74402f0010025368000fb3b0230013d80003001231cc9800110f5fb600111442970012da5fc8000dbed973000d84ac380012dbbf97000fb361f5001334ec0f0012b56c0a00105a2011000eefeef5000ddfadc40011c9d069000d68e1de000e9785f0000d491f2e00140d988c000d00e5af,
  0x1b9388bf001cd171cd001856dc2a001e4281f400167a73da001bf4f411000ee4a24f0017400a1c000dbe16000017a6cd9300158279f200187825c00014bae7850015931ebd001a6b00450016be8dec0015b4b681001521d213001bb80738001ba19503001b69b22100138bce2e00192945f80018c9618c0016278a110012a207a10015b37dc9001a9488b5001b5fc54a001924ff740010326cb50015159ae3001aeb6ad40018dbdb6b0018954fe900128a0e86000d9ec8950016c9171f0018644c120016a2001f001bc48c96001503481b000fb81dbe0016821658000e683016001bde33ae00121a21ab001871bbfa001c0c50d00015ec241e00160f1bb100142ff3c30018c8c531001a9db219001a229faf00158279f20018166c40001e0791460015ea27f300124ef6c1001baa49220018d76dd00016979e030018b67268001d0dc24a001b62abff001d98dd230014bbf9260014b56849001258bc81,
  0x14f870ba001e9804440018454cd5001e84c6f2001dd46a2d0022280fe7001c24e647001a305dc50017c5f3e70017adfacc001ab64790001f5d736f000f4a05f7001c3c6a1d00186e38e9001cc75ddf001759ff62001c414cfd00244165100018fe0f8b002013768700115cf15a001ca0e33b001b99cb6e0020458bff001af753d6000d4638790019aff336001d743793001aa3315500210cf7550014b6a10100185618b7001473e6be0018aecfea00194cb2d000180f17f0001cb9c6e00016e381aa0014ede787001def982b0011ae060f001bc41751001518cfc6002077051b001de00501001e5326bf001e2901f3001a62c16b0018ba1c900019e1e197001f21e666001ae724500015b2933f001ccf75a2001701965d00183ff4b0001db7dc60001bfd32eb001f5730c000216fe98d001ae9e3ee001ae2ddcc001e4085c9001c9dd56f0019f0ff7c001e41493c001c9e71cb001f8d3e8e001b352b39,
  0x11e6854d00184573ec0017e800f0001b3048590019748d43001e2e0bea0018ba91d5001574469700177294d900168c2a4600128cce240013e03edd00134cbe13001ddbbe7d0014c830560017ccd2f2001aeccaa3001b1085a900168f5f290011c7fb55001652e7950011f1aadc0014334fbd001b7e011400183bfc5a001770236900131c2f81001bbbb160001c099132001c080a4c0014145080001709d5370018203200001747ac9a0012df42a8001becb537000f1b4c790013a77171001037287e00131417be001f43571200137163a300116816e900126fa3fb001ac8c16f00141821bf0013bb2408001af8b3a500134ee15500153bee700016d3a0530017433eff00156f63b70016a4718f001899e49b0018233fcc0016d883320017a1002900126ee08800149b9a1a001df82533001212a644001650c4530019372b250015582e0f0013b09ad50016ca28c000141eb29c000f94d7fd0017ac73e6,
  0x10e27b4c001afe59f80017e987d6001940a2b70015d5d9000015c2e9dc0013cf4be4001394341f0017058eb300130faa23000fb02d120010f606cc000df4e7410013283f9a0014f27c390014bb83e100178bc6ac001468c12f001408b5ac0012a451fa0017ac73e600117e13d90015696f360018bab8ec00107b1b7900165d49b1000f4bb3f400126541df001890bb3700121f2ba2000f2f262700113676b60011b5cfa4001414296900110041d1001417d391001398538c0013f4188b00100168de0012f7d81f001c255b8c0011b7f2e60012f00e8a000ca26112001694903700161473d6000e5b83a1001a848046000e4deca20013e597030018d263d90012c80d000015654fc90015735c0d0014f6c2bd001533887f001be7d2570016504f0e001388994b0017f43820000f33bad90013d05d8500168ffb8500188ce9f8001070924600139237f400115379c8000f848160001516373f0017c5578b,
  0x103de072000a8a44a1000a84c565000c799c15000d9e2c39000c847376000cd44f73000a45671c00094afbc4000d51fa64000ca98e4b0008ff3f3400096e8fb3000df97bf3000d63147400086a85b20009b0ad9a000db69a99000fcb0ce2000d8d3940000e453883000af01d8e000beecf6a000959cb7b000c0b3620000bb601fe00092b11fd000d44d8aa0009e163430009f76033000cea737a00082fbc1b000c7f1b51000eece129000b9ad4000008242147000e7cf44e0012470615000cbb6bce000be3d0f2000c94a2fc000783097e0007385e8f000f3ae8120007ce29b2000dd4fd7a0006eacceb000a143c2e000cd5fd71000d51d34d000e779c29000c5b3934000f59c038000bfa9155000d736b1100097595d50007796ad5000b986290000bdc558b000d9bbac9001165a579000bc1278d00089d3786000deecba9000e090f1d00061a5f48000af798f5000aa17a49000cb06d560009c46031,
  0x106bd67d00143e271e001002053a0014cf0f61001475bbd2000f2a1c300011d347fb00132866b10010d1130e00123ea024000e09ab790014ab062d000ed0535c00130bd8e4000b8944ab000fe92195000ca82e7c0011434a4200116cd2b200110e9c43000e2cca23000f08363e000ec1aabc0010872b9200139ee469001151cbcb000cf60e4e00110f389f000fe661f7000f5a83ab0010dbc35800131ddd7e000e8b4ec000105f2a080011a0bd3e000ed647dd000fddd4ef0014642c7d000fe01f480007424b660011e090cc000ec358b9000db3dafb000d2a1ff1000fd03df0000e858156000c9602cb001313c991001079e2c1000bdf8a6e001423bc930010e2a263000a364937000e5a23d20010553d31000deccf7e000d7678dd001456957e001209cb0e00151b8f64000e7419180011f3a707000f0c7cc2000f032c4700157e5a85000f358fed000ed55d5300102599290011dbd5030012628241,
  0x15b24511001179f46c000f6f6efa00118e918d00162ce2360014930d12000f5d434900110b19320014c5228a000d789c1f000e34bacf000ff6434f000c70e7f6001b6fcdb9000dd1efae0014256a90000efc262500141b7db9000d747cb200100b2e9e00103c80a300141c412c0011ecc7fc0013d20b820011316cbf000fca70860011364f9f000f5579b400169b96590013e82f89001450a0fd000d4882d200142e1eaf0010ba2b94000ce6f06900145ed45800115fd80f0015098aca001224359900183b5ffe0013615b340012ab7f33000cbd8f10000c0568b6000e0f78e300111925760013aeecd9000e4dc58b0013d2f60c001452eb560014a81f78000d6f248d00136441e900102aa3200012049a0000140559b2000eb8332a000f4682e6001167c8bb001542a664000ec618570012d136640010bf5ca2001481a4d40013766d9a001187b2820015c953a2000c92cde8001123124d0016974fd5,
  0xf928da40016e3a8c1001736928a001709ae200014f0a725001a0fb08b00169f8eaf0017139af700164d6859001272156b001064a9440017324c06001140638d00168264860012bc23fe00168d3be7001db7671b00130855d30020875bb8001a028ed1001c61d3200014c3e9d2001ade7031001580f30c00171102700010ebf2de00175914d800196659e800189fd91c0018882e2f0010cd68e60014de2d46001c0aa2d300160d1f860014ff01970013b7049b0014efe3b2001e5c773a0013fea1be001bbaeded001b98b9cd0012712ae1001cdd0ca10019ab859b00110d155d001cccdd1c00100cb584001b105e92001e8318f500171d87ce000ade400b001666e85a00160ea66c0014aa1ba3001491862c0017be78800012e0f0a5001eba114d00157b25a20014d94a66001abf980b00174e3d7700133316fb001b23ea12001d9cae620018b07de70019a23520001368d69b001eed386600145a8dd4,
  0x19315dbb001bbb3c1b00188ff7c40017be2a520014ba24120022d510b200166a6b6b0014f22e0b000d9d68c600174625b400131af6c9001ae660dd001a496881001c7f4b77001a83478e00165ab12a0019c245fe0019c1345d001afb7343001ab13d990014fcb73e001aec2e470016f5381600191fa74f001e87ada7001755b8de001b352b39001d147a3e0016c3befa001373adfc000f063a130018f2c2e5001ccf4e8b001e86c31d001840910c0019aa73fa001032459e0017c270d6001b011996001b12a8eb0021a61e720015cb019f0017e47ddf0019e404d90016406db700143a2ec8000d39b31b0018ee2e33001b516ad8001622f55f0018320f83001cde1e420019531c96001823b5110019ca36aa0017916cff001fafe7f3001bbc9bea00163288890013cfc12900221a9fff0013dedf0e0021bdc95f0015cde854001a650bc40016fd76f0001e1fb17800154edd940015bdb8ce00163fd15a,
  0x1bcbb9cf0012d380bd00162762fa00182dc8ff00176bb5ce0017911ed10015ae73d20013ef5cc2001205d2b800155f34310011b162090015a6d154000fb0542900174a6c38001065bae50014627e8000161f24200015eee3bc001175d4ff001b0b066d001a9e9ca3001c0b6646001bffcb72001f50c6fa00122c4d5c000eeba871001d61bdb40016d8f87700112b9f550018d8cd9f00147594bb00183ff4b000189d8ec30011c14361001b7f39cc001b850736001a02b5e80015eb60ab0017b6d602001b28ccf2001e7cd646001700abd30011ad1b85001384049a000f74c71f00149bc1310019f82cb500139014b2001e576d430012a5d8e00019dd25ce001bf4ccfa0019f03c090010902ddf00119968ee0010e58918001dd83b6c001941662a001624ca730013f020350016d43cae0014bb35b3001d4a60f5001b2f5dcf001a9fd55b001b2e9a5c0018113b32000f6693c4001354d5d60018d4d549,
  0x1e0cc254001c42107000177afaca00196a7955001440e6bc001a18167c001033573f0010f431b8000ed81cf10016633e320013d2cef50010a7d8cc00165b9bb4001bc4657f0016f2edbd001156aeab0013b221bb0017b32bda00143aa40d00127809ec001365c8cf0017850eb8001ac58c8c001a3392a8001b39238f00115d1871001375f8550016963e340019e05ab100183ff4b00012c266ad001335fdb0001216506c00145b785e00148b91ab001924d85d001129a32a000e3e5978001495f3c7001502d2d6001c137e0900135c030f00140707b00016a8df2a00168c78740013587ffe0014365d890012ff7a9d00166980e1001738b5cc001ad8a2c70017f87ea4001741b8190015c5a97a00190f9ee00016379280001c8826ad0019a2f8930013b88b8100135635a50018f8de7d0012ecb290001c8e4245001904040c0014a44e39001da981ee001aa7c6070010b34c8900120d9c4d00199ed926,
  0x10f93baf000c35f748000fb005fb000d1a3e99001153ef0d000d9f8c08000e28aab6000ccc85de000ec5f140000dd2da38000b105583000b175ba5000889d31d0015d032ad000c659b500011008fff000997a2de0010b96821000f574ec8000cc24ad9000eec44cd000fdd5faa000c12ffb5000e818900000f0e2abf000b1e3ab0000ed4c0f70010a71559000e92f13e0012760dc1000d832552000c123c4200128e06dc000e9e16cd000e6f5d4f000f15cd3d000ef323d800142c97c9000db4c585000f661e7f0010b744df000e5a9918000a35fb09000e949f3b0010a78a9e000d3397830011347a8b00109e613a001127a6ff000e28357100115ace18000bef6bc6000facf82f0009cb665300111cf6b5000e5392f500081db781000d57eee5000f384f8b000f4c9e7e000ef323d800117203c0000969d3ea000f91ca31000da72e86000dda559f00144dba48000cc4e360000cb79a8f001083f6af,
  0x132027d700105abc6d000e5392f5000d0c596c00132000c00012feb72a0010f78db200105627bb000dabea4f000cab8a76000cbca48600142480060009cb3f3c00152f1ae4000fa57cc80015b9724a000a2d6e01001291d81b000f1a3ad8000dd3014f00174a6c3800105983b5001281a895000dfc3b91001327a33e000e27e743000e4deca200115c06d000128e2df300154a971000137ab41e000fc95ee500119102fd000c1ee8b700111813d50013054807000ed20159000fb70c1d00130dfc260012ed27d50011277fe9000b2827870012293f90000ea3bd200015cd9a260012260aad00162e9033000b7ee28f001454723c001244e2d3000e8c60610014a07cfa00182a45ee00085b8ee40012a27ce6000ea2ab7f000dbae11d00102858c70015f2189f000f55eef900119e72e500150284a80011c1918f001266efdc00105627bb001184085a00196ebfd9000e263946000d1226d6001850c092,
  0xee62935000c83b003000ec94d3a001488aaf6000f67f393000f1ad734000f817394000ac7f4ed000e657078000e394f81000e525a3d001050a87f0005f088aa000f0a5980000eb48902000f4f853300093aa5270010cc302e00113da3ef000f4e4c7b000f4cecac00072ee6fd000c2775bf000cb43e950011efaeb1000d05efa6000ad8e7e6000e28839f000d4ca23f000dc25c84000e0d2e8a000c8cb25000108d2013000dc62dc3000d80daf90010ce7a870013048494000fe305fd000e241604001207599f00141e8b850006a181cb00135e4d68000f75b1a9000c98c269000ebf123500119410c9000d80daf90010916697000b13634f000dcdf758001186c7f8001060b0ee000c62666d000e6dd6690012791b8d000bd7e7f00012894b1300120647fd001052567c00154c6c24001177f841000c83b0030012e86c0c000c08013d000aefcf60001271ee54000c4626ce0014b78b8b000e777512,
  0x1686f9380015fc05760017cea80600186b5234001a270d4a0013e60c4700136ad2c6001850997b00151bdd920016b3dda20016262a420018b75cf20011f778460021d12dc8000c866fa1001c9b63ff00155dfb79001ac146080013792d3800146f79230013a0b97d0019084a900016072b050014d3a4130018ead23900146145c80018e468730013feefec00186276fe0017829d480015329df500155806f8001979490c0014a931190011615ef5001758edc100143eea910020464f72000fe6890f000f2e14860018485aa100192043ab0014f2ca670011960cf4001699e85c00176f5ff6001253162e001ae01e2e001702a7fe0014396b5500177a5e6e000d2d2dbd0013df06250011efaeb100151069d500162a22980010868f36001733369000171fab10001c20519500191dab24001793b758001237c1190017425475001c08587a0017ca1354001811624900126828940016b256bc001a66e0d8,
  0x18bd2a5c00189a59e00019fb88af0018568dfc001d529fcf00185de24c0017cad6c70019907eb4001568367e0014c28a03001b3a3530001669f62600195a49cf001a77acba000fa6675200176301af001cf21f070018a83f0d00138983d50013dff0af00183c98b6001766abd70016f314d4001cb9c6e0001945d3c5001bbc9bea0013ffda7600156acf05001bd0759800127d3afa0014d0bd5e000d92b87c0010ec19f50018ead239000da2c0eb0017de3b300016e8165c0020b7ea4b001476a65c0017f6f7be00191397360018ebbcc3001acdcb6600130b3c88000f77add4001b8e57b1001a97e4af00152d1eb90011c7ad27001e14da17001ba20a48000f2a6a5e001e5c9e510012e73354001b6c23910015f8d0930019a6065f0013baaec30011ebdd72001a57c2f300149d96450019adcff400129337ea001aac81d00017f8f3e900162c45da00141254550017d007d5001382f2f8001bfc214a,
  0x1caccc3d001929e25400160fdf24001278a648000b4095e70015d059c40011c897b100159c482100121c1dd600145a3fa60013e8f2fc0013431f6a0012ceec0b0018454cd500113a20de001d3a7f9d000f32a9380014f4786400181ab2c40018290d36001be98054001022d98b000ffe33fb000ca9b5620013a48abc001be8bce1001a6d238700107994930015b504af000cffd40e000a5ee71d00132c10d9001a300f97000fe37b420013a1a40700120d4e1f001269131f001945acae0011acf46e000dc989bd0019cca81a0013fec8d5001536481d000ed33a110010c662c4001ad742f8000cee92e7001980764500168e9bb60011dfa6420013a463a5000c69babd0016216e7900156f3ca000151c2bc000139ce83e0016e52fa70013d6791d0018b07de70015a831230012544ee60010c614960016a92d580016066792001466019100185f69320012219d120014d9717d0016b1ba60001461e224,
  0x1449e909000b262b5c000f47bb9e000c1e9a89000b82b3ce000fb42568000d9306aa000887137f0008303160000deb6faf000c4f9e60000f46a9fd000d33be9a000cba8144000a884876000ab505c9000d530c05000c6c05160011233964000e8e35750010239cfe000c25527d000bf7f8ce0008eb1758000c8fc01c00106a4f97000d01820b000d2a1ff1000c958d86000cb5c57b000ff223e200098528ff000fc762ba000f161b6b000cef082c000d441538000b3d39ed000ff902ed000b341089000ca016b90011845688000becd33f000c43dc75000ce4f43e000d9a0ccc000da77cb40009616df900076d5abc00095efc89000df0c7d4000cf1a0b3000ea172c7001379c994000f812566000e79230f000a886f8d000e8b9cee000cbdb627000c6f39f9000e151f360014d85fdc000ac13cf9000ea0883d0009446ae7000e064f7f0009924ab90009de557700090eab47000d67a926000dfd261b,
  0x1a0a314f00174e166000158b7c3f00156a59c00019553fd800144b21c1001241119400175d8273001b7cef730014c7bb1100188e97f5001b2c28ec0015c66ced001c73d7ba0011797f27001dada15b00138564680016ed6e81001004287c00144be534000ff2c03e00175c97e90019a6548d000e85cf8400173707cf001361824b001aeddc4400184069f50015f6863a001bc5c54e0019193d890012b8ef1b001bb2d62a00181273ea000f36c8a60012acdf020017cf4462001fe188260017c7f0120017e568690016b0cfd6001778fe9f001191512b00163f0de700141ed9b3000dfb781e000e1e2183001dce0067001d2b88cf0014e8dd90001b79937900195f53c600155a032300133c405f001273c3680018ae5aa5000f46a9fd001835e0c200195d579b0019d2003f001739ee84001669cf0f0010907c0d001b64f658001888a3740012ec8b79001c39aa7f0017395228001839d9180015299ba8,
  0x18985db500159d32ab0012dbbf970019cef27300137b77910016dc7b880017551c8200148156a6000d85bdd90013c203130013d1480f001494bb0f000f439c310014904d7400174d2bd6001842db65001744ecfc00149334290013805a710019a8028a00147238c10013f689fb001193c29b00175ff3e3000de77759001acf2b350013b752c900126f079f000f5aaac200109c16e10014dc0a040010fbad1f0015eb60ab0012c834180012701940000c17bb7e00123f8aae001a0ddb770012d72ae50014ebc4450018e7eb8400141a6c18001241adf00015ef80180010ded124001a82f960000c30ed51001434fdba0013cefdb6000f5bbc630013e4faa6000f8d5c96001639407d001053410600130261520015761bab00177469ed00168179fc0014957e82001830d6cb00111ef2e00013b02590001217620d00143d8ac20018ad97320012147b5800131417be00142a748700158539900015b5c822,
  0xedb2abd000d314d2a000e9f9db3000a5bb23a00092c4ab5000d0e5597000b97c634000bacb183000d8288f6000d465f90000a38e1be000e43636f0008b557b8000aacc6ef00095e602d000f25877e000c81177c000a58564000091b7ed3000bbdcb93000d1386a500097cea2500092d0e280005adf57e000c1326cc000b1eaff5000bdc558b000a788e35000c171f22000bc34acf0009092c0b000c91bc47000c6d8bfd0009c4fc8d0009fb7fa0000b57a478000c735966000d7bf81900098550160008f21d7a000dc2d1c900082cae4f000d3bfd7400053ca8d40007ea906800082e83630007844236000d546bd4000a1526b80007927591000ba4c0d7000a993b6f00098d67d9000c560826000b5b9cce0009323f36000c73ceab000cc00080000cd86ee0000ca2d657000bdd8e43000969acd3000c0d0b340009c4ae5f000b566bc0000aa943de000a0baf2600089ff724000d86331e0009e078b9,
  0x1acc1d6900207cf99c001aea0b050016b3b68b001d8b6d3b0018692ef2001cfd44960016974fd5001d46dde4001ad56de40014326533001e26b79a0013976902001720476c001416c1f0001b74fec7001592d08f001151a4b4001f2c96af001321fceb00193863dd00141b2f8b00193ad54d0015e06233001ddecc49001a39ae400013e48561001c7eaf1b0013ac2d3a001643f0c7001c235f6100115d8db70016cc24eb001b50804e0019280d400013efaaf0001c9dd56f0022c2bdea0011781f580012e55e40001ff4ec8f0018d263d9001539a4170019106253001c0c50d000182c1b020019c1345d00190e8d3f0012321ac6001a3ae6f8001a9ffc720020305282001bb14f440013b900c6001b4a64b6001865abe1001d09a2dd0017095ff20018c73e4a001bc6fe0600196ff891001e7d99b90017ea7260001469abb9001b25bf260019ef9fad000ff818630015c5f7a800205286a2001bea6ade,
  0x10f851250014af73c800175431f80012c7e5e90017536e8500177d45230018860aed0017f8095f00174477b70014066b5300123920e80010f89f5300103db95b0012db9880001672d15c0017cf9290001a358ed3001634f9f9001a7981ce0018b400f800152666c50019a51bd500158b5528001485eb5800155a03230015b8127b0018cdcf270018e860c9000dd9b943001679140b0010bc00a900160cf86f00173f46a90015c0edb10016b1451b0011f26e4f001b5d2cc3001b151a5b001346a27b00126393e2001ab387f20016e641480018ef18bd001553995d001b5ba5dd001acfeea8000e15464d0013c006e8001a28bb4700137534e20013e6f6d100195c1ee300172db754000d0e55970012bd0e880012d4e08c001e76e1c5001b8f695200162cbb1f0015ba5cd4001c6a873f0012b964600018974c14001705196e0016d6ae1e0015d00b96001996e87a0014169ad90016de509c0016d80ded,
  0xf238b530010296a68000a1ec561000ddd8a82001027bc6b000e78d4e1000e1a5044000df9f1380009f4a095000e217d7d000fc4a31c00102e2631000f8c720c001459a34a000b952dad000d1f4890000e05b32300115379c8001132091b001084930b0010fdf77800114f0c2d0013b8b2980009c15265001174c35e000fd96754000e5eb8840010927838000d5be73b00099c3791000e6fd294000d3c72b90010f56a700014095208000e8ad97b000c587996000f9c53640012bd359f000f7b7f13000c5a75c10010f9d80b000c21a855000cabd8a400127809ec000c989b5200116f44220006c64e72000b5a64160011512f6f00115a7fea00117055c30010997e5a0010fce5d7000e2fb0d8000f362c49000b3c9d91000b43caca000f9af395000e3a12f400109c650f00140bc378000e34bacf000d810210000f7d5427001223993d0009077e0e000e29bc57000df1d975000fcdcc80001152dd6c,
  0x16d41597001e55e65d00137eac74001c84cab3001cfd92c4001cbbc30b001490e9d0001d7f8439001c0f3785001bc1a5e10015ad1403001be93226001ae80eda001ed1e3510014d9234f00170a23650018bed859001d665266001e62b9e900157be9150014a734ee00105e8dac001acedd07001ccbcb7a001df9ac1900188c4d9c000fb2293d001a88518500181273eb001475e2e9001af557ab0014ecd5e6001873b825001c300bd60015397d000018b4eb820014d663b1001cf0e64f0016bf787600149d9645001b29694e001d73742000136c3295001bcca459001a14e199001aa5f0f30018a7065500192ddaaa001325ce2a001cf1f7f0001cc5d6f900186cd91a0019119b0b00143db1d9001fbd30c40019c553ca001dd0c00500182bf3eb000ec41c2c001aeddc440013834126001c2471020017a3e6de0016a5d15e001665134600128c31c80017df4cd10019bdd863001dd41bff00202ca85a,
  0xd33223e000e65e5bd000cacea45000ef2d5aa0011fb97b3000e3137be000d784df1001133de2f000db33e9f000be7c948000f7982e800124d96f2000c5608260018afba740008de1cb50015df026400108b4aff000f51815e000f2a1c300011ff1ac4000de55417000b27d9590011e01b87000ed116cf000fd82e9c00103c80a3000c2292df000f3393c3000f93c65c000cc57fbc000ee405f3000d2d54d400130aee5a000c09610c000d4b909e000dc2356d000e55b63700127e4c9b0011db1190000af3c7b600159eb9910014edc070000dd08fdf000d3f0b4000127ffa980012354fa9000ee2cd3b0011b7a4b8000ea51cef0012e2024600117ab7df000c36babb001073ee4000109734010011ffb720001236fda60010fa2639000fa926f0000f161b6b00134b372d0014a44e3900105fc664000e1657ee00148f3bd30011d284880014463ee100128e06dc00124f931d000f55046f00127bb414,
  0x13aaa65400184069f50013cc652f0015d69c7300157d97120017ee6ab60012214ee4001820320000139cc12700134c96fc0011526827001b7a56ec00184c2be00014a69892000fd82e9c0015630570001536e479001289c058001b569be60017a8064b0016860eae00168d14d0001e1aa781001523ce3e001bd00053000aa6ab57001ac4a20300186a67aa0017c1fb910013834126000dade67a0015091585001d4a39de001c7d28350016a1d908001513508a00110cee46001c3e181a0017e233860015447b78001f18bd010014d10b8c00167b10360018118960000f20cbb5001ca6fed3000ec023d600185443a3001f968f090016b31a2f0013f74d6e001617a8b90019f2fba700118b35930015d0a7f20017d0a4310019377953001a502075000f81e8d9000fd87cca0019b8a755001976feb300161ab685001ad79126001dbc98290018ac3763001899e49b001693f3db001a380043001439443e,
  0x113a20de00152de22c000d47984800107a30ef0019fcc16700146e406b000f8804710017bf630a00183e6dca000e37efb200154f2bc200153eae0e00113f79030014fb7e86000eaf09c600145cb11600151f60a30010ff09190017a9db5f00145c62e80013dcbbcc0017a3e6de001da11bfd000f96ad11001332c8cd0014c4ad460013cc3e180017c8172900107c7b48001368fdb2001767e48f000d0ca79a0018e468730018afba74000f249cf4000e2b1c2600191fa74f001f5a3e8c001610c9ae0015e879f60013a2dcbf00159f55ed0012d507a3001869560900158783e90015f5c2c70011694fa100107c06030019ba0724001bd9ed2a001711ecfa001b0e143900184d64980010a7638700136490170015fb42030012444677001326b8b4000f94148a0012b5ba38001c1b95cc0016ec35c9000eed084000193359e6001553995d00140a8ac000116e0b6a0011de4673001abb9fb500148f8a01,
  0x10b96821000f7255af000d974d2e000fdd117c000bef92dd000df11602000d5dbc4f000aae26be000e99f760000d9dde0b000aed8507000a18a9c90006fd6de1000f5be37a000b929526000fd06507000aedac1e000a9fa535000c56f2b0000c2e54ca000ce409b4000d463879000ad8e7e6000f734039000dbc8f1b000fd9dc990011471b8100096d7e120010e0f466000d6befaa000a973f44000b664d18000eb96be2000acb02b9000ad60131000d6cb31d000c6993a60010929f4f000b0a39eb000b8636df0010ffa575000b479c09000b339b44000799a2ca0009aeb16f000adbce9b000e8b4ec000112e10c5000f0241bd000b3f36180010fae9ac000937e589000a117c90000bd59d97000f05015b000a58cb85000a3a8fbb000bca9f1f000f01a561000f3ee068000718269a000f865674000a392fec000d2f9f2d000f66e1f2000fd213040009d3cc44000794238e000d985ecf000f92dbd2,
  0x198818c3000f36efbc000df3122d0014f9825b00128ddfc50015c73060000d9837b8000d8dae850012821dda0013615b340014360f5b00153424db00055eb5dd00132b264f000e5f06b20016189343001270194000145f97cb00110328860018af6c46000f8dd1db000e8d99190012edc431000f046500001114def2001680dda000159149a9000d1b503a000c18f436001196d067000d8a79a2001168b3450018c36d0b001474f85f00132f1ea50011c402ff0019804f2e001557dfe10013e597020015b68b9500188dfb99000df11602000fec084a001043fc0a000befb9f40014ad9eb4000e516fb3000d094ba00019f1c2ef0012f14742001932212e001999cf2f00167f56ba00151cef3300126f7ce4001431a1c0001751c08800130e4a5400106b130a00191a9d58001b870361001263e21000103de0720017cf1d4b00104051e2000e809e760016e9eb70000a2184ff001989034d00102c2a06,
  0xa093db600117930f900100030260012e362150013aacd6b000ebaa49a000d0468c0000f58d5ae00104a65d0000cb4b3da000f605115000eb796ce00101b370d001255aeb5000dd068c80010f62de300133b2ebe00109ba19c00151610280015e7dd9a001035a198000eacbf6d001468e84700138b0abb001135b3430012dc830a0014186fed0012ea412000129e36620012a8987e0012d52eba000eabd4e30013ebb29a001020dd6000103c32750010e38ced001184085a001aefff860010e3b4040015a4ae120016a5aa470014da0dd90013a35204001050a87f0013b1faa4000f87b643000fc231ac00100e638100167d5a8f000ce1e6720010d447f100126568f6000e665b02000f845a49000e21cbab001332055a0011f15cae0017cd212000142d825300159170c0000ee05bcb0010ae90c000143524d10018166c40000c9147020013dc4687000f7abba0000fd659880012a0328d0010f59187,
  0x12d024c3000a4195dd000c8e39360010413c6c0010693df600109697a500126dcee7000c8efca9000bf07d67000f36c8a5000e06015100106e47ed0009caf10e00109befca000cdf4deb0011585ca8000c0bf993000f46f82b00108bc0440016b676290012348c36001085cbc4001352163800140f6da0000e81d72e000948150f00137dc1ea0013096774000db0a6180011f15cae000cba0bff001246defe00177e56c4000f795bd1000ec666850013dbf85900131465ec0012024fa70013805a71001192b0fa001502367a0012415fc2000ab442560011316cbf000de3f448000d23dd42000b3941970013d407ad0017f745ec000b80425e0013a2dcbf00116e599800102bdbd8000f8ce751000f27f8ee000db5b00f00110747f3000e6c9db1000fc454ee000e1a292d0014d467860013137b62000ec7c654001b097f870014f2ca67001183e1430012ed7603000cfb8d8a00104582f0000c45152d,
  0xefd85f4000bca50f1000b8944ab000eb59aa3000e547d7f0014c9b73c0012a1b973000faafc04000f384f8b001076fc0c000f2adfa300112c89df000f43ea5f000ceeb9fe000d4c2cfa000c9eb6ea0011accd57000cffd40e00144fdd8a0012e362150014f9f7a1000eed2f5700127d6211001394d07b0010b4ac58000e1126e00011a32eae000f96ad110011d6a3f50014dbe2ed00121e4118000fff1e8500137fbe15000a469fd4000b675eb90012033a31000ff902ed0017453b2a0010f5dfb500152f1ae4001150e1410012ddbbc20016107b8000112adbe2000b004d14001105c10d0011bf6e4d0010337e560014aed76c000e4b05ed000c16349800117909e2000f6a3dec000d7da616000df7a6df000c05b6e40012625b2a00184e9d50000f513330000e3a8839000eb3eca6001380f6cd000d3d5d4300144ccfbe0011a3a3f300144f68450011f41c4c000cc2c01e001010117e001324bc89,
  0xb530fc6000af85c68000b3b8bf000102fd42e000ba07a53000f76ea61000f0612fc000c29e72f000e108a84000aa39d8b0010f989dd000d9689bb0008be0bd7000f57eb24000cbf6424000d371a94000a35d3f2000d87ba04000eda40330014f4514e00129868f80009323f36000d6893b0000d70f9a1000c9d3004000dee0836000bcb629200119410c9000b3c9d91000ed0c8a1000d865a350010b76bf6001026f8f8000b8a2f35000a4518ee000e7aa9f5001101a1a00011390f3d000d50737e001382a4ca0013cc652f000dab9c2100127e4c9b000cd0a54b000b0d95e50010997e5a0009e86965000fb537090011c53bb7000accb0b600088405b3000f991e81001088644a000e77c340000bb5dae7000f8f0a93000aff145c000fa9ea630012219d12000dbcdd480014f4eda9000d1d4c65000ce430cb00158f9bac00108b23e8000c24b621000e6f5d4f000e2e9f370010cd8ffd000d12ea49,
  0x200bd40900177a5e6e00174673e200177442d6001705dce10017af81b20015d2a41d000bc76a3c0015db31250016789ec6000ca40f0f001146f46a00129b017f0018f1b1440012fd7e72000e59ae8d00143e9c630015a65c0f0019ffcf3400168ffb850016a35fee001687204f00138dca5900176328c6001975299f001264575500105c43530014857613001607c7610017e8eb7a00165335c30014df8d150016cd368c0017680ba600150459bc00178360bb001addacbe0017606928000fcdcc800014d21d2d001ec536dc0010698c24000eff33f100120adcaf0014725fd8001545db470010576073000ef7dfa1000fe1cd450015ae4cbb001c5ffe0c0018249f9b0015cd730f0016f7f7b4001674cd8700176ec39a001bfac17b00189eee920014a511ac00194ba12f001aba8e1400148ca34c001d3575a60018e3f32e0013e91a13001332538800156bb98f000e89a0c3001a3ae6f80016e704bb,
  0xca239fb0011764a44000d4e77530010276e3d000d5b71f60010dd4a3e000dff978b000f8d357f000e9f769c000dcdd0410012a53c84000cc6915d000a72e7e2000e989791000e30261d000e027e40000ca239fb00127794a80013f26a8e000e558f20001286b28c000a4bd0e2001301c4f6000b15ada8000ea56b1d0009832cd4000bd5ebc500106593ce0011b3854b0010090b5c0010d1d681000d0ca79a000d0b47cb000dd5e804000b17348e000cf571f200120e38a90012baeb460008cd77ea000bf6e72d000ff72dd9000f314969001413b4240010569d000010fc97a9001219d37d000b61b8660011a52ad9000e8c6061000c25a0ab000dac116600132558e5000ff83f7a000c263d07000a6f64d1000e4957f00010bcc41b0010d272dd000fa13644000bc2392e0012704057000d0b95f90011d1e82c00122631c4000effa9360011eca0e500105d54f4000d70362e0010ded124000e0e1914,
  0x1c8d57bb0018b02fb90012900307001841547f0016e15e680016ca76ee000f2168110014fe3e2400116641d5001720e3c80012b173b400108248b2001363a58d001b2fabfd001758787c0013d5b5aa000d3e20b70018cb5db70015d1927c00171521dd0012990554000f98822500142b5f1100142a748700195d30840010429c3b0013c251410012f62a220011842f71001475e2e900115cf15a0010dcade20011cb574f00120a676a0014f1b8c600145b785e0012830864001114def2001935a43f0010ea930f001306f6040016c2d47000110bb58e001a3a4a9c001474d148001203fda40014cc9df10011a180b100152e5771001640469f0016bb31f20016273be30014b7b2a20010dbea6f001900cf29000ea7dc8d0014eed2110014240ac10013425bf7001417ac7a0015bc0ad100151a56ac0017df4cd10015c422940015f5266b0016ab026c001bc43e6800123cf2270013d78abe0017c57ea2,
  0xbe5cd1d000c0939f500062eae3b00063ba8de000bc10076000b46b17f000895bc1f000e5e1c28000acadba20007fe6a16000ae1c31c000de57b2e000c5fa6cf000dfe85ea0008e26339000efcc2820009bf563a0007c946d2000bea88e600119c76ba000cf6d1c10009f4797e000fc762ba000da35d47000ed499e0000e3185ec000d2c6a4a000b6a939c000c96ed55000968e96000088c92bb00098528ff000e449c270009bdcf540008b5ccfd000a2f9143000980461f000d3f596e0011b7568a000a56f671001054ef03000f68de1d000cbcf2b40008ed3a9a000b7012d8000b690cb60009b82901000f73b57e000f89b26e000e601853000d2d7beb0007d3f71c000f6b2876000b572f33000d7ce2a3000aa6d26e000db1698b00109eaf68000d629f2f000d7392280011e54c95000a61588d000c45635b00108a60750010bf0e74000edadc8f000c9fefa2000cd27a5f000cac26d2000da9ee24,
  0x1068053e0011f9c29f000b3b8bf0000f0fffd30010208f32000d96ff00000e3e5978000a051e49000be669790009cee96400072128e7000f6c1300000a7a63490011ee27cb000a191f0f001038af64000e5e6a56000e47a9f3000d4f61dd000c766732000c2467f3000e591231001133de2f000f063a13000f561610000f320cdc000b72361a000e134a220013c73421000d3c248b0010a5dca1000b38570d0011677a8d000dffbea2000c916e19000f3bd29c000df3fcb7000cabd8a4000e26d5a2000f1e815c0014a2c75300097064c7000c9c93a8000c005ebf000fcdcc80000c8d4eac00106210bd0006eec541000d63d7e70010eeb27c0010660913000fd3e818000ee84c77000d59eb10000efe979500139a76ce001502abbf000ebd160a001090a3240012274365000af7e723001277467900123a80b70011f1f90a000dc7b4a9000e2aa6e1000d7d57e8000c3ed27e000f9e76a600138e1887,
  0x167a73da000e8c6061000f898b570012bbfce700108b721600110d8aa2000e87cbaf00112a669d0008e9dea00011054bc800166959ca00190e3f1100109fe8200010dbc3590009a6729500140cae0200101a256c00132383d10012502f79001829827b001672aa4500154390ee001b8778a600100316db0012e5fa9c00113b80ad001899966d000d61b4a50011277fe8000f39fd88000fe37b42001123aea90018b168710012ecb29000101b370d00158c8de000111f8f3c0016e9762b000fe465cc000ef8f14200190da2b5000d7d57e8001153a0df000e60dbc6000e309b620014b25a7d000ce086a30013956cd7001a398729000befe10b00182c90470014b2cfc20018a5cd9d000f5ad1d900105a9556000c4451ba00155dd4620014d94a660013d1e46b001102da58001c68d94200118b83c1001444b7fb001505444600151faed1001061c28f00104efa82000f3876a200123fd8dc0014203982,
  0x165a14ce00115a0aa500132c10d900177b48f800135d89f500100da00e0015b10c590014a5fc36000b8c2b60000f53084400130dd50f0010de5bdf00139a9de6000cc6df8b000fb361f500107bdeec0010e75e2c00123aa7ce001291d81b001774df3200140580c900182c90470014fa6ce500157c8571000f7f77690017243fc20016d2dcdf00106aebf3000be7f05f00108f4355000e6ff9ab000f38015d001419f6d3001261e5e500123920e80011bd4b0b00144c5a7900197fd9e90011f4dfbf001172a01c0018e72811001427dc00001235c4ee0013a6d51500104adb150016dc2d5a000edd4dff000f72a3dd001d0d9b33000ad564d50017f7bb31001210f847001937c781000ab6176a000e927bf9000f9aa56700194e39b600162f53a60013e744ff0013a8f85700147c4caf000e6ec0f30014afe90d00155ebeec00137f21b90014d4406f001467d6a5001398efe8000df02b780013369a0c,
  0x11722ad7000c4ba60a000f5af8f0000eed2f57000becac28000c25044f000ac7f4ed0011744e190009064556000d07c4ba000f3df5de000bdf152a000d8288f6000cc04eae000ac7cdd6000fe5293f000e51489c0012d9ea830012029dd50011c1dfbd000f59c038000fc20a95000f64496b000637d79f000ad899b800147fcfc00012c993e6000ca2af40000bf33d05000a66d7c90009fd54b4000cafd0fa00109e3a23000ece0903000db9814e000cec96bc001013bba6001320c433001097d05d000bcb1464000f635ee10009c4ae5f000f8e4720000e1e2183000e98224c00144f8f5c0008001813000de134aa0012d18492000a442e640010b80852000fc31c360012002c65000e0c922e000b9aace9000bb2f4320011b77da1000ef9dbcc00117b2d24000ea0fd82001044e694000d34820d000e07d665000fba6817000b169832000d8b15fe000ead0d9b000bb82540000dbf4eb8001102b341,
  0xdb6c1b000108a878c000b86ac24001037c4da000b62a2f00010b7930d000d1386a5000c119fe600093eebab000d8ee73d00131a5a6e000c66d408000a92d1a90010204104000ca08bfe000ba02c25000d3f3257000e8beb1c001162e5db000e54a496000d1e851d00073b1e2d000ed5363c000d64e988001139d2b0000a96c9ff000838703a000a97dba000126b3660000f34f391000e70e435000a29eaf00008ef0fae000b2c9522000b05570b000aabdc65000cfbdbb8000f19ecaa000b2e914d000a8cdd28000ddc9ff8000aebfe2100110216e5000e66f75e000a2d6e01000fa9c34c000e3a12f400116d20e0000e1286af000b4578c7000b102e6c000e8c394a000dd0de0d000dcd5afc000f92b4bb000877f59a000a311829000fe4db11000d2e8d8c000e9d535a00136b20f4000b535df4000b8a7d630010bc75ed000da0014d001148a267000ebc0469000c768e49000da299d4000b35e59d,
  0x9e13c2c0007d704e80007b7423800080ee7ca000673b2d70008b3d0d200044684000008e1edf400059931460007e07c7b0009bd81260003ff5c220005c21d5a0007f4cb6d00087bc6d90006c3198f0003f45daa00076171ba00096df35700087360e80009cced3900038449b800059ab82c0004c1e4980007a145480005ad320b0002d4623800068f07ec0007a89998000797315a00085ffc7f0003c13691000721c543000647b8f7000568c9cb0004ddd6090005ad320b000950a2170006ee28e50004feaa5a00074d49de000682a9a50004c60405000705105f0005aac09b00092fcdc600061bbf1700087e5f6000070f244d0008a6880100069598c900067f74c20009365ea3000865c9e90007a7d62500062759eb0006ad1c9f000780bf2500076a25d90006cda2c2000b3ac87d00043bd3b60007e622cd00076b85a800094b7109000713e0160007b9b3a80007bd5dd000069ffae50004af1c8b,
  0x1db2360d00162ae60b0018705c2b00191964a00018b1415a001a559fb1001595b7440016d80ded000ec15c8f001ad3bfe7001790a98c001c124551001d29175f0019198bb700116222680013d455db0018cc6f58001ced633e001b4b9d6e0014714e3700178ead6100171bb2ba0015f1f18800185bbf0a001fe70762001840910c001317e8fd00184721e90015ee958e00115cca4300130f5bf50013b6dd8400120b51f400175cbf00001304abab001d8ea21e0012ed27d5001784e7a100135300c200122e97b5001abfbf22001705b5ca00165ad8410015faa5a70015a71f820016c1e9e600116e80af000e274ae7000f96d42800174f2801001d1760f30012fae5eb001ca4b47a00135a7c29001b3292b200184721e9001cd4f4de0014d9989400125d513300158d786a00215fba0700112499330023010a92001667d2e400185247780016d2196c00178c63080014457b6e0014d3a413001a5949d9,
  0x160fb80d001561577300119a054a000f83bded00115f149c0014e1d76e0010ded12400106d847b0011738aa6001370c7470011b1b037000e07d66500139aec13000f6fbd280011ca1e97000fc3b8920014365d8900143acb2400184b686d000e5dcdfa0013508f52000f7e3eb100156c07bd00114630f70015680f67000f3912fe000dfa667d0014d9717d0015e1e919000f7c4286000d3ce7fe000e94510d000e4d775d0015c7ccbc000e6c286c00122e97b50013af89340011f8b0fe000d34820d000c3c12e000150f7f4b0016f0ca7b001607a04a00116b99fa001619f3120012e5d385000d6908f50011b18920000d22f2b80011f57c1b00197577cd0013bf437500135f8620000e32978d0014e5cfc400131a3356001dd15c6100152be601000cca146e000d4e9e6a00119178420010a0f9c1001b74626b0013ac2d3a000ce20d89001936b5e00012b0fe6f000f912dd5001128b8a0001729befe,
  0xe5540f2000caf82cc000ce5dec800070e60da0008baafdd000ca016b9000c1ec1a1000920d6f8000918bf35000b8a081e0009c60e2e00088e67cf000c1aa233000c80c94e000af5eaf800095c64020008842cca00080bb2e7000b968d7c000a252f27000e2a0a8500089966470009bd32f80006aea38500091e3e71000b6d533a000762aa72000c6f882700088fc79e000918bf35000a0c99b00007c240b0000af43cfb000b0b4b8c000b35be86000a37d01d000a9d81f3000a3697650008e8098c0009c523a4000e449c27000b5dc0100009a2a156000a344d0c000af946f2000bad4ddf00058de4a0000a2d46ea0006e15559000b71c0d5000a2be71b000a7112ce000ff18786000c919530000b5b2789000abd92d1000d9f16c3000be4bb7c0009911201000a587d57001070e07400065353cb000f4103aa000a3ab6d2000ba843e8000acf493d0008ec5010000943ce8b000ac275b1000c395342,
  0x8f6b22c000956bdaf000716789d0005fc71ac0007a564b50009c8cdcd0006f4b9c2000a7fe28500073b45440007b6a5dc0009c80a5900068bfa2000083a6c65000991ae5d000623619500086f68920005eba5ca00079c3b51000a025eab000b7dd0ee00083cb6be00043fa4f50007e6bf290006eca1ff0008c64ab1000829796c0004e50342000930df670005d1feb20005d5cff10008150362000791b21e000a23a8410005e143ae0005d5cff1000885dac70007b98c910007029eef0008f3a46000050cb69e0006764b5e000d69572300099cd3ec0008eec18000090e84300007ff7bb7000920afe1000896587b0007234c29000bd045720007f47d3f000abb2161000690dd000008bb4c390009605c580007fa71c0000a4b5b9d0006460afa0005fbd550000537c5f400094f90760006c27d33000ba6bd0200084aea19000acf493d0009a364c90009e2c312000c7ad4cd000a92d1a90008543a94,
  0x1ac825130017958c6c0014544b250017da9108001821b8e7001a3567bc000db7fa6800104fbdf500167eba5e0013c006e80010f654fa001628749b000ca43626001f323d02000e26605d001a965dc900134fcbdf0017794ccd001123607b001b79937900172fda960012dbe6ae00166eb1ef0013d5dcc1001afd6f6e00109ab712001a85e01500117251ee0013ddcd6d0017b54f1c000f7cb7cb001676546d001798e866000f9c05360014dd90ea0018b1b69f00187e41580012b5e14f0017af0c6d0013541263001af4460a0016ed6e810015a3272c001151f2e2001492e5fb00136a366a00172e7ac700116dbd3c0015c0edb100177c5a990017c8b38500156a80d70012aedb2d00142bd45600133eb1cf00124b25820017c35b6000161908880017e8eb7a00190f50b20018b98034001688801e0018306186001a44fae60017ffabdd001a188bc1001ed3df7c000f7d05f9001b1bd24f001837197a,
  0x184b1a3f00149be84800195d30840017f7941b0019f6f3fd0019573c0300120620e600150284a800112b9f550012c6fb5f0016cf59ce001439e09a001a51f589001fc7e10e001005fd900012e44c9f001405329b001b35a07e0015dbf498001648103400178bedc3001a331d63001a96abf7001df5b3c3001c42accc0014334fbd001a4fab30001acda44f001b018edb001749f6f3001a2b53ce001836a4350012f6030b001529e9d60016e5f31a001c78e1b100187342e0001b1b5d0a00171ec0860017f0dc26001ea7222900169553aa00190871a7001500af940019c070ea00170eb81700197ccc1d001164e206001a814b6300194d4f2c001bf4309e001c9288c900188f0d3a001436d2ce0013370f5100174b2fab001cc4772a001ad6586e0017ec6e8b00168bb5010013a9bbca0017a0159f001c229bee001c539fc500135152c5001c9632f100188aedcd0014e9c81a0013594371001b870361,
  0x19639a4a0012a6270e001345df09001358f543000c1b65a60015bfb4f9000d9af7560012e9a4c400138a2031001121b27e0010bd3960000f05ebe5000f3e6b2300158e62f4000f53a4a00016cdf9ff000faad4ed0015db0a0e001694de650019b2d9eb0017c83e40000ba0c88100109efd96000aef0bed00144d933100144d1dec0015e8c824000f25d5ac00126a9a04000b7915250008ef84f300116382370015939402000d20331a00119066a10013c6e5f30016200eaa00146c44400014f0a72500112b02f9001830889d0011efd5c800126f7ce4000f149485000d6d014b0016896aa8000f0688410011c1b8a60012153ecb000fefb27200155260a5000f305edf001250a4be0017baa741001159473200140f46890017fdd6c90012c2b4db001459ca610014a203e00013646900000f11117400172fb37f0016d96dbc000fe3c970001164baef001665afa20014415c010019d5aa6700102e2631,
  0xb357058000b9491520009e97b06000f2a917500116f4422000eb6852d000ba22850000c8f4ad7000aecc194000c4edaed000f3da7b0000f2f4d3e000a1798280014046f28000677ab2d0011186203000e634d36000e3b72c3000d1757e40012c6ad31000bc6cde00007dd95c5000cea737a000e8a3d1f0011327e60000b2a98f7000b5eaa9a000e65e5bd000fa555b1000e794a26000d81ec9a000f109c2f000a5cc3db000cbfd969000c61a2fa000db8217f001004287c000de04a2000106a4f970008071e35000fa4e06c0013674fb5000fbb79b80009c71fcf0010a16f06000c232f3b000f181796000cebac32000b50c56d000c3cfd6a000cd3b317000a4df424000c7bbf5700097a78b5000e0d55a10008d51a68000b80b7a3000f661e7f000fbd27b500114a777b000f15cd3d000e2e7820000f3568d600110a7cd6000dda07710012c0b8b00010553d310008df2e56000ce9d71e0013ce132c,
  0xa246bb50007daaf10000b3102bd0006135926000e16a61c000bda8077000afd1831000e285c880008b86584000b18e28b000f6533f5000d4e503c000ef175db00117c17ae00067735e8000c3e0f0b000ced8146000e469852000f47e2b5000ba1b30b000c7cd0f8000875d258000bbc1d96000ccd4951000ec37fd0000de3f448000ac18b27000a7affa5000cd38c000007e0073500090f47a300090d99a60009fabc2d000919d0d6000b8a2f35000bbe8f06000b5d4acb001085a4ac000f1fe12b0006cae324000e3b99da0010bee75d000e2b6a54000a613176000c309f23000edbee30000a067e18000c813e93000c27eb04000e3be80800105d06c6000a4bf7f9000ca79220000c2f8d82000c42f1eb000b77672800104a3eb9000f76ea61000818ad8a000c50b001000ccbe982000abafa4a000e8cd5a6000dea36f7000cee44b900101df6ab000b41595a000e7ef079000bf8bc41000d47e676]

private theorem full412Jac_det : ((z412Jacobian full412).submatrix (fun i : Fin 70 => Fin.ofNat 70 (full412JacRows i.val)) (fun j : Fin 70 => Fin.ofNat 168 (full412JacCols j.val))).det ≠ 0 := by
  let entry (i j : ℕ) := jac412Entry full412 (full412JacRows i % 70) (full412JacCols j % 168)
  have h : packedOK 70 entry full412JacB full412JacP = true := by decide +kernel
  have H := det_ne_zero_of_zmod_right_inv _ _ (packed_right_inverse (by decide) h)
  rw [← RingHom.map_det] at H
  exact fun he => H (by change (Int.castRingHom ℚ) ((z412Jacobian full412).submatrix (fun i : Fin 70 => Fin.ofNat 70 (full412JacRows i.val)) (fun j : Fin 70 => Fin.ofNat 168 (full412JacCols j.val))).det = 0; rw [he, map_zero])

private theorem rank_of_integral_minor {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (r : Fin n → Fin n) (c : Fin n → Fin m) (hd : (A.submatrix r c).det ≠ 0) :
    (A.map (Int.castRingHom ℚ)).rank = n := by
  apply le_antisymm (rank_le_height _)
  have h := rank_submatrix_le (A.map (Int.castRingHom ℚ)) r c
  have H : (((A.map (Int.castRingHom ℚ)).submatrix r c).det ≠ 0) := by
    change ((Int.castRingHom ℚ).mapMatrix (A.submatrix r c)).det ≠ 0
    rw [← RingHom.map_det]
    change (((A.submatrix r c).det : ℤ) : ℚ) ≠ 0
    exact_mod_cast hd
  simpa only [rank_of_det_ne_zero H,Fintype.card_fin] using h

theorem full412Jac_rank : ((z412Jacobian full412).map (Int.castRingHom ℚ)).rank = 70 :=
  rank_of_integral_minor _ _ _ full412Jac_det
private def full412UnfoldRows : Array ℕ := #[1,0,3,2,6,7,4,5]
private def full412UnfoldCols : Array ℕ := #[0,1,2,3,4,5,6,7]
private def full412UnfoldB : ℕ → ℕ :=
  lookupTable%[
  0xd080000000d07000000000000000000000000001a0f000000000000000000000000001a0f,
  0x1a0f000000000000000000000000001a0f00000000000000000d080000000d080000000000,
  0x1a0f000000000000000000000000001a1000000000000000000d080000000d080000000000,
  0xd080000000d08000000000000000000000000001a0f000000000000000000000000001a0f,
  0xd07000000000000000000000000000d0800000000000000001a0f0000001a100000000000,
  0x1a1000000027160000000d080000000d080000001a0f0000001a0f0000000d08,
  0x1a0f0000001a0f000000000000000000000000000d07000000000000000000000000000d08,
  0x10000000000000000000000000000000000000000000000000000000000000000000000]
private def full412UnfoldP : ℕ → ℕ :=
  lookupTable%[
  0x3fac7700003faa059000000000000000000000007f5199b000000000000000000000007f5199c,
  0x27170000000000000000000000000027170000000000000000271700000027180000000000,
  0x1fd63b8000000000000000000000001fd8acf00000000000003faa05a0003fac7700000000000,
  0x5f7dcfa0005f7dcfa000000000000000000000005f7b5e4000000000000000000000005f7dcfa,
  0x3faa059000000000000000000000003faa05a00000000000001fd63b80001fd63b80000000000,
  0x5f7dcfa0005f7dcfa0005f7b5e40005f7dcfa0005f7dcfa0005f7dcfa0005f7dcfa0005f7dcfa,
  0x1fd63b80001fd3ca2000000000000000000000003faa059000000000000000000000003faa059,
  0x10000000000000000000000000000000000000000000000000000000000000000000000]

theorem full412Unfold_rank : ((z412ParticleUnfolding full412).map (Int.castRingHom ℚ)).rank = 8 := by
  apply le_antisymm (Matrix.rank_le_height _)
  apply rank_lower_of_packed (z412ParticleUnfolding full412)
    (fun i : Fin 8 => Fin.ofNat 8 (full412UnfoldRows[i.val]!))
    (fun j : Fin 8 => Fin.ofNat 48 (full412UnfoldCols[j.val]!))
    (fun i j => unfold412Entry full412 (full412UnfoldRows[i]! % 8) (full412UnfoldCols[j]! % 48))
    (fun _ _ => rfl) (by decide) full412UnfoldB full412UnfoldP
  decide +kernel

theorem full412_quadrics_zero : ∀ i : Fin 70, z412Quadrics full412 i = 0 := by
  have h : allBelow (fun i => z412Quadrics full412 (Fin.ofNat 70 i) == 0) 70 = true := by
    decide +kernel
  intro i
  simpa [Fin.ofNat, Nat.mod_eq_of_lt i.isLt] using (beq_iff_eq.mp (allBelow_iff.mp h i i.isLt))
private def v7point412Data : ℕ :=
  0x88888888888888888968888868888888888888876898888888a788578898d98789868498e8a7c8b9a798889889878888789887889887888888788888888889787888888798988898888788887798789888888887
def v7point412 (i : ℕ) : ℤ :=
  (((v7point412Data >>> (4*(i%168))) % 16 : ℕ) : ℤ) - 8
private def v7point412JacRows (i : ℕ) : ℕ :=
  if i < 70 then (lookupTable%[
  0, 1, 3, 5, 2, 15, 8, 7, 6, 9, 16, 35, 13, 17, 19, 36, 37, 18, 20, 22, 39, 21, 25, 45, 24, 55, 29, 38, 28,
  26, 12, 42, 32, 40, 10, 46, 51, 34, 48, 56, 41, 31, 58, 43, 44, 23, 11, 61, 65, 49, 4, 50, 52, 53, 54, 14,
  30, 57, 33, 59, 60, 47, 62, 63, 64, 27, 67, 68, 66, 69]) i else 0
private def v7point412JacCols (i : ℕ) : ℕ :=
  if i < 70 then (lookupTable%[
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28,
  30, 31, 32, 34, 35, 36, 37, 38, 40, 41, 42, 45, 46, 47, 49, 52, 54, 55, 57, 58, 62, 68, 73, 77, 80, 82, 83,
  90, 96, 101, 105, 108, 110, 111, 124, 133, 136, 138, 157, 161, 167]) i else 0
private def v7point412JacB : ℕ → ℕ :=
  lookupTable%[
  0xfc6000000209400000000000000000000000000000000000000000000000d100000000ee70000000000000000209e0000000d010000000000000000271200000006970000001a0f000000068100000000000000000d0600000020900000002529000000138300000000000000000000000000139d0000000000000000139d0000001cc8000000000000000013880000000d0b000000000500000000000000000cfd000000270b0000001a160000001a16000000000000000000020000001a0c000000138d0000001a000000001a00000000000000000019fd0000001a160000000d000000000d0b0000000d0b0000001a20,
  0x11a10000000c0b000000000000000000000000000000000000000000000016c50000000d7f00000000000000001da20000000ef80000000000000000167a000000096c0000000e550000000a6e000000000000000018c20000000efc000000170400000000fd0000000000000000000000000008bf000000000000000026150000001cc300000000000000000fa6000000091d0000000dac0000000000000000248100000007dd000000123b000000123a000000000000000003e70000001dfa0000001774000000068c0000001a1400000000000000001c0c000000123a0000000346000000091d000000091d000000067a,
  0x15bc0000001721000000000000000000000000000000000000000000000023d5000000129d000000000000000024ce0000000c6300000000000000001c580000000246000000247c00000018c2000000000000000016270000001fed00000026b900000020400000000000000000000000000006d60000000000000000109d0000000c9f00000000000000001b5d0000000e5500000001f40000000000000000123f00000017740000001caa0000001caa00000000000000000bba00000018c20000000bba00000020930000000d09000000000000000012e60000001caa00000023d50000000e550000000e550000002092,
  0x6050000000342000000000000000000000000000000000000000000000020980000000ee6000000000000000016d6000000208e00000000000000001d4e00000010550000001a0f0000001a0d00000000000000000d06000000209100000025300000001d4c0000000000000000000000000009d200000000000000001d5b0000001309000000000000000027140000000d0a000000138f00000000000000000cff000000270f0000001a140000001a14000000000000000000030000001a0d00000000010000001a070000001a06000000000000000006770000001a14000000208f0000000d0a0000000d0a0000001a1b,
  0x8fd0000002382000000000000000000000000000000000000000000000003430000000ee4000000000000000015d40000001ab500000000000000001e4b0000001145000000029b0000000e55000000000000000010f0000000072a00000005f40000001a63000000000000000000000000000cb7000000000000000002f0000000121600000000000000000bba00000018c20000002523000000000000000014d80000000fa30000000a6d0000000a6d00000000000000001b5d0000000e550000001b5d00000006840000001a0e000000000000000014310000000a6d000000034200000018c200000018c20000000685,
  0x55800000011e8000000000000000000000000000000000000000000000016c6000000253b0000000000000000082400000016c7000000000000000004e10000001ef00000001a0f00000006850000000000000000209300000003410000000ee80000001871000000000000000000000000000e9e0000000000000000186300000025f30000000000000000138e000000209200000009c400000000000000000d0b00000000090000001a0d0000001a0d000000000000000013890000000685000000138b000000068d0000001a12000000000000000010500000001a0d00000016d200000020920000002092000000067e,
  0xa1d0000000f0b000000051a00000007ec0000001d6d00000024e5000000138e000000170c000000218b0000001f9600000011be000000001a000000251900000010250000000e3a000000003400000000000000000000000000061b00000010be00000008ab00000000000000000000000000000000000021950000000b6f000000103e0000000000000000000000000000000000000000000000000000000010090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001625000000097b00000000000000001bf700000000000000000000000000081f00000000000000000000000000000000000010f300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002081000000000000000000000000000000000000000000000000000000000000,
  0x26df000000162500000000000000000000000000000000000000000000001a07000000183400000000000000000e4d00000021d900000000000000001f4400000018c100000018c10000001cad000000000000000021e20000000e54000000117d00000003e800000000000000000000000000231b0000000000000000232e000000120f000000000000000017790000000a6a0000000f9f000000000000000002a50000001f5600000014d400000014d400000000000000000fa00000001cad0000000fa30000000d070000000d05000000000000000014e700000014d40000001a0f0000000a6a0000000a6a0000000cfb,
  0x1131000000261d00000000000000000000000000000000000000000000001d5100000019200000000000000000109c00000001f900000000000000000cb600000002ea000000252300000003e900000000000000001f460000001f4700000011e40000000ac2000000000000000000000000001c570000000000000000128e000000057700000000000000000fa3000000232e0000000dae0000000000000000177500000007d00000001f450000001f45000000000000000003e800000003e90000001774000000138f0000000005000000000000000001f60000001f450000001d53000000232e000000232e000000138a,
  0x22530000002522000000000000000000000000000000000000000000000013890000000b2c0000000000000000213800000003e5000000000000000005dd00000005dc000000232e0000001b5d0000000000000000177400000003e800000023bb000000157f000000000000000000000000001191000000000000000025230000000ae400000000000000000bba0000001f450000001b5c000000000000000007d30000000fa800000017730000001773000000000000000007d400000007d20000001b5d00000027160000002715000000000000000003ec0000001773000000138b0000001f450000001f450000002714,
  0xe21000000247c00000000000000000000000000000000000000000000000d0900000011b00000000000000000053800000018bc000000000000000011950000000e5c000000048f0000000a6c000000000000000018c10000000efa00000026510000000fa00000000000000000000000000017770000000000000000177c00000022f40000000000000000232e0000001cab00000017750000000000000000247a00000007d3000000123f000000123f000000000000000017750000000a6c00000003e90000001a0a0000001a080000000000000000123b000000123f0000000d050000001cab0000001cab0000001a12,
  0x144c00000011960000000000000000000000000000000000000000000000138c000000086500000000000000000db300000017660000000000000000232800000005ee00000005dc0000001b5c000000000000000003e80000000daa00000012ea00000001ed000000000000000000000000002521000000000000000011a000000023fb00000000000000001f450000001f470000001b5f000000000000000007cf0000000fa400000017770000001777000000000000000007d200000007d000000007d2000000270c0000002707000000000000000003e1000000177700000013860000001f470000001f470000000007,
  0xe4400000020930000001ed7000000084800000016f50000000d8800000009c4000000198d0000000a2500000018ce000000114600000008440000000a8a000000023f000000150d0000001087000000138b00000000000000000fc90000000cc70000001b1d0000000000000000000000000000000000000e4900000004820000000a8700000000000000000000000000138c000000000000000000000000000d850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d55000000133a000000000000000000c10000000000000000000000000005430000000000000000000000000000000000001d5300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001934000000000000000000000000000000000000000000000000000000000000,
  0x37c000000186e000000000000000000000000000000000000000000000009c5000000059600000000000000000ea70000001d4f00000000000000000ea800000004e30000001d51000000138c00000000000000000000000000138b0000000df5000000186f000000000000000000000000002230000000000000000004e2000000037d00000000000000000001000000138b00000009c5000000000000000000020000000004000000271600000027160000000000000000138b000000138c0000000000000000138c000000271600000000000000001d54000000271600000009c6000000138b000000138b0000001389,
  0xf7a00000025cc00000000000000000000000000000000000000000000001a1700000018320000000000000000162c00000002a2000000000000000003ea00000010f200000010f100000018c00000000000000000029b000000029c00000021230000001b5d000000000000000000000000000bcc00000000000000000bbc00000019de00000000000000001b5900000021e30000001f490000000000000000123700000017650000001caf0000001caf00000000000000001f4700000005340000000bba0000000d070000000d0900000000000000001c9e0000001caf0000001a0f00000021e300000021e30000000d13,
  0x17f000000123e00000000000000000000000000000000000000000000001a0e00000015670000000000000000029c00000016290000000000000000213b00000010ee000000072b0000000536000000000000000016270000000c62000000106500000007d1000000000000000000000000001f4900000000000000001f440000000bed00000000000000001b5c00000021e10000001f460000000000000000123d00000017700000001cab0000001cab00000000000000001f4600000005360000000bba0000000d090000000d0b00000000000000001ca90000001cab0000001a1000000021e100000021e10000000d09,
  0x22ba0000001fed0000000000000000000000000000000000000000000000068600000015670000000000000000049300000021e500000000000000001f470000000efc0000002288000000091e00000000000000000e55000000181c00000000c00000000dad00000000000000000000000000196e000000000000000005e20000000ddc000000000000000017730000000a6d000000232f000000000000000002970000001f4100000014da00000014da00000000000000000fa40000001caa0000000fa30000000d040000000d090000000000000000014b00000014da00000006820000000a6d0000000a6d0000000d0a,
  0x109200000018490000001c1a000000180200000005700000001afa0000001d5500000009860000001c1200000011510000001368000000008f000000088a0000000a9600000013a3000000011b000000138a00000000000000000e130000000de30000001bed00000000000000000000000000000000000008c700000017c40000000b2100000000000000000000000000138a000000000000000000000000001d92000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048c0000000d01000000000000000024890000000000000000000000000005920000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f6000000000000000000000000000000000000000000000000000000000000,
  0x115a0000000ff600000000000000000000000000000000000000000000000342000000147a000000000000000002490000001ab400000000000000000abf00000024d2000000029b0000000e55000000000000000010f0000000072a000000005d00000006d60000000000000000000000000020410000000000000000167c0000001a7700000000000000000bba00000018c20000002523000000000000000014d80000000fa30000000a6d0000000a6d00000000000000001b5d0000000e550000001b5d00000006820000001a0d000000000000000014310000000a6d000000034100000018c200000018c20000000685,
  0x122600000000000000000000000000000000000000000000000000000000138c00000022e700000000000000000000000000138c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000043000000009c600000000000000000000000000138b0000000000000000138b00000008610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x6630000001721000000000000000000000000000000000000000000000010480000001f2d000000000000000024ce0000001fee00000000000000001c580000000245000000247c00000018c2000000000000000016270000001fed0000001a2a00000002ef000000000000000000000000001a63000000000000000024270000001a9400000000000000001b5d0000000e5500000001f40000000000000000123f00000017740000001caa0000001caa00000000000000000bba00000018c20000000bba00000020950000000d0a000000000000000012e60000001caa00000023d60000000e550000000e550000002092,
  0x1870000000cdd0000001da900000016860000000dbb00000014f100000009c10000000f880000000dc50000000cc50000001ae30000001297000000269b000000030a0000001528000000252a00000027150000000000000000008f000000246d0000000fe90000000000000000000000000000000000000d4800000008b6000000021b00000000000000000000000000138c0000000000000000000000000003fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000182300000007d0000000000000000007f900000000000000000000000000010d0000000000000000000000000000000000002289000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c3000000000000000000000000000000000000000000000000000000000000,
  0x221d0000002382000000000000000000000000000000000000000000000003420000000c19000000000000000015d40000001ab400000000000000001e4b0000001146000000029b0000000e55000000000000000010f0000000072a00000008be00000006d6000000000000000000000000000cb8000000000000000002f300000017a900000000000000000bba00000018c20000002523000000000000000014d80000000fa30000000a6d0000000a6d00000000000000001b5d0000000e550000001b5d00000006820000001a0d000000000000000014310000000a6d000000034100000018c200000018c20000000685,
  0x2477000000152a0000000000000000000000000000000000000000000000104a0000000a4000000000000000001efa000000103f0000000000000000222f00000008330000000d0700000020920000000000000000068200000023d20000000fc5000000222e00000000000000000000000000186d00000000000000000eb000000017780000000000000000138b00000006850000001d5300000000000000001a0a00000000010000000d0a0000000d0a0000000000000000138c0000002092000000138c000000208a0000000cfc000000000000000016c70000000d0a0000001045000000068500000006850000002099,
  0x1bc40000000b6a00000026c30000001a5b000000148000000025b3000000139000000004010000001e39000000108e00000015f60000000aba000000140d00000006bb000000257a0000001576000000000100000000000000001cc10000001ffb000000174400000000000000000000000000000000000023960000000ad6000000117200000000000000000000000000000000000000000000000000000000231600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018bd0000002438000000000000000015590000000000000000000000000008b90000000000000000000000000000000000000e5700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000,
  0x16f100000023820000000000000000000000000000000000000000000000034600000011b0000000000000000015d40000001ab700000000000000001e4b0000001146000000029b0000000e55000000000000000010f0000000072a000000032700000006d8000000000000000000000000000cb4000000000000000002f00000000c8300000000000000000bba00000018c20000002523000000000000000014d80000000fa30000000a6d0000000a6d00000000000000001b5d0000000e550000001b5d00000006820000001a0d000000000000000014310000000a6d000000034100000018c200000018c20000000685,
  0x259000000006af000000096e000000109100000005d000000012260000001d56000000178f00000005c70000001a520000000c340000001480000000007c000000240d00000011ef00000001ed00000000020000000000000000268800000002aa000000172e00000000000000000000000000000000000019cf0000001e6100000024fc00000000000000000000000000138b0000000000000000000000000023190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef40000000bbb00000000000000001f1e00000000000000000000000000260a000000000000000000000000000000000000048e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc8000000000000000000000000000000000000000000000000000000000000,
  0x1a4c0000001fe9000000024100000024d6000000162f0000000a8800000009c70000001c9200000007e600000020570000001ed400000024d700000006070000001bd10000001f920000002294000000138a000000000000000026560000000e49000000151300000000000000000000000000000000000006c5000000108b000000198f00000000000000000000000000138a000000000000000000000000001e1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c4000000157000000000000000002355000000000000000000000000000cc900000000000000000000000000000000000009c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e75000000000000000000000000000000000000000000000000000000000000,
  0x1b6100000016050000000000000000000000000000000000000000000000052f00000006c900000000000000002023000000128000000000000000000e140000000ac30000000ad00000001d330000000000000000222500000004d300000024c50000000c8c00000000000000000000000000206000000000000000001c740000000d6600000000000000001841000000198700000016a7000000000000000018050000000e22000000236a0000000bf7000000000000000022630000000d90000000070800000012500000001a19000000000000000017ca00000013c8000000092800000009e400000009e40000000a5e,
  0x32600000024170000000000000000000000000000000000000000000000091c0000001120000000000000000013ad0000002543000000000000000005150000000b9600000001d30000000bfd0000000000000000198a000000198a000000054d0000000c200000000000000000000000000022ca0000000000000000170c00000022f70000000000000000258700000022eb00000005790000000000000000166a000000226700000016ef0000001ec000000000000000000190000000042c000000113300000002a00000001a1200000000000000001ad70000000f1d00000001500000001b1a0000001b1a000000123d,
  0x1126000000181b00000000000000000000000000000000000000000000001a0d0000001f2c0000000000000000142e0000000a6d0000000000000000196900000012e2000000091f00000014da00000000000000000a6d0000000a6d00000002b50000001f4700000000000000000000000000251d0000000000000000119300000009ee00000000000000001f47000000123d0000001b5b000000000000000021e40000000fa70000002479000000247a000000000000000007d000000014da00000007d10000000d0a0000000d0a000000000000000010f9000000247a0000000685000000123d000000123d0000000d03,
  0xac80000000efe00000000000000000000000000000000000000000000000d100000000d80000000000000000012e60000001cad00000000000000000dae000000143b0000001df8000000123d00000000000000001caa0000001caa0000001ec300000007cd0000000000000000000000000001f70000000000000000158d00000011e8000000000000000007d000000014db0000000bbb000000000000000005330000001770000000029c000000029d00000000000000001f47000000123d0000001f460000001a010000001a0700000000000000001624000000029d000000208c00000014da00000014da0000001a14,
  0x16d0000000b9400000000e50000000c1e0000001db30000001e4400000000000000000e080000001a9a0000001c8e0000000c5400000013f10000000b8200000005eb000000256300000000cf0000000002000000000000000004e90000000852000000226c0000000000000000000000000000000000002494000000069d00000019dc0000000000000000000000000000010000000000000000000000000005850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001df70000001c1500000000000000000e21000000000000000000000000000ced000000000000000000000000000000000000091c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030a000000000000000000000000000000000000000000000000000000000000,
  0x1781000000137b000000000000000000000000000000000000000000000009260000001e65000000000000000008fa00000002140000000000000000235f000000166000000007b00000000a05000000000000000009e5000000002000000026ea000000219b0000000000000000000000000025cd0000000000000000104400000024c5000000000000000000600000001b1d000000038a00000000000000000aa30000001e7200000007540000000f2300000000000000001cf20000000bfa0000000f400000001622000000067e000000000000000014e500000026970000000b11000000134c00000026d7000000124c,
  0x1448000000091f00000000000000000000000000000000000000000000000d08000000147a0000000000000000014e00000014d900000000000000000bba00000025cb000000123e000000029b000000000000000014d900000014d9000000082f00000003e700000000000000000000000000232f00000000000000002332000000197f00000000000000001774000000247c0000000fa300000000000000001caa0000001f4500000021e100000021e100000000000000000fa3000000029b0000000fa30000001a0c0000001a0e000000000000000021e000000021e10000000d06000000247c000000247c0000001a10,
  0xba0000001cab00000000000000000000000000000000000000000000000d0d000000147b000000000000000014e000000014d800000000000000001f440000001245000000123e0000000299000000000000000014d800000014d8000000082a0000001771000000000000000000000000000fae00000000000000000fa800000005f000000000000000001771000000247e0000000fa600000000000000001ca30000001f3c00000021e500000021e500000000000000000fa600000002990000000fa30000001a0a0000001a0a000000000000000021d500000021e50000000d05000000247e000000247e0000001a1a,
  0x1b94000000053600000000000000000000000000000000000000000000000d050000000ee300000000000000001ca70000001cac000000000000000003ea0000000a650000001df8000000123f00000000000000001cab00000009200000001d7100000007d7000000000000000000000000001f4000000000000000001f3a00000018f9000000000000000007d300000014d80000001f440000000000000000053a00000017790000000299000000029900000000000000001f44000000123f0000001f450000001a1a0000001a16000000000000000002a100000002990000000d0d00000014d800000014d80000001a0a,
  0x1fe9000000131c00000005e4000000072e00000017cb0000000e540000001d4e0000000683000000242a0000001d4f00000001f000000012e400000020950000000c5e00000018c300000025c60000002716000000000000000012e6000000087700000002a500000000000000000000000000000000000023d500000003e70000000bba00000000000000000000000000138c000000000000000000000000000d050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c66000000243300000000000000000daf000000000000000000000000001968000000000000000000000000000000000000072b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001725000000000000000000000000000000000000000000000000000000000000,
  0x233b00000008fe00000000000000000000000000000000000000000000000bbc0000000478000000000000000013290000000579000000000000000017d8000000044f000000219e0000000320000000000000000001900000000190000000067800000002bb000000000000000000000000000cea000000000000000009010000001208000000000000000004b00000000c8300000016ad00000000000000000af00000000e1000000009630000001906000000000000000022670000001a940000001a950000001f430000002715000000000000000024bb00000020d7000000232d00000023f700000023f70000001777,
  0x177b00000021390000000000000000000000000000000000000000000000271000000009c4000000000000000015760000001f4700000000000000002524000000118f0000001b5d000000177700000000000000001f470000001f470000000db50000000fa700000000000000000000000000212600000000000000000da200000001f400000000000000000fa70000000fa000000003e40000000000000000177e00000007de0000001f3e0000001f4000000000000000001770000000177700000017730000000007000000000700000000000000000bce0000001f40000000138f0000000fa00000000fa00000002709,
  0x128600000025e10000000e04000000191b00000018210000001a220000001d490000001c9100000015850000000cbb00000022b50000001d0100000005fa000000006d000000238000000012ef000000000200000000000000000aff000000122e0000000d1e0000000000000000000000000000000000001a4c000000185500000009ea00000000000000000000000000138e000000000000000000000000000a850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001588000000231c0000000000000000179a00000000000000000000000000187e000000000000000000000000000000000000251b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000516000000000000000000000000000000000000000000000000000000000000,
  0x10c10000000000000000000000000000000000000000000000000000000000000000000b2b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bec00000000000000000000000000000000000000000000000000000000000000000010c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1eb70000000000000000000000000000000000000000000000000000000000000000000df6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001921000000138c000000000000000000000000000000000000000000000000000000000b2b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x11a7000000237600000021a9000000126f0000001e2800000000ce0000000002000000140c00000023c8000000180f00000004380000000aa0000000160b0000001dad000000174000000015420000000001000000000000000016a60000000f3d0000000e9b0000000000000000000000000000000000000201000000267e000000013400000000000000000000000000000000000000000000000000000000130d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002980000001abb0000000000000000207900000000000000000000000000009a000000000000000000000000000000000000247b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b3000000000000000000000000000000000000000000000000000000000000,
  0x18890000001db000000019950000001a9300000010ce000000020100000027150000000b060000000b4a00000001810000000a83000000070400000023990000000f87000000130c0000000e05000000138a0000000000000000118b000000128a0000001119000000000000000000000000000000000000188f000000120a0000000302000000000000000000000000000000000000000000000000000000001c0e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006880000001bdc0000000000000000168e0000000000000000000000000001810000000000000000000000000000000000002095000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026db000000000000000000000000000000000000000000000000000000000000,
  0x6dc00000024320000000ee70000000b2f0000000842000000044e00000009c30000001d910000001ca2000000023f00000007f5000000035b0000000b07000000206a00000007b900000006b5000000138b00000000000000001cec0000000d7a00000022b10000000000000000000000000000000000000ac60000001ef700000023c800000000000000000000000000138c000000000000000000000000001d0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026740000001829000000000000000025bd00000000000000000000000000256f00000000000000000000000000000000000014320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000222d000000000000000000000000000000000000000000000000000000000000,
  0xbb800000019640000000bba0000001b5d00000015810000000fa3000000138c0000000001000000213a000000138d00000003ea0000000bbb00000000020000000bba00000017740000001774000000271600000000000000000bba00000003e90000001f48000000000000000000000000000000000000138c00000007d200000017740000000000000000000000000027160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb9000000213c00000000000000001b5d000000000000000000000000000bbb0000000000000000000000000000000000001b5e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000213d000000000000000000000000000000000000000000000000000000000000,
  0x1a1400000001a00000000000000000000000000000000000000000000000067e0000001baf00000000000000001eec0000000685000000000000000004e40000001bab0000000d0800000016d000000000000000000685000000068500000011f2000000138f000000000000000000000000000e9c000000000000000004dd0000001bb6000000000000000009ca0000001a0d0000001d4e0000000000000000068c00000013960000000d030000000d03000000000000000013850000000d0a0000001d5100000020990000002099000000000000000016da0000000d0300000023d80000001a0d00000006820000000cfc,
  0xa6d0000001df800000000000000000000000000000000000000000000001a0f0000002093000000000000000025c9000000123e00000000000000001b5d000000014d00000014d9000000247c0000000000000000123e000000123e00000010f10000000fa30000000000000000000000000003e8000000000000000003e800000018c200000000000000000fa3000000029b000000177400000000000000000a6d00000007d20000000536000000053600000000000000001774000000247c00000017740000000d080000000d080000000000000000053700000005360000001a10000000029b000000029b0000000d07,
  0x242d0000000208000000051a00000014f3000000035c00000017dd000000138e0000000a05000000218b0000001f9600000011bf0000000d220000000b09000000031d0000001b420000001a4400000000000000000000000000132400000003b600000022b7000000000000000000000000000000000000148d0000000b6f000000103e000000000000000000000000000000000000000000000000000000001d11000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091e000000097800000000000000001bf700000000000000000000000000081f0000000000000000000000000000000000001dfa0000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000137b000000000000000000000000000000000000000000000000000000000000,
  0xecb0000000f3b000000234f00000024530000001f72000000020300000009c90000000b0600000010270000000b49000000144f00000010ca000000100900000005c6000000130a0000002197000000138d000000000000000007c30000001c52000000110400000000000000000000000000138c0000000ec90000002598000000168e000000000000000000000000000000000000000000000000000000001c1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023d100000020ae00000000000000000cc7000000000000000000000000000b4700000000000000000000000000000000000003420000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000182c000000000000000000000000000000000000000000000000000000000000,
  0xcda00000001990000001de5000000233c0000000cc2000000166000000009cc0000000b860000000322000000235f00000004fa0000001b6c000000261f000000237300000016bd0000000fbe000000138a00000000000000000adc00000004780000001fc800000000000000000000000000000000000010cd000000250100000017c300000000000000000000000000138a000000000000000000000000000805000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000266b0000000a9a000000000000000019b6000000000000000000000000001f6f00000000000000000000000000000000000014390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028a000000000000000000000000000000000000000000000000000000000000,
  0x1870000000cdd0000001da900000016860000000dbc00000014f100000009c10000000f880000000dc40000000cc50000001ae30000001297000000269b000000030a0000001528000000252a00000027150000000000000000008f000000246d0000000fe80000000000000000000000000000000000000d4800000008b6000000021b00000000000000000000000000138c0000000000000000000000000003fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000182300000007d1000000000000000007f900000000000000000000000000010d0000000000000000000000000000000000002289000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c4000000000000000000000000000000000000000000000000000000000000,
  0x1e70000000d7800000018f3000000011a000000263d000000264b000000138d000000130a0000000d1700000022960000000f5700000008ec000000110c0000001cf90000000fd500000011d80000000000000000271600000023fa0000000450000000187a000000000000000000000000000000000000118b000000009b00000025e400000000000000000000000000000000000000000000000000000000140c00000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000010ef000000161a00000000000000001a290000000000000000000000000012f200000000000000000000000000000000000016280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020b000000000000000000000000000000000000000000000000000000000000,
  0x2940000000778000000269900000013fa00000014f3000000117300000009cb0000001990000000238d00000018d200000020f300000010170000001e0e0000001da300000024ad000000203200000000020000000000000000040d00000008e100000022d200000000000000000000000000000000000021d400000023cb0000001a2900000000000000000000000000138b000000000000000000000000000d8c0000000000000000000000000000000000000000000000138b0000000000000000000000000000000000000000000000118f00000018f700000000000000002005000000000000000000000000000d15000000000000000000000000000000000000157f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f03000000000000000000000000000000000000000000000000000000000000,
  0x4f1000000032a0000001d020000000a140000001ca600000005200000001d540000000a86000000232200000006ca0000001fbb0000002188000000211900000003770000001ef70000001bf7000000138a00000000000000002004000000092d0000000a4b00000000000000000000000000000000000020550000001e6100000024fd00000000000000000000000000138a000000000000000000000000000905000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000157d000000159600000000000000000b94000000000000000000000000001280000000000000000000000000000000000000252700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8a000000000000000000000000000000000000000000000000000000000000,
  0x1e200000026fc0000001fcb000000072a000000033f00000005690000001392000000120e000000020c000000060200000012b1000000034f0000001f8300000004d6000000009800000006a90000001391000000000000000019db00000018ab0000000a96000000000000000000000000000000000000211100000019440000001ba800000000000000000000000000000000000000000000000000000000151600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c3000000097400000000000000000433000000000000000000000000000dd40000000000000000000000000000000000001f3e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ba0000000000000000000000000000000000000000000000000000000000000,
  0x2464000000006500000014fe00000011c6000000012400000014c40000001d660000000a8d00000026ec00000006ca000000103600000019b800000020f700000022d00000000f4e0000000c7000000013970000000000000000182d00000020a900000001f200000000000000000000000000000000000020500000002639000000155700000000000000000000000000138a00000000000000000000000000091c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d88000000191b0000000000000000135f000000000000000000000000000aad00000000000000000000000000000000000005d100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001055000000000000000000000000000000000000000000000000000000000000,
  0x253d00000010f4000000174c0000001cdd0000000e330000001e9f0000001d5b00000015860000001714000000085900000012c900000009490000001daa0000001ad70000001a8800000012880000002712000000000000000012420000000445000000237700000000000000000000000000000000000011d2000000018a000000109000000000000000000000000000138a00000000000000000000000000251000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023d40000001a0800000000000000001a52000000000000000000000000001bd500000000000000000000000000000000000016df00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bd6000000000000000000000000000000000000000000000000000000000000,
  0x199700000015290000001f2b000000150400000002770000000eec0000001d4b000000158c00000013000000000840000000226700000024a10000001d94000000229b00000016aa0000002228000000138a00000000000000001a1f00000013e300000003d700000000000000000000000000000000000011ca00000020c3000000202c00000000000000000000000000138c0000000000000000000000000011860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000498000000161b0000000000000000127f0000000000000000000000000023a10000000000000000000000000000000000000efc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001816000000000000000000000000000000000000000000000000000000000000,
  0x107b00000009a1000000062200000013a500000005ef000000036c0000000012000000070a0000000a4d0000000487000000083a0000000fd80000000f6f0000001c70000000149f0000001fc500000013960000000000000000084c000000062500000020780000000000000000000000000000000000000882000000073f00000018a6000000000000000000000000002716000000000000000000000000002027000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c000000148d000000000000000014ba000000000000000000000000000c5400000000000000000000000000000000000025be00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bca000000000000000000000000000000000000000000000000000000000000,
  0x22f0000000158e0000000d5b00000026bb0000000677000000175d00000009ca0000002496000000176700000006c800000000780000001eed0000001a8f0000000de6000000204400000016c4000000138c00000000000000001d6900000003f700000014a5000000000000000000000000000000000000134c00000006ed00000005b700000000000000000000000000138b0000000000000000000000000002840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe70000001d5800000000000000001b360000000000000000000000000002dc0000000000000000000000000000000000001ab70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074d000000000000000000000000000000000000000000000000000000000000,
  0x12a40000000736000000000f0000000ce400000023590000000dcd0000001d650000001e8c00000018220000001eed0000001c27000000012c000000101b00000009be0000001ad00000000256000000271600000000000000001f2b000000109d00000001b1000000000000000000000000000000000000225c0000000e300000001e6600000000000000000000000000138a0000000000000000000000000008870000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097000000016300000000000000001c6b0000000000000000000000000022c000000000000000000000000000000000000012f500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c43000000000000000000000000000000000000000000000000000000000000,
  0x1b110000001e1800000009040000001e110000000a870000000302000000138c00000024150000001f900000000c0700000006040000000a86000000048200000021140000000905000000150d000000138c00000000000000002414000000120b00000006000000000000000000000000000000000000001b100000001b10000000180e00000000000000000000000000000000000000000000000000000000030200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027150000001b100000000000000000180e000000000000000000000000000c0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180e000000000000000000000000000000000000000000000000000000000000,
  0x157000000003a1000000056e00000014a800000008ee00000026490000002715000000130b00000003500000000f0800000022df0000001c77000000110c000000096a0000000fd700000011d500000027160000000000000000107100000017da000000187c0000000000000000000000000000000000002516000000009900000025e300000000000000000000000000000000000000000000000000000000140a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000247f0000000c5c0000000000000000069e00000000000000000000000000267d000000000000000000000000000000000000029c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f63000000000000000000000000000000000000000000000000000000000000,
  0x116f0000001abb000000086b0000001ead00000012f40000000d3c0000000001000000120a000000216100000006050000000ad3000000267d0000000c0800000014730000001fdf00000025e300000000000000000000000000026700000010d70000001a7c000000000000000000000000000000000000211400000009a000000013d900000000000000000000000000000000000000000000000000000000150c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001774000000155c00000000000000001baa000000000000000000000000001d780000000000000000000000000000000000000fa40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c000000000000000000000000000000000000000000000000000000000000,
  0x16fc00000013b400000012e8000000071800000018ae0000001742000000000400000022150000000b8f0000000d890000001860000000227b000000218e00000013f600000009d10000001de4000000138e00000000000000000bec0000001f610000002163000000000000000000000000000000000000269600000015a800000022e100000000000000000000000000000000000000000000000000000000050700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010e900000003fd000000000000000017260000000000000000000000000024fc00000000000000000000000000000000000016240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000261c000000000000000000000000000000000000000000000000000000000000,
  0x1e70000000d7a00000018f3000000011a000000263c000000264b000000138d000000130b0000000d1800000022960000000f5700000008ec000000110b0000001cf90000000fd500000011d80000000000000000000000000023fa0000000450000000187a000000000000000000000000000000000000118b000000009b00000025e400000000000000000000000000000000000000000000000000000000140c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010ef000000161800000000000000001a290000000000000000000000000012f2000000000000000000000000000000000000162800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000209000000000000000000000000000000000000000000000000000000000000,
  0x138c00000000000000000000000000138c000000000000000000000000000000000000138b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138c000000000000000000000000000000000000000000000000000000000000,
  0x11700000000732000000086b0000001eac000000267d0000000d3c0000000001000000120a0000000dd800000006050000000ad3000000267d0000000c0800000014730000001fdf00000025e300000000000000000000000000026700000010d70000001a7c000000000000000000000000000000000000211400000009a000000013d900000000000000000000000000000000000000000000000000000000150c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000177400000001ce00000000000000001baa000000000000000000000000001d780000000000000000000000000000000000000fa4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013d5000000000000000000000000000000000000000000000000000000000000]
private def v7point412JacP : ℕ → ℕ :=
  lookupTable%[
  0xdf11602000a936e050000000000000000000000000000000000000000000a3eaf280008375e9900000000000007a6011100064e98020000000000000a5bb23a0004e26abb000e95ff0a000574649f0000000000000a30a2e40007348d50000664bc090002a88f6f00000000000000000000000ba955890000000000000995316e000658fa1e00000000000006b0c6c70008dff1c90007efe88d00000000000005a89d59000820c54d00096454ae000bc76a3c000000000000083c8fa70009092c0b000a0768a20009c08ef20007f60425000000000000091a461b000cf8f503000dd4611e000c74921e000c74921e00088d2f18,
  0xded44c300118e1c480000000000000000000000000000000000000000000e6b8c10000788fdff00000000000011dac3620009a4ebaf0000000000000ff706c2000605e93e000fb7cf90000a5940ca0000000000000e206bdc000ca212e40010bcc41b0008cded2f00000000000000000000000c1326cc000000000000109006c8000abf67e5000000000000098e0435000a8ba4700006dd5d030000000000000c56cb99000ac1b23e000f1e815c000f1ea873000000000000055f5239000d54e119000e531db0000af1a474000deccf7e0000000000000aa7209c000f1ea8730008755d13000a8ba470000a8b7d5a0010e7fa88,
  0xc6154cc000cdc6736000000000000000000000000000000000000000000093f60f00006a812a800000000000010804c87000aab672000000000000010ea1dca0004fef8880008b6b787000b38cc520000000000000b946a3a000a14d88a0011b09e9600055788a400000000000000000000000ef1c4090000000000000fd82e9c0010538f340000000000000dd96b15000c0ee0480009ba735a0000000000000c6a08eb000bb565a2000fc1bc67000c2d1c12000000000000070b2bf7000bd108e50008d56896000dba44c10011e4fe670000000000000c7974fe000d5ecdf00006ddab310009aba3a40009abcaba000690b5e9,
  0x6cbf4c500040810410000000000000000000000000000000000000000000a72e7e20006d2d3d0000000000000091ba5ea0006dcc0a700000000000008cd9f010002d748ed00098d19ab0007c240b0000000000000055f52390009d92469000fdac723000965db940000000000000000000000028b65460000000000000705105f000764586f0000000000000a252f2700042e3cb700034931f300000000000004c567a900098b92c500085c042900085c042900000000000001cb00120007c240b00001cb00120008f2e0ed0005f6f27000000000000003df725b00085c0429000a71881400042e3cb700042e3cb70008f5c7a2,
  0xde8d728000c283932000000000000000000000000000000000000000000052bb5db000c9b0cc20000000000000bcc26050007eab77f0000000000000afbb862000b7a4ddd0005830d3f000b1055830000000000000b80425e000409e55500142591a7000c6b8fd100000000000000000000001087a0d70000000000000b284e9e00113abd3a0000000000000aa08fbf001064d05b000c0ee0480000000000000bdc7ca2000afe50e9000b4c7ee90008e94244000000000000103be44700077bb52e00087a670a000f2119e3000dee08360000000000000d18909c000daf6d61000a8c8efa000cd03006000cd03006000a57449f,
  0x28f5d9c000000ea8a000000000000000000000000000000000000000000000111a10001b52a39000000000000000111a1000000c3730000000000000000ea8a000000754500000111a1000000ea8a00000000000000009c5c000000ea8a00044439a700000111a100000000000000000000000000c3730000000000000000c37300028f36850000000000000000ea8a000000c3730000009c5c0000000000000000c373000000c37300000138b800000138b800000000000000009c5c000000ea8a0000007545000000ea8a000000ea8a0000000000000000ea8b00000138b8000000ea8a000000c373000000c373000000ea8a,
  0x8258116000af12f2f000aad634b00073b93720009793ffd000808cc3200077599960009dea3a5000d7c46470009c1797c00089b144400073af716000d8bb25a000c47869d00092ebc2500087dea1b0002fbee7d0000000000000860e7090007eb53db000423da9b0000000000000000000000000000000008264489000c9fefa2000793601b000000000000000000000002fc15940000000000000000000000080856ed00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047a95a30008e76d300000000000000c0d324b000000000000000000000006c58aff000000000000000000000000000000000a72246f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d0e590000000000000000000000000000000000000000000000000000000000000,
  0x68ae87f000b3d61040000000000000000000000000000000000000000000af10818000acd4d120000000000000bd7247d00075ab9c60000000000000b097678000613f582000d86f6910005c467b30000000000000a582f29000a57b9e4000ddc2ab3000ba2013900000000000000000000000645bccc00000000000009415d1b000c1dafff0000000000000a252f270009278eec0001cb272900000000000006c2cb6100098c080a000c565654000c56565400000000000004c62b1c0008c02f190007c28ede0009f16bb20009f0cf570000000000000957f667000c565654000af06bbc0009278eec0009278eec0009f3b60b,
  0xac02b58000b6402bf00000000000000000000000000000000000000000006778416000c8165aa000000000000094d1f06000a0bd63d0000000000000a9802b700089b144400065ddcfe000828199d000000000000088e19a10007100ed70008951fc30009ff29c8000000000000000000000007e90982000000000000066b4ce6000c23cb9700000000000007c267c70009bfcb7f000ba3881f0000000000000926cb7900085b199f00078f8edc00078f8edc0000000000000a257d55000828199d000a257d550006f640a90009f22f25000000000000090d246100078f8edc00067735e80009bfcb7f0009bfcb7f0006f6dd04,
  0x244d9c40009f2f29800000000000000000000000000000000000000000003fbb1fa0005d3fadd00000000000003fc4e560006f5a44c000000000000077599960004fb757700037b6e820001fd158a00000000000006f667bf00057835de000718ea0d0005f7409e000000000000000000000005fa275300000000000005fa003c00063e687c00000000000008f356320009f319af0005f8c78400000000000009f11d840005f6f2700007f62b3c0007f62b3c00000000000005f8a06d0001fd158a0002fc63c30007f3b9cc0007f392b500000000000007f31d700007f62b3c0003f9dce60009f319af0009f319af0007f763f4,
  0xa117c900001601d2e00000000000000000000000000000000000000000001cb00120002d0b81000000000000002ed45dd0000d6b05200000000000003a45a960000a8ba470005223e4900007a760e000000000000003d893500003d89350004d325bf000366f878000000000000000000000001f96b6200000000000001606b5c000475b2c300000000000000b7b1150001e9b121000376b2b900000000000001abd9be00022628b500016f622a0003d29ecf0000000000000541166f00040f166400040f64910004c62b1c0005f82b28000000000000059c3f12000504027f00055f2b2200057e517600057e51760003958adf,
  0xea8a00000186e60000000000000000000000000000000000000000000000ea8a00000111a10000000000000000c373000000ea8a0000000000000000c373000000ea8a00000138b8000000c373000000000000000111a1000000ea8a000000c373000000c3730000000000000000000000000186e6000000000000000111a1000000c3730000000000000000c37300000186e600000138b80000000000000000ea8a000000c3730000015fcf0000015fcf0000000000000000ea8b0000009c5c00000111a1000000ea8a00000111a10000000000000000ea8a0000015fcf000000ea8a00000186e600000186e6000000ea8a,
  0x88fa087000dca9b5e000905f7280008e2d87e0005c0e4a200064a789500047a205e000e00821500097ebf3900052aa43a0003ec941500067f269400075932e000076a25d900095201e600070649170008f3f28e0000000000000b513ab200049d3f08000c96c63e0000000000000000000000000000000006c60044000679592a0007f1968a000000000000000000000008f3f28e000000000000000000000006e2b528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f389db9000b1b05cd0000000000000a08532c000000000000000000000006f4b9c2000000000000000000000000000000000ba3d64d0000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000a2e7fa2000000000000000000000000000000000000000000000000000000000000,
  0x2b1b8d30001d7ac87000000000000000000000000000000000000000000037aab0f0002102bc500000000000004871b0100024a0ad2000000000000036f5e690001709ae2000231755b0001984e3e00000000000003c83cb300024a801700038449b8000027652e00000000000000000000000156ccb300000000000005d11428000464e6e100000000000002644e46000165000e000216e3b900000000000005933cc5000133fc370002c9b1ee0002c9b1ef00000000000000994e340004948ae90003953cb1000100d51e0003fc756d0000000000000449439e0002c9b1ee000080dfd4000165272500016527250000fe1580,
  0x52fd548000d4771310000000000000000000000000000000000000000000a70ebb70007086c59000000000000070229aa000c3c610e0000000000000f5e7c010007e70d570005abab250006912b2e0000000000000abe56440007c28ede0005815f4200079cb09600000000000000000000000bc79153000000000000074de63a0004e18031000000000000085bb5fb000b5692d7000b09ebbd000000000000098e043500072ac790000abd6bbb000abdb9e80000000000000c87cf700006912b2e00098c56380002fd4e4c0005f93cc90000000000000942e401000abdb9e80007768420000b5692d7000b5692d70008f21d7a,
  0x9c5c0000004e2e00000000000000000000000000000000000000000000009c5c000000ea8a00000000000000002717000000c37300000000000000004e2e00000075450000004e2e0000002717000000000000000075450000004e2e00000075450000004e2e00000000000000000000000000ea8a0000000000000000ea8a0000009c5c000000000000000075450000009c5c0000007545000000000000000075450000007546000000754500000075450000000000000000754500000027170000004e2e000000754500000075450000000000000000754500000075450000004e2e0000009c5c0000009c5c0000007545,
  0x5efec4e000363002200000000000000000000000000000000000000000003fa2b140003b303360000000000000230158c00052c794e00000000000004c73cbd0003c7ee850003c94e54000461d915000000000000052d15aa000231755b0002ac87c5000099754b0000000000000000000000055df26a000000000000056015ac0002c2abcc00000000000003964e520001984e3e0002633ca50000000000000067fc300004c987160003300020000330002000000000000002638ad3000461d915000263b1ea0001fe9c700001fe4e420000000000000332236200033000200003fbb1fa0001984e3e0001984e3e0001fca045,
  0x2b2070100056a299a000523c52f0002d0b81000049acd9800002010de000000c37300030fc82b000576aef80003ac99700000a55e4d00019f7b7700035df62b000487de7400038cfdd700033ef6ee0000009c5c000000000000037552ea000253f7a900023b3b1b00000000000000000000000000000000004ef1730005e0803b00002f7cf1000000000000000000000000002717000000000000000000000002e8d842000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065d8ed000414e3cd00000000000004f559df00000000000000000000000017d204000000000000000000000000000000000592040e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012d4443000000000000000000000000000000000000000000000000000000000000,
  0x61ef3fa00079c897f000000000000000000000000000000000000000000047a47750008f419a500000000000001f23e290008a799a2000000000000058642220007033b4b000940c0bf000264272f0000000000000729dd0600042e63ce00026511b90005d273f70000000000000000000000061de25900000000000004a025bd0007e9a5de0000000000000691c78a00069104170006ddab3200000000000002644e460004c7b20200072a2b3400072a2b34000000000000055f52390005603cc300055fa0670002fd4e4c0005f915b200000000000002b11c7700072a2b3400047ae3d1000691041700069104170002fc3cab,
  0x54d9bcd0004e095a700000000000000000000000000000000000000000000ff754f000345128600000000000000b3437a00052d8aef00000000000004c763d400024a31e9000545f94f000164b1e00000000000000230d8ff0003aebcb200001dc685000216e3b9000000000000000000000003e2802700000000000000e691aa00021e38090000000000000395159a0001984e3f00056015ac0000000000000065d8ed0004c62b1c00032f8adb00032f8adb0000000000000264272f000460c774000263d9010001fd158a0001fe272b00000000000000334e3000032f8adb0000fed8f30001984e3e0001984e3e0001fe0014,
  0x2633ca500085b67cd00000000000000000000000000000000000000000005f7dcfa0005f804110000000000000132755100072940aa00000000000007c28ede0004c73cbd0001ca8acd0002633ca500000000000007298ed800042d794400085a2f1500039452270000000000000000000000085c0429000000000000085bdd120007285620000000000000098c563900098cf29400085b8ee4000000000000085aa45a0004c65233000729dd06000729dd06000000000000085b67cd0002633ca5000263b1ea0005f7409e0005f78ecc00000000000007291993000729dd060005f78ecc00098cf29400098cf2940005f87956,
  0x81b6d2800107cf08d000dd4611e000a06cc460008621fc1000ae2114a00106ac4dc0009695ea5000b71247900089ce958000a2136d10001adaed200113676b6000730bc1100082b4e8000035babd20008f419a500000000000009b4f41e000b45c6f50009d0704a000000000000000000000000000000000f43c348000bfc66690008dc6eb8000000000000000000000002fbc76600000000000000000000000e76ffcd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064212a400092125260000000000000dee7d7b0000000000000000000000046eaca2000000000000000000000000000000000e9f286e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f8ff51d000000000000000000000000000000000000000000000000000000000000,
  0xa89a84500056c25c5000000000000000000000000000000000000000000037b6e820008e19fc60000000000000355692300070fe7c000000000000004a04cd40002a35e61000066000400023063ba00000000000002963ca700011831dd00063ce196000289691b000000000000000000000004ed1b05000000000000036f3752000773282700000000000001ca8acd0003c7ee850005abd23c000000000000032eee7f00026363bc000197b1e2000197b1e2000000000000042dc77200023063ba00042dc7720000fe8ac50003fa794200000000000003156e7e000197b1e200007f58ee0003c7ee850003c7ee850000ff000a,
  0x7fabfee00056c25c5000000000000000000000000000000000000000000037b6e8200072d11e90000000000000355420c00070fc0a900000000000004a025bd0002a3374a00006600040002303ca300000000000002963ca700011831dd0001f992790002894204000000000000000000000004ed1b05000000000000036f37530004e466e600000000000001ca8acd0003c7ee850005abab25000000000000032eee7f0002633ca5000197b1e2000197b1e2000000000000042da05b0002303ca300042da05b0000fe8ac50003fa522b00000000000003154767000197b1e200007f58ee0003c7ee850003c7ee850000ff000a,
  0x8e87ed100116e328100092284f5000ebc04690010d2c10b0014bf7c37000eeae4fe000b79ffaf0015d319620010c0e388000d731ce300095d4e8c0009a33db20006d6f33d0013e0b4220006cb58690008f3a460000000000000074cad820009518ca100119e99fc00000000000000000000000000000000130cc36e000b4aa9d5000d387a6300000000000000000000000bef6bc600000000000000000000000969378e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db9f693001227436500000000000013c8bb0800000000000000000000000997f10c00000000000000000000000000000000101c48ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bba96b0000000000000000000000000000000000000000000000000000000000000,
  0x28f36850000004e2e000000000000000000000000000000000000000000000075450001b52a39000000000000000027170000009c5c00000000000000004e2e00000027170000002717000000271700000000000000002717000000271700044376340000004e2e000000000000000000000000009c5d0000000000000000754500028ee857000000000000000027170000004e2e0000004e2e0000000000000000271700000027170000004e2e0000004e2e00000000000000004e2e0000002717000000271700000027170000004e2e00000000000000004e2e0000004e2e00000027170000004e2e0000004e2e0000002717,
  0x5f804110002fc3cab0005f804110005f804110002fc15940005f804110005f804110005f804110002fc3cab0005f804110005f804110005f804110005f804110005f804110005f804110005f804110005f8041100000000000005f804110005f804110005f804110000000000000000000000000000000005f804110005f804110005f80411000000000000000000000005f7dcfa000000000000000000000005f804110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f804110002fc159500000000000005f80411000000000000000000000005f804110000000000000000000000000000000005f8041100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fc1594000000000000000000000000000000000000000000000000000000000000,
  0x42253b5000498d16d0001612ecf000497bfcc00019bf8660000762f8a0002fc8ad9000582bf110004d2624c0001d69ae60000ebc2b800019bd14f0000b1203800050d2be30001612ecf000337a29e0002fd001e000000000000058270e30002c20f700000eaff4500000000000000000000000000000000042253b50004222c9e0003ac7259000000000000000000000000009c5c00000000000000000000000075e15c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f82b2900042253b500000000000003ac9970000000000000000000000001d64cb8000000000000000000000000000000000000c37300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ac9970000000000000000000000000000000000000000000000000000000000000,
  0x47ae3d10008f419a500000000000000000000000000000000000000000002fcb1f0000776842000000000000008f3f28e0008f48eea00000000000008f419a50002fbee7d0005f804110005f8041100000000000005f804110005f8041100047a477500017ea727000000000000000000000005f82b2800000000000005f82b280005f82b2800000000000005f804110005f804110005f8041100000000000005f804110005f804110005f804110005f8041100000000000005f804110005f804110005f804110005f804110005f8041100000000000005f804110005f804110005f804110005f804110005f804110005f80411,
  0x68babf20006c3dd0200000000000000000000000000000000000000000004f9ee91000653f0270000000000000a5a043d00075ba450000000000000098ca466000199d52400079004210008c167d10000000000000460ee8b000a58a46e00066818040005ab840e000000000000000000000007c28ede00000000000007c3c7960007a4ef70000000000000072a2b3400032fb1f20004c715a600000000000006c38ed40003958adf00065ec78800065ec78800000000000004c6ee8f0008c167d10004c6ee8f0009f2080e0003f9dce6000000000000065d8ed000065ec7880007f567c900032fb1f200032fb1f20009f3dd22,
  0x478e7a600081b1efa000000000000000000000000000000000000000000037bbcb000038e368f000000000000056c9b0a0007a6765600000000000009fdf11000038ab37e00014b31df00065d8ed0000000000000032eee7f00032e52240003ccaa4e0004526d020000000000000000000000079c897f00000000000003243e35000841999e0000000000000690dd0000088e40b80009d92469000000000000046004010004c6a06100052cc77c00052cc77c000000000000055f2b22000361a05300055f040b0006f5561e0009efe4cc00000000000003acc08700052cc77c00037aab0f00088e40b800088e40b80001005fd9,
  0xc3730000015fcf0000000000000000000000000000000000000000000000ea8a00000111a100000000000000009c5c0000015fcf000000000000000186e6000000ea8a00000075450000009c5c000000000000000138b90000009c5c000000ea8a0000007545000000000000000000000000015fcf000000000000000138b8000000ea8a000000000000000138b800000186e6000001adfd000000000000000111a100000111a100000111a100000111a1000000000000000186e60000009c5c000000ea8a000000c37300000111a1000000000000000138b800000111a1000000ea8a00000186e600000186e6000000c373,
  0x4a2972d0002e26e7c000bcfd02d00071343ba000654656c00086be58100047bce5b0004840d35000a0b12ca0006517eb70008626def0004188df50007a6c48400058de4a0000b529a810008316a180000009c5c0000000000000502a2b000063d56db0008deb911000000000000000000000000000000000a99b0b400071ede8e0006a8d61b000000000000000000000002fbee7d0000000000000000000000076d5abc00000000000000000000000000000000000000000002fbc767000000000000000000000000000000000000000000067587eb000957a83900000000000008266ba000000000000000000000000354ccc7000000000000000000000000000000000578f95100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e88653000000000000000000000000000000000000000000000000000000000000,
  0x8683b59000790eeab00000000000000000000000000000000000000000003fc4e5600048dd2f500000000000002cbae190008c008020000000000000a257d55000332719000062bee9d0005933cc600000000000002c9d9050005c52b260003020a150002633ca50000000000000000000000098e2b4c0000000000000398236600079cfec4000000000000085bdd1200065f15b600098e5263000000000000019763b400072a041d0006c563e80006c563e800000000000003964e52000592c780000395d90d0007f3e0e30007f392b500000000000000cbb1da0006c563e80003fac77000065f15b600065f15b60002002356,
  0x405298c000330002000000000000000000000000000000000000000000007f6042500038efa020000000000000594c3ab00088ae4be00000000000009d7ebb10003665c1c0004e0477a0008277d41000000000000029663be00070f244d0008914e840004c4cb4d0000000000000000000000072b8b03000000000000072cc3bb000866db8a0000000000000abd92d10006c4eea300072a524b000000000000032d8eb000085a562c00079115c200079115c20000000000000132755100052bb5db000132c37f0009f00be30009ef48700000000000000195195b00079115c20007f3b9cc0006c4eea30006c4eea30003fe236a,
  0x68bd3090006c4795e00000000000000000000000000000000000000000004f9c77a000654173e0000000000000a59b60f00075ba450000000000000098c7d4f00019a235300079004210008c140ba00000000000004613cb9000a58a46e0006677ba70005ab0ec9000000000000000000000007c3796800000000000007c415c40007a4ef70000000000000072a041d00033075650004c7d91900000000000006c3dd0200039563c800065eee9f00065eee9f00000000000004c715a60008c119a30004c78aeb0009f2080e0003fa03fd000000000000065d67b900065eee9f0007f540b2000330756500033075650009f3b60b,
  0x2293681000592c78000000000000000000000000000000000000000000001fd8acf0002b38de700000000000000ccc37b0003c7522900000000000002b00ad70002319c720000b258f0000197d8f900000000000003c7c76e0002496e760005d97a19000262c7600000000000000000000000039563c80000000000000395d90d0005567703000000000000055f040b00046115a2000395d90d0000000000000591dcf60001324e3a0002c963c00002c963c0000000000000039563c8000197b1e2000099c3790003f9dce60003fa2b1400000000000002c8ee7b0002c963c00001fcee7300046115a200046115a20003faee87,
  0xb3bb307000b85c19a0006ca6ddf000d1905e1000b4ef0590007d61a5e0008f440bc000adda3af000c70c0df0008440b0e0005542caa000b4f3e87000398bfc2000f5d6a60000c5d355f000aaf11480008f3f28e0000000000000c74921e0005a20c7c0011a79c49000000000000000000000000000000000d9ec895000c0764e10011b8682b00000000000000000000000bef6bc600000000000000000000000d021e68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d86331e000ad4533400000000000012e9f2f2000000000000000000000011cfec01000000000000000000000000000000000a587d570000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fbb0473000000000000000000000000000000000000000000000000000000000000,
  0x3813bec00056c25c5000000000000000000000000000000000000000000008091a60002b4515a0000000000000355420c000414bcb700000000000004a025bd0002a3374a00006600040002303ca300000000000002963ca700011831dd00007b87af00010bd396000000000000000000000001f12c8800000000000000736fec0001e962f300000000000001ca8acd0003c7ee850005abab25000000000000032eee7f0002633ca5000197b1e2000197b1e2000000000000042da05b0002303ca300042da05b0000fe8ac50003fa522b00000000000003154767000197b1e200007f58ee0003c7ee850003c7ee850000ff000a,
  0x5357b9b000270fabb000000000000000000000000000000000000000000007ff54a0004d5972f000000000000005a6531000414e3cd00000000000001a4fab300059f4cde00006738bc000231272d000000000000029663be0001191c670004526d0200010bfaad000000000000000000000004edde78000000000000036f8580000699b83600000000000001cb00120003c863ca0005abf953000000000000032f1596000263b1ea000198ea9a000198ea9a000000000000042e3cb7000231272d00042dc7720000ff754f0003fb3cb5000000000000031631f1000198ea9a0000801c610003c863ca0003c863ca0000ffea94,
  0xff383b1000b54487e000fc3434d000c0d80790006ad91e4000e084baa000ef0d97f000a40843c000f4d61f10008be32ee000af1a4740006b16323000c7a115a000b5fbc3b000c99fb2100076bfaed000eec44cd0000000000000b0a12d40009b605bf000e1dac3e000000000000000000000000000000000b2d7fac000a63a2e600091849f000000000000000000000000beef68200000000000000000000000da13a05000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb5ec92000cbaf6890000000000000cabd8a400000000000000000000000788d6e8000000000000000000000000000000000b25b6170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0afd5e000000000000000000000000000000000000000000000000000000000000,
  0x6f10f9a0008a74b7400000000000000000000000000000000000000000002fc63c20003d6e5540000000000000810208200068f2f0300000000000009d860f60003e3b8df0002633ca500072967c10000000000000394a05500069040a400035149b600093f39d9000000000000000000000005abd23c00000000000002b11c7700065884d900000000000004c6794a0004c6c778000a25f29a0000000000000728a44e0002638ad300039563c800039563c80000000000000729b5ef00072967c1000729b5ef0005f6a4420005f62efd000000000000068fa44800039563c80002fb79380004c6c7780004c6c7780005f915b2,
  0x775e7c40000004e2e00000000000000000000000000000000000000000002fc1595000775e7c4000000000000000027170002fc3cab00000000000000004e2e000000271700000027170000002717000000000000000027170000002717000479f94700047a205e000000000000000000000002fc159400000000000002fbee7d0002fc1594000000000000000027170000004e2e0000004e2e0000000000000000271700000027170000004e2e0000004e2e00000000000000004e2e0000002717000000271700000027170000004e2e00000000000000004e2e0000004e2e00000027170000004e2e0000004e2e0000002717,
  0xc646298000338db560008ab6ae1000930b8500005c159e70008c698df000a75ce9700045db9a8000bf140da000ae9dadf0003881af7000affb0b8000fd3e818000c9e41a50009970682000a11cabe000bf0f2ac000000000000083cb6be0006f6199100058e0bb7000000000000000000000000000000000cf87fbe000c154a0e0008addc52000000000000000000000008f3a4600000000000000000000000049af4af0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d356ff000afaa6c100000000000008f971ca00000000000000000000000a4f7b0a0000000000000000000000000000000005120ec3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066a625c000000000000000000000000000000000000000000000000000000000000,
  0x994bc29000b994d1a0009e582b0000606fadf0007f8276700085f11f5000a7139e5000659bd91000b5ad95b000ae805cb0005e58a3200043bfacd0007e33c180003d956c30009fe6655000876479d000bef44af0000000000000772168500055d07e00008ce898b0000000000000000000000000000000008fe067c0004e970de00051914e5000000000000000000000008f3a46000000000000000000000000891276d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000710f961000a72c0cb00000000000007c85c4800000000000000000000000588b3920000000000000000000000000000000007dc842400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d5f347000000000000000000000000000000000000000000000000000000000000,
  0x41559120010f431b8000b8e9cd00008512cc800071f2cbc000a3957030008f52b46000ade18f4000d07ebd1000843bce00008ea2cce000425fddd00098e526300083514400009f9f8ba0002557e8f0008f48eea0000000000000b432e6e000936faff00106e961b000000000000000000000000000000000d9e7a68000d393dd6000f55529d000000000000000000000005f7dcfa00000000000000000000000d037e36000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c532171000b67ace70000000000000e2379a800000000000000000000000aa6ab57000000000000000000000000000000000b88f67d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a5a043d000000000000000000000000000000000000000000000000000000000000,
  0x12189ac5000fe1cd45000bb5177400101c6fc5000919347a0006ff6a0c000d70845c000db2c95a000ec94d3a000b5e0e3e00092088ca00085d3ce1000bc67fb2000c94f12a000ecf41bb0010bd3960000bf140da0000000000000ec94d3a00090ada080011ec79ce000000000000000000000000002718000e802931000a6d8fbd000bfbca0d000000000000000000000008f3a460000000000000000000000010279554000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d03cc64000fe7c1c60000000000000eaa9c2b000000000000000000000005fdf8920000000000000000000000000000000013ca901b00000000000000000000000000000000000000000000002717000000000000000000000000000000000000000000000000000014abf0b7000000000000000000000000000000000000000000000000000000000000,
  0x8f04866000da0286500000000000000000000000000000000000000000004f952350007d04cf400000000000007100ed7000b896bc20000000000000e520c0f0007db999a0001e3e3b700052bdcf2000000000000088d562e000413d22c00045182780003482052000000000000000000000008a7e7d000000000000005abab25000757abfa00000000000007c1a454000cbacf7200101c96dc0000000000000925b9d800085a07fe00078f199700078f19970000000000000d20a85f00052bdcf2000a24e0f90003fa03fd0009f1b9e00000000000000a89f67300078f19970004f8b5d9000cbacf72000cbacf720003faee87,
  0x7fa98d800056c25c5000000000000000000000000000000000000000000037b205400072cc3bb0000000000000355692300070fc0a900000000000004a04cd40002a35e61000066000400023063ba00000000000002963ca700011831dd0001f96b620002891aed000000000000000000000004ecf3ee000000000000036f103b0004e466e600000000000001ca8acd0003c7ee850005abd23c000000000000032eee7f00026363bc000197b1e2000197b1e2000000000000042dc77200023063ba00042dc7720000fe8ac50003fa794200000000000003156e7e000197b1e200007f58ee0003c7ee850003c7ee850000ff000a,
  0x5f7dcfa0002fc15940005f7dcfa0005f7dcfa0002fc15940005f7dcfa0005f7dcfa0005f7dcfa0002fbee7d0005f7dcfa0005f7dcfa0005f7dcfa0005f7dcfa0005f7dcfa0005f7dcfa0005f7dcfa0005f7dcfa00000000000005f7dcfa0005f7dcfa0005f7b5e40000000000000000000000000000000005f7dcfa0005f7dcfa0005f7dcfa000000000000000000000005f7dcfa000000000000000000000005f7dcfa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f7dcfa0002fc159400000000000005f7dcfa000000000000000000000005f7dcfa0000000000000000000000000000000005f7dcfa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fc1594000000000000000000000000000000000000000000000000000000000000,
  0xed3883f0011f10e80000bc854c6000e187b30000af798f5000b317802000d6e611a00110f389f000d2e3f5e0008d84f4b000bb95df80008b72ccc0007be214300098ec7a8000e10636d000b759214000befb9f40000000000000c62dbb2000822734b000c794de7000000000000000000000000000000000d0d6b0d0008c56027000952ec70000000000000000000000008f440bc000000000000000000000009ca2d9b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000133476ca0010678ff90000000000000b6981fb00000000000000000000000aa15332000000000000000000000000000000000da2c0eb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8cd967000000000000000000000000000000000000000000000000000000000000,
  0xbfba2f6000bde78cd000cc8dbb6000d0a362a0009296400000a0a766e0008f63ce7000c3eab67000acc899f000bb5dae7000dec5a39000da6b941000d74559b000a5e98ef000d999787000f5fb4b9000eec44cd0000000000000c0a4b97000ead82e0000a1526b8000000000000000000000000000000000a2cf8bc000a613176000917113800000000000000000000000bef1d98000000000000000000000008a7e7d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb82540000b3c013500000000000009af26b40000000000000000000000048bfde1000000000000000000000000000000000c210bf90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b910e40000000000000000000000000000000000000000000000000000000000000,
  0xaf995200033298a70009b3e27d00033817e30009097a39000882f41200047b31ff0006cf9eed00076d33a50009122e5800075f758f0003d1db5c0007310a3f0008f3080400080485ae0007a3ddcf00000075450005f7b5e400061cf7cf000203a66700090de7d40000000000000000000000000000000007d8168900058ecf2a0009c7bc2b000000000000000000000002fc15940000000000000000000000052153bf00000000000000000000000000000000000000000002fbee7d0000000000000000000000000000000000000000000544726900072fd18700000000000008e23c22000000000000000000000004e418b80000000000000000000000000000000006aa5d01000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050c1a42000000000000000000000000000000000000000000000000000000000000,
  0x4fe834300023a9ebf000a58a46e0005902ef90007815b8100068988b0000776d24e000238a2940009fa46e8000390f62d000832c9e70006c22f0500081d423c00018ed6ac000a73361000078c32e20002fc8ada0000000000000947519c0006487c6a0005201b07000000000000000000000000000000000a5e71d800064aedda00084fccf9000000000000000000000002fc63c2000000000000000000000006bbec5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070efd360008d345540000000000000507104b0000000000000000000000042848360000000000000000000000000000000007dd20800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000216e3b9000000000000000000000000000000000000000000000000000000000000,
  0xc875a2b0006b6e25f00041a3bf2000bcd85d400085f390c0005402be50007768420000bdc2e740007d0e9500006c5d92d00046f48fd000a9d0cae000299e6cf000dacd4d90008fb46de00094b49f30002fcb1f00000000000000bc1c3e90005bbdaab00087f9818000000000000000000000000000000000d1f6fa7000a3d2842000c593d09000000000000000000000002fbc766000000000000000000000009077e0e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd4da24000632f4bf0000000000000ca56ede00000000000000000000000c2440dc000000000000000000000000000000000315bcac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091c4246000000000000000000000000000000000000000000000000000000000000,
  0xbf90a6f0012d220ee000c42cad4000999c620001050a87f000993aa8800106d364c000c514c5d00102487880010e33ebf000aaf114800069ee944000ddb8e5700063fa134000ec29547000d3e6ee40017df73e80000000000000fcabeb4000a24e0f9000b319f190000000000000000000000000000000014eed211000880a9b9000fd7e06e00000000000000000000000eeb332c00000000000000000000000892fc8100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096fef82000f30fb3b0000000000000b5d4acb00000000000000000000000de3f44800000000000000000000000000000000116a3a2b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128c58df000000000000000000000000000000000000000000000000000000000000,
  0x8c64ab100147f8192000fa4b955000e2e02db000f1334b6000b62f11e0008f4dd180010119864000e34458a00104cb029000f048c16000a9ae96c0014a75c05000c71d281000ddc9ff8000f3ee068000befe10b0000000000000e469852001063e5d1000ad0d023000000000000000000000000000000000d8aeee7000f55c7e2000b1c176e000000000000000000000005f78ecc00000000000000000000000dc6ca1f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2332fc000b6febc1000000000000107acd4b0000000000000000000000058e32ce0000000000000000000000000000000013b137310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f9489cf000000000000000000000000000000000000000000000000000000000000,
  0x5efc5370004a3338900021e38090007d72bff0004423d7c0007de59380005f8523f0005a9d61100059ab82c0003372d590006fad55a000a397e1a000471935700048fa8090007499fb6000882ccfb0005f8a06d00000000000002e0e796000637625a0007c8d18d000000000000000000000000000000000ab701f40001900f640008d0fafb000000000000000000000000009c5c00000000000000000000000646803f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000927b60300052684cd000000000000053c81bd00000000000000000000000a606e030000000000000000000000000000000002ca4e4a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d6cfe7000000000000000000000000000000000000000000000000000000000000,
  0x8bd6f7b0006c27d33000e4055a300099ed017000a1240030006d8a13a000d6e88310003e73bf0000bb405d30003cbe6db0009cdb0ac0007d41e34000d8d12290003edcccd000d5b990d0009afc3100005f78ecc0000000000000bf4eb0200091d53e70007bbfe01000000000000000000000000000000000e1ebddf00090c12c00008c56027000000000000000000000002fbc76600000000000000000000000b04939800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080e4b6e000d1423010000000000000879073b00000000000000000000000462eab6000000000000000000000000000000000cd6248700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008057038000000000000000000000000000000000000000000000000000000000000,
  0x382e9e9000302cd880002e3801d000115c06d0003c507d000038d4c05000000ea8a000534b8280001c46f35000211647d0003b8f7b8000544243b00051ff3f000030ce1760001802e0c000490b9aa0002fc8ad900000000000001d2a2900004cabfce00051963130000000000000000000000000000000005e4789100034f2674000553b765000000000000000000000000004e2e000000000000000000000000c4f9e6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000295521d00009c831700000000000003897ac6000000000000000000000005a604d2000000000000000000000000000000000361ee8100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d1feb2000000000000000000000000000000000000000000000000000000000000,
  0x881e27100085b199f000ba8921600083e3da40008d6a14e000ea4597c000bf2527b0007a64f3f0009cf85c000093377ef00082cd5660002de00e100086fddd7000a23a84100097807450005b9b7690008f37d490000000000000a6e533000036ec20d000d6ade090000000000000000000000000000000006bdc16a0003f5211d000a03be7a000000000000000000000005f7dcfa00000000000000000000000d3c4ba20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c05630000955ac0e0000000000000d97e98a000000000000000000000007fe6a1600000000000000000000000000000000092aeae60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503b451000000000000000000000000000000000000000000000000000000000000,
  0x86135370006f02510000f34cc7a000aac037c00059a69fe000b3b64d90008f2e0ed000645e3e300099e33bc0005bcc535000cb613a9000a11a3a7000d78ea4d0006c67589000c69babd000e2aa6e10008f3a4600000000000000876bce2000d7b34a6000691795c000000000000000000000000000000000a2d6e010007fc95020007e5ad88000000000000000000000005f82b28000000000000000000000008a464bf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082a15c8000a191f0e000000000000074cfbb0000000000000000000000006ee9e2a0000000000000000000000000000000009c040c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046c895f000000000000000000000000000000000000000000000000000000000000,
  0xb11b55200045022a900037af93d0008718bd40001e0398f000656afc50005f963e000092ee33d000474c83900050dc83f0001ef7e8b0007da12b400042190420007a05abe0007aa47950003c57d150002fcb1f00000000000000a5f83790001036da50006b13c0c0000000000000000000000000000000006e32a6d0005b214eb000684f3fe000000000000000000000005f7b5e3000000000000000000000005be4c1b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007276b96000645bccc00000000000008e8098c0000000000000000000000063e687c0000000000000000000000000000000004c6c77800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003869411000000000000000000000000000000000000000000000000000000000000,
  0x6dcc0a70005f963e000005b4fba000797f4cd0008c8bc210003b7beff0005fbd55100090693840004e4b5140009a8e405000901898d0005cd6a00000361793c0005bc01c20008ea53e50005a2a8d80008f3a4600000000000000a9cbe800004b81ed800037a5ce100000000000000000000000000000000064807250004b18dfb00088b32ec000000000000000000000005f78ecc000000000000000000000005e53c04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000194f24400037c802300000000000009bc486e00000000000000000000000741fd38000000000000000000000000000000000463ae290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000685905a000000000000000000000000000000000000000000000000000000000000,
  0x74cad82000613ce6b0003160ada000ad47a4b000e8eaaba00068457a300077991ec00076bacbf000adf51ac0008a0938000068cbd930007d8d9fc00044c516a0006670662000c8ab6250009b8ec74000bef92dd00000000000006eb1b190005b4865b00091478b1000000000000000000000000000000000d4834a40004d4d3bc000b413243000000000000000000000008f3a46000000000000000000000000484a99100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057660ca00059007e20000000000000cbe2b6c00000000000000000000000b992603000000000000000000000000000000000976323100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f9d1a3000000000000000000000000000000000000000000000000000000000000,
  0x7bee4b6000442d9d8000b46b17f000a9df7380006971fb0000ecca934000a7188130005e4034c00073922020006c5d92d000cc866710008d281e1000b8f392c0002ede239000b5ef8c8000bac8a6c000bef92dd00000000000006fc5c40000e1630d70009b85018000000000000000000000000000000000d1fbdd500031372530008c511f9000000000000000000000002fc159400000000000000000000000906ba9b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d08fd7200089c25e5000000000000057cca900000000000000000000000075e63ee0000000000000000000000000000000007dc84240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000589ec4a000000000000000000000000000000000000000000000000000000000000,
  0x4e2e0000007545000000c373000000c37400000075450000009c5c0000004e2e000000754500000075450000007545000000c3730000009c5c000000ea8a0000004e2e000000c37300000111a1000000ea8a00000000000000004e2e000000ea8a0000009c5c00000000000000000000000000000000000075450000004e2e0000004e2e000000000000000000000000009c5c0000000000000000000000000075450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c5c000000754500000000000000007545000000000000000000000000002717000000000000000000000000000000000000ea8a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e2e000000000000000000000000000000000000000000000000000000000000,
  0x3464b3e00008e28a50000d48d11000327c14600015d36790005d8b6a60005f7dcfa0002e8b12b000081ca5e00024bb8cf0005534220000458fddf00029aaa420001704cb400026b7b7f0002b95b510005f804110000000000000282ff550003a481ad0003bd3e3b0000000000000000000000000000000005a9d611000017aaed0005c9237c000000000000000000000000004e2e0000000000000000000000030f79fd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000592c7800001e36e720000000000000102f860000000000000000000000005e0a7520000000000000000000000000000000000664e3200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004cb0dfc000000000000000000000000000000000000000000000000000000000000,
  0x2717000000271800000027170000002717000000271700000027170000002717000000271700000027170000002717000000271700000027170000002717000000271700000027170000002717000000271700000000000000002717000000271700000027170000000000000000000000000000000000002717000000271700000027170000000000000000000000000027170000000000000000000000000027170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002717000000271700000000000000002717000000000000000000000000002717000000000000000000000000000000000000271700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002717000000000000000000000000000000000000000000000000000000000000,
  0x86554a500051a26860002b9a97f000736b0920003c83cb30004ca98b700047a6e8c000659bd910005fa9c980004efdaa300038422a1000901b0a40001e962f30008a01e3b00079adb8200061491de0000007545000000000000063fa1340002fa8eae000795352f0000000000000000000000000000000008fd913700061b49d20008ad18de000000000000000000000002fbc7660000000000000000000000089260250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005dd244100050d7a1100000000000008f971ca00000000000000000000000a4e4252000000000000000000000000000000000315959500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002747dcc000000000000000000000000000000000000000000000000000000000000]

private theorem v7point412Jac_det : ((z412Jacobian v7point412).submatrix (fun i : Fin 70 => Fin.ofNat 70 (v7point412JacRows i.val)) (fun j : Fin 70 => Fin.ofNat 168 (v7point412JacCols j.val))).det ≠ 0 := by
  let entry (i j : ℕ) := jac412Entry v7point412 (v7point412JacRows i % 70) (v7point412JacCols j % 168)
  have h : packedOK 70 entry v7point412JacB v7point412JacP = true := by decide +kernel
  have H := det_ne_zero_of_zmod_right_inv _ _ (packed_right_inverse (by decide) h)
  rw [← RingHom.map_det] at H
  exact fun he => H (by change (Int.castRingHom ℚ) ((z412Jacobian v7point412).submatrix (fun i : Fin 70 => Fin.ofNat 70 (v7point412JacRows i.val)) (fun j : Fin 70 => Fin.ofNat 168 (v7point412JacCols j.val))).det = 0; rw [he, map_zero])

theorem v7point412Jac_rank : ((z412Jacobian v7point412).map (Int.castRingHom ℚ)).rank = 70 :=
  rank_of_integral_minor _ _ _ v7point412Jac_det

theorem v7point412_quadrics_zero : ∀ i : Fin 70, z412Quadrics v7point412 i = 0 := by
  have h : allBelow (fun i => z412Quadrics v7point412 (Fin.ofNat 70 i) == 0) 70 = true := by
    decide +kernel
  intro i
  simpa [Fin.ofNat, Nat.mod_eq_of_lt i.isLt] using (beq_iff_eq.mp (allBelow_iff.mp h i i.isLt))

theorem v7point412_support : ∀ k : Fin 6, ∀ j : Fin 28,
    7 ∈ (basis 8 2)[j.val]! → v7point412 (k.val*28+j.val) = 0 := by decide +kernel

theorem v7point412_max_absolute_virtual_coefficient :
    (∀ j : Fin 84, (v7point412 (84+j.val)).natAbs ≤ 6) ∧
    ∃ j : Fin 84, (v7point412 (84+j.val)).natAbs = 6 := by decide +kernel

theorem v7point412_particle_rank_le_seven :
    ((z412ParticleUnfolding v7point412).map (Int.castRingHom ℚ)).rank ≤ 7 := by
  have hz : ∀ j : Fin 48, unfold412Entry v7point412 7 j = 0 := by decide +kernel
  let M := (z412ParticleUnfolding v7point412).map (Int.castRingHom ℚ)
  let R : Matrix (Fin 8) (Fin 7) ℚ := .of (fun i k => if i.val = k.val then 1 else 0)
  have fac : M = R * M.submatrix Fin.castSucc id := by
    ext i j
    by_cases hi : i.val < 7
    · let k : Fin 7 := ⟨i.val,hi⟩
      have h (q : Fin 7) : i.val = q.val ↔ q = k := by simp [k, Fin.ext_iff, eq_comm]
      simp [R, Matrix.mul_apply, h, k]
    · have he : i = 7 := Fin.ext (by have := i.isLt; omega)
      subst i
      simp [M, R, z412ParticleUnfolding, Matrix.mul_apply, hz, show ∀ k : Fin 7, (7:ℕ) ≠ k.val by omega]
  change M.rank ≤ 7
  rw [fac]
  exact (Matrix.rank_mul_le_left ..).trans (Matrix.rank_le_width _)

/-- Exterior multiplication of an increasing four-subset by an increasing pair.
A nonzero signed index denotes the oriented six-subset, in one-based indexing. -/
private def wedgeImage (f j : ℕ) : ℤ :=
  let u := basis8_4[f]!
  let p := basis8_2[j]!
  if p.any u.contains then 0 else
    let row := (List.range 8).filter (u ++ p).contains
    permSign (u ++ p) * ((basis8_6.toList.idxOf row + 1 : ℕ) : ℤ)

private def sparseImage (terms : List ℤ) (j : ℕ) :=
  (terms.map (fun t => t.sign * wedgeImage (t.natAbs-1) j)).filter (· != 0)

private def colCoeff (i : ℕ) (l : List ℤ) : ℤ :=
  (l.map (fun z => if z.natAbs = i+1 then z.sign else 0)).sum

private def columnOK (l r : List ℤ) (v : ℤ) : Bool :=
  if v = 0 then l.isEmpty else if v = 1 then decide (l.Perm r)
    else v == -1 && decide (l.Perm (r.map Neg.neg))

private theorem columnOK_sound {l r : List ℤ} {v : ℤ} (h : columnOK l r v = true) (i : ℕ) :
    colCoeff i l = colCoeff i r * v := by
  unfold columnOK at h
  split at h
  · rename_i hv
    have hl : l = [] := List.isEmpty_iff.mp h
    simp [hl,hv,colCoeff]
  · split at h
    · rename_i hv
      simpa [hv,colCoeff] using ((of_decide_eq_true h).map
        (fun z : ℤ => if z.natAbs = i+1 then z.sign else 0)).sum_eq
    · obtain ⟨hv,hp⟩ := Bool.and_eq_true_iff.mp h
      rw [beq_iff_eq.mp hv, mul_neg_one]
      have H := ((of_decide_eq_true hp).map
        (fun z : ℤ => if z.natAbs = i+1 then z.sign else 0)).sum_eq
      have negSum (z : List ℤ) : colCoeff i (z.map Neg.neg) = -colCoeff i z := by
        induction z with
        | nil => simp [colCoeff]
        | cons b z ih =>
          by_cases hb : b.natAbs = i+1 <;> simpa [colCoeff,hb,add_comm] using ih
      exact H.trans (negSum r)

private structure OrbitData where
  terms : List ℤ
  columns : Array (List ℤ)
  pdim : ℕ
  rk : ℕ
  rows : Array ℕ
  cols : Array ℕ
  source : Array ℕ
  factor : Array ℤ
  inverseRows : Array ℕ
  productRows : Array ℕ
  deriving Inhabited

private def orbitData : ℕ → OrbitData :=
  lookupTable%[
  ⟨[1], #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1],[2],[3],[4],[5],[6]], 16, 6,
    #[0,1,2,3,4,5], #[22,23,24,25,26,27], #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5], #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1],
    #[0x1,0x10000000000,0x100000000000000000000,0x1000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000],
    #[0x1,0x10000000000,0x100000000000000000000,0x1000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000]⟩,
  ⟨[1, 10], #[[],[],[],[],[],[],[],[],[],[],[],[],[],[1],[],[],[7],[8],[],[],[11],[12],[1],[2],[3],[4],[5],[6, 15]], 25, 10,
    #[0,6,7,10,11,1,2,3,4,5], #[13,16,17,20,21,23,24,25,26,27], #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,0,0,3,4,0,5,6,7,8,9], #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,1,0,0,1,1,1,1,1,1,1,1],
    #[0x1,0x10000000000,0x100000000000000000000,0x1000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    #[0x1,0x10000000000,0x100000000000000000000,0x1000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]⟩,
  ⟨[1, 10, 15], #[[],[],[],[],[],[],[],[],[],[],[],[],[],[1, 6],[9],[10],[7],[8],[13],[14],[11],[12],[1, 15],[2],[3],[4],[5],[6, 15]], 26, 15,
    #[0,8,9,6,7,12,13,10,11,5,1,2,3,4,14], #[13,14,15,16,17,18,19,20,21,22,23,24,25,26,27], #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14], #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
    #[0x138b0000000000000000000000000000000000000000000000138c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000138c,0x10000000000,0x100000000000000000000,0x1000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,0x138c0000000000000000000000000000000000000000000000138b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000138c,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x138c0000000000000000000000000000000000000000000000138c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000138b],
    #[0x271700000000000000000000000000000000000000000000002717000000000000000000000000000000000000000000000000000000000000000000000000000000000000002718,0x10000000000,0x100000000000000000000,0x1000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,0x271700000000000000000000000000000000000000000000002718000000000000000000000000000000000000000000000000000000000000000000000000000000000000002717,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x271800000000000000000000000000000000000000000000002717000000000000000000000000000000000000000000000000000000000000000000000000000000000000002717]⟩,
  ⟨[2, 7, 18], #[[],[],[],[],[],[],[],[],[],[2],[4],[],[-6],[],[-1],[],[4],[5],[],[-1],[-2],[-3],[16],[-11],[-12, -18],[7],[8, -19],[9, 14]], 31, 12,
    #[1,3,5,0,4,2,15,10,11,6,7,8], #[9,10,12,14,17,21,22,23,24,25,26,27], #[0,0,0,0,0,0,0,0,0,0,1,0,2,0,3,0,1,4,0,3,0,5,6,7,8,9,10,11], #[0,0,0,0,0,0,0,0,0,1,1,0,1,0,1,0,1,1,0,1,-1,1,1,1,1,1,1,1],
    #[0x1,0x10000000000,0x271600000000000000000000,0x2716000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x271600000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000,0x27160000000000000000000000000000000000000000000000000000000000000000000000,0x271600000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    #[0x1,0x10000000000,0x5f7b5e400000000000000000000,0x5f7b5e4000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x5f7b5e400000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000,0x5f7b5e40000000000000000000000000000000000000000000000000000000000000000000000,0x5f7b5e400000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]⟩,
  ⟨[1, 32], #[[],[],[],[],[],[],[],[7],[11],[],[],[],[-15],[16],[],[],[],[-20],[],[],[],[-21],[1],[2],[3],[4],[5],[6]], 32, 12,
    #[6,10,14,15,19,20,0,1,2,3,4,5], #[7,8,12,13,17,21,22,23,24,25,26,27], #[0,0,0,0,0,0,0,0,1,0,0,0,2,3,0,0,0,4,0,0,0,5,6,7,8,9,10,11], #[0,0,0,0,0,0,0,1,1,0,0,0,1,1,0,0,0,1,0,0,0,1,1,1,1,1,1,1],
    #[0x1,0x10000000000,0x271600000000000000000000,0x1000000000000000000000000000000,0x27160000000000000000000000000000000000000000,0x271600000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    #[0x1,0x10000000000,0x5f7b5e400000000000000000000,0x1000000000000000000000000000000,0x5f7b5e40000000000000000000000000000000000000000,0x5f7b5e400000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]⟩,
  ⟨[2, 7, 18, 15], #[[],[],[],[],[],[],[],[],[],[2],[4],[],[-6],[6],[-1, 9],[10],[4],[5],[13],[-1, 14],[-2],[-3],[16, 15],[-11],[-12, -18],[7],[8, -19],[9, 14]], 34, 15,
    #[1,3,5,0,9,4,12,8,2,14,10,11,6,7,13], #[9,10,12,14,15,17,18,19,21,22,23,24,25,26,27], #[0,0,0,0,0,0,0,0,0,0,1,0,2,2,3,4,1,5,6,7,0,8,9,10,11,12,13,14], #[0,0,0,0,0,0,0,0,0,1,1,0,1,-1,1,1,1,1,1,1,-1,1,1,1,1,1,1,1],
    #[0x1,0x10000000000,0x271600000000000000000000,0x138b000000000000000000000000000000000000000000000000000000000000000000138c000000000000000000000000000000000000138b000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000,0x138c000000000000000000000000000000000000000000000000000000000000000000138b000000000000000000000000000000000000138b000000000000000000000000000000,0x271600000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x27160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x271600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x138c000000000000000000000000000000000000000000000000000000000000000000138c000000000000000000000000000000000000138c000000000000000000000000000000],
    #[0x1,0x10000000000,0x5f7b5e400000000000000000000,0x5f7dcfa0000000000000000000000000000000000000000000000000000000000000005f7dcfa0000000000000000000000000000000005f7b5e4000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000,0x271700000000000000000000000000000000000000000000000000000000000000000027180000000000000000000000000000000000002717000000000000000000000000000000,0x5f7b5e400000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x5f7b5e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x5f7b5e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x271800000000000000000000000000000000000000000000000000000000000000000027170000000000000000000000000000000000002717000000000000000000000000000000]⟩,
  ⟨[1, 32, 12], #[[],[],[],[],[],[],[],[7],[11],[],[],[],[-15],[16, 3],[],[-8],[-9],[-20],[],[-12],[-13],[-21],[1],[2],[3],[4, 15],[5],[6]], 37, 16,
    #[6,10,14,2,7,8,19,11,12,20,0,1,15,3,4,5], #[7,8,12,13,15,16,17,19,20,21,22,23,24,25,26,27], #[0,0,0,0,0,0,0,0,1,0,0,0,2,3,0,4,5,6,0,7,8,9,10,11,12,13,14,15], #[0,0,0,0,0,0,0,1,1,0,0,0,1,1,0,1,1,1,0,1,1,1,1,1,1,1,1,1],
    #[0x1,0x10000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000271600000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x27160000000000000000000000000000000000000000,0x271600000000000000000000000000000000000000000000000000,0x2716000000000000000000000000000000000000000000000000000000000000,0x27160000000000000000000000000000000000000000000000000000000000000000000000,0x271600000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2716000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2716000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    #[0x1,0x10000000000,0x271700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f7b5e400000000000000000000,0x2717000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000,0x5f7b5e40000000000000000000000000000000000000000,0x5f7b5e400000000000000000000000000000000000000000000000000,0x5f7b5e4000000000000000000000000000000000000000000000000000000000000,0x5f7b5e40000000000000000000000000000000000000000000000000000000000000000000000,0x5f7b5e400000000000000000000000000000000000000000000000000000000000000000000000000000000,0x5f7b5e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]⟩,
  ⟨[1, 32, 12, 24], #[[],[],[],[],[],[],[],[7],[11, -5],[-8],[],[10],[-15],[16, 3],[],[-8],[-9],[-20],[17],[-12],[-13, -19],[-21],[1],[2, -20],[3],[4, 15],[5],[6]], 40, 18,
    #[6,4,7,9,14,2,8,19,16,11,12,20,0,1,15,3,10,5], #[7,8,9,11,12,13,16,17,18,19,20,21,22,23,24,25,26,27], #[0,0,0,0,0,0,0,0,1,2,0,3,4,5,0,2,6,7,8,9,10,11,12,13,14,15,16,17], #[0,0,0,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1],
    #[0x1,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x271600000000000000000000,0x1000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027160000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2716000000000000000000000000000000000000000000000000000000000000,0x27160000000000000000000000000000000000000000000000000000000027160000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2716000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x27160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x271600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x271600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    #[0x1,0x27170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000,0x5f7b5e400000000000000000000,0x1000000000000000000000000000000,0x271700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f7b5e40000000000000000000000000000000000000000,0x271700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000,0x5f7b5e4000000000000000000000000000000000000000000000000000000000000,0x5f7dcfa000000000000000000000000000000000000000000000000000005f7b5e40000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,0x5f7b5e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x5f7b5e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x5f7b5e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]⟩,
  ⟨[1, 32, 12, 24, 31], #[[],[],[],[],[],[],[],[7, 6],[11, -5],[-8, -13],[-14],[10],[-15],[16, 3],[-18],[-8, -19],[-9],[-20],[17],[-12],[-13, -19],[-21],[1, 21],[2, -20],[3],[4, 15],[5],[6]], 41, 21,
    #[5,4,7,13,9,14,2,17,12,8,19,16,11,18,20,0,1,15,3,10,6], #[7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27], #[0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20], #[0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
    #[0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x138c0000000000000000000000000000000000000000000000138b00000000000000000000000000000000000000000000000000000000138b00000000000000000000,0x2716000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000271600000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x27160000000000000000000000000000000000000000000000000000000000000000000000,0x138b0000000000000000000000000000000000000000000000138c00000000000000000000000000000000000000000000000000000000138b00000000000000000000,0x2716000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x27160000000000000000000000000000000000000000000000000000000027160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2716000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x138b0000000000000000000000000000000000000000000000138b00000000000000000000000000000000000000000000000000000000138c00000000000000000000,0x1000000271600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x271600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000,0x271600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001],
    #[0x271700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001,0x27170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000,0x5f7dcfa00000000000000000000000000000000000000000005f7dcfa000000000000000000000000000000000000000000000000000005f7b5e400000000000000000000,0x5f7b5e4000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x27170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f7b5e400000000000000000000000000000000000000000000000000,0x271700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000,0x5f7b5e40000000000000000000000000000000000000000000000000000000000000000000000,0x5f7dcfa00000000000000000000000000000000000000000005f7b5e4000000000000000000000000000000000000000000000000000005f7dcfa00000000000000000000,0x5f7b5e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x5f7dcfa000000000000000000000000000000000000000000000000000005f7b5e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x5f7b5e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x5f7b5e400000000000000000000000000000000000000000005f7dcfa000000000000000000000000000000000000000000000000000005f7dcfa00000000000000000000,0x27170005f7b5e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]⟩,
  ⟨[66], #[[11],[16],[],[],[],[],[21],[22],[],[],[],[],[27],[],[],[],[],[28],[],[],[],[],[],[],[],[],[],[]], 16, 6,
    #[10,15,20,21,26,27], #[0,1,6,7,12,17], #[0,1,0,0,0,0,2,3,0,0,0,0,4,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0], #[1,1,0,0,0,0,1,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    #[0x1,0x10000000000,0x100000000000000000000,0x1000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000],
    #[0x1,0x10000000000,0x100000000000000000000,0x1000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000]⟩,
  ⟨[66, 43], #[[11],[16],[4],[7],[],[],[21, 10],[22],[],[],[],[],[27],[],[],[],[],[28],[22],[],[],[25],[],[],[26],[],[],[]], 25, 10,
    #[10,15,3,6,9,21,26,27,24,25], #[0,1,2,3,6,7,12,17,21,24], #[0,1,2,3,0,0,4,5,0,0,0,0,6,0,0,0,0,7,5,0,0,8,0,0,9,0,0,0], #[1,1,1,1,0,0,1,1,0,0,0,0,1,0,0,0,0,1,1,0,0,1,0,0,1,0,0,0],
    #[0x1,0x10000000000,0x100000000000000000000,0x1000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    #[0x1,0x10000000000,0x100000000000000000000,0x1000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]⟩,
  ⟨[66, 43, 36], #[[11],[16],[4],[7],[1],[2],[21, 10, 3],[22],[],[],[],[],[27],[],[],[],[],[28],[22],[],[],[25],[],[],[26],[22],[23],[24]], 26, 14,
    #[10,15,3,6,0,1,2,21,26,27,24,25,22,23], #[0,1,2,3,4,5,6,7,12,17,21,24,26,27], #[0,1,2,3,4,5,6,7,0,0,0,0,8,0,0,0,0,9,7,0,0,10,0,0,11,7,12,13], #[1,1,1,1,1,1,1,1,0,0,0,0,1,0,0,0,0,1,1,0,0,1,0,0,1,1,1,1],
    #[0x1,0x10000000000,0x100000000000000000000,0x1000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    #[0x1,0x10000000000,0x100000000000000000000,0x1000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]⟩,
  ⟨[-62, -49, -27], #[[-7],[4],[16],[-11],[],[],[-20, -14],[-2],[22],[],[-11],[],[-26, 13],[],[22],[-16],[],[25, 18],[],[],[],[28],[],[],[-27],[],[21],[]], 31, 12,
    #[6,3,15,10,13,1,21,12,17,27,26,20], #[0,1,2,3,6,7,8,12,17,21,24,26], #[0,1,2,3,0,0,4,5,6,0,3,0,7,0,6,2,0,8,0,0,0,9,0,0,10,0,11,0], #[1,1,1,1,0,0,1,1,1,0,1,0,1,0,1,-1,0,1,0,0,0,1,0,0,1,0,1,0],
    #[0x2716,0x10000000000,0x100000000000000000000,0x2716000000000000000000000000000000,0x27160000000000000000000000000000000000000000,0x271600000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x27160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    #[0x5f7b5e4,0x10000000000,0x100000000000000000000,0x5f7b5e4000000000000000000000000000000,0x5f7b5e40000000000000000000000000000000000000000,0x5f7b5e400000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x5f7b5e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]⟩,
  ⟨[66, -4], #[[11],[16],[],[],[],[],[21],[22],[],[],[],[],[27],[],[],[],[],[28],[-2],[-4],[],[6],[-7],[],[9],[],[10],[]], 32, 12,
    #[10,15,20,21,26,27,1,3,5,6,8,9], #[0,1,6,7,12,17,18,19,21,22,24,26], #[0,1,0,0,0,0,2,3,0,0,0,0,4,0,0,0,0,5,6,7,0,8,9,0,10,0,11,0], #[1,1,0,0,0,0,1,1,0,0,0,0,1,0,0,0,0,1,1,1,0,1,1,0,1,0,1,0],
    #[0x1,0x10000000000,0x100000000000000000000,0x1000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000,0x2716000000000000000000000000000000000000000000000000000000000000,0x27160000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2716000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    #[0x1,0x10000000000,0x100000000000000000000,0x1000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000,0x5f7b5e4000000000000000000000000000000000000000000000000000000000000,0x5f7b5e40000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,0x5f7b5e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]⟩,
  ⟨[-62, -49, -27, 36], #[[-7],[4],[16],[-11],[1],[2],[-20, -14, 3],[-2],[22],[],[-11],[],[-26, 13],[],[22],[-16],[],[25, 18],[],[],[],[28],[],[],[-27],[22],[21, 23],[24]], 34, 14,
    #[6,3,15,10,0,1,13,21,12,17,27,26,20,23], #[0,1,2,3,4,5,6,8,12,17,21,24,26,27], #[0,1,2,3,4,5,6,5,7,0,3,0,8,0,7,2,0,9,0,0,0,10,0,0,11,7,12,13], #[1,1,1,1,1,1,1,-1,1,0,1,0,1,0,1,-1,0,1,0,0,0,1,0,0,1,1,1,1],
    #[0x2716,0x10000000000,0x100000000000000000000,0x2716000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000,0x2716000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x271600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    #[0x5f7b5e4,0x10000000000,0x100000000000000000000,0x5f7b5e4000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000,0x5f7b5e4000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x5f7b5e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]⟩,
  ⟨[66, -4, 40], #[[11],[16],[1],[],[],[7],[21, 8],[22],[],[],[],[],[27],[],[],[],[],[28],[-2],[-4],[22],[6, 23],[-7],[],[9],[],[10],[26]], 37, 14,
    #[10,15,0,6,7,21,26,27,1,3,5,8,9,25], #[0,1,2,5,6,7,12,17,18,19,21,24,26,27], #[0,1,2,0,0,3,4,5,0,0,0,0,6,0,0,0,0,7,8,9,5,10,3,0,11,0,12,13], #[1,1,1,0,0,1,1,1,0,0,0,0,1,0,0,0,0,1,1,1,1,1,-1,0,1,0,1,1],
    #[0x1,0x10000000000,0x100000000000000000000,0x1000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000,0x271600000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2716000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    #[0x1,0x10000000000,0x100000000000000000000,0x1000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000,0x5f7b5e400000000000000000000000000000000000000000000000000000000000000000000000000000000,0x5f7b5e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]⟩,
  ⟨[66, -4, 40, 17], #[[11],[16],[1],[],[],[7],[21, 8],[22],[],[1],[],[-4],[27, -5],[],[],[],[],[28],[-2],[-4],[22],[6, 23],[-7],[-16],[9, -17],[],[10],[26, 19]], 40, 14,
    #[10,15,0,6,7,21,3,4,27,1,5,16,9,18], #[0,1,2,5,6,7,11,12,17,18,21,24,26,27], #[0,1,2,0,0,3,4,5,0,2,0,6,7,0,0,0,0,8,9,6,5,10,3,1,11,0,12,13], #[1,1,1,0,0,1,1,1,0,1,0,1,1,0,0,0,0,1,1,1,1,1,-1,-1,1,0,1,1],
    #[0x1,0x10000000000,0x100000000000000000000,0x1000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000,0x2716000000000000000000000000000000000000000000000000000000000000,0x27160000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2716000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x271600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    #[0x1,0x10000000000,0x100000000000000000000,0x1000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000,0x5f7b5e4000000000000000000000000000000000000000000000000000000000000,0x5f7b5e40000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,0x5f7b5e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x5f7b5e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]⟩,
  ⟨[66, -4, 40, 17, 6], #[[11],[16],[1],[],[],[7],[21, 8],[22],[],[1],[],[-4],[27, -5],[],[],[1],[2],[28, 3],[-2],[-4],[22],[6, 23],[-7],[-16],[9, -17],[11],[10, 12],[26, 19, 13]], 41, 14,
    #[10,15,0,6,7,21,3,4,1,2,5,8,11,12], #[0,1,2,5,6,7,11,12,16,17,21,24,26,27], #[0,1,2,0,0,3,4,5,0,2,0,6,7,0,0,2,8,9,8,6,5,10,3,1,11,0,12,13], #[1,1,1,0,0,1,1,1,0,1,0,1,1,0,0,1,1,1,-1,1,1,1,-1,-1,1,1,1,1],
    #[0x1,0x10000000000,0x100000000000000000000,0x1000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000,0x2716000000000000000000000000000000000000000000000000000000000000,0x27160000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    #[0x1,0x10000000000,0x100000000000000000000,0x1000000000000000000000000000000,0x10000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000,0x5f7b5e4000000000000000000000000000000000000000000000000000000000000,0x5f7b5e40000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]⟩]

/-- The first nine forms are the e₀∧Λ³ representatives and the last nine their
dual-Schouten counterparts. The argument indexes the 70 four-subsets lexicographically. -/
def orbitFourForm (o : Fin 18) (k : ℕ) : ℤ := colCoeff k (orbitData o.val).terms

private def orbitEntry (o : Fin 18) (i j : ℕ) := colCoeff i (orbitData o.val).columns[j]!

def orbitWedgeMatrix (o : Fin 18) : Matrix (Fin 28) (Fin 28) ℤ := .of fun i j => orbitEntry o i j

def orbitProjectiveDim (o : Fin 18) := ((orbitData o.val)).pdim

private def orbitOK (o : Fin 18) : Bool :=
  let d := (orbitData o.val)
  (0 < d.rk && d.rk ≤ 70) &&
    packedOK d.rk (fun i j => orbitEntry o (d.rows[i]! % 28) (d.cols[j]! % 28))
      (fun i => d.inverseRows[i]!) (fun i => d.productRows[i]!) &&
    allBelow (fun j => (d.columns[j]! == sparseImage d.terms j) &&
      columnOK d.columns[j]! d.columns[d.cols[d.source[j]! % d.rk]! % 28]! d.factor[j]!) 28

private theorem orbits_checked : ∀ o : Fin 18, orbitOK o = true := by decide +kernel

theorem z412_orbit_wedge_entries (o : Fin 18) (i j : Fin 28) :
    orbitWedgeMatrix o i j = colCoeff i (sparseImage (orbitData o.val).terms j) := by
  have h := (Bool.and_eq_true_iff.mp (allBelow_iff.mp
    (Bool.and_eq_true_iff.mp (orbits_checked o)).2 j j.isLt)).1
  exact congrArg (colCoeff i.val) (beq_iff_eq.mp h)

private theorem orbit_rank (K : Type*) [Field K] [CharZero K] (o : Fin 18) :
    ((orbitWedgeMatrix o).map (Int.castRingHom K)).rank = ((orbitData o.val)).rk := by
  let d := (orbitData o.val)
  let A := (orbitWedgeMatrix o).map (Int.castRingHom K)
  have H := Bool.and_eq_true_iff.mp (orbits_checked o)
  have g := Bool.and_eq_true_iff.mp H.1
  have L := Bool.and_eq_true_iff.mp g.1
  have hr : 0 < d.rk := of_decide_eq_true L.1
  let : NeZero d.rk := ⟨hr.ne'⟩
  let c (k : Fin d.rk) : Fin 28 := Fin.ofNat 28 d.cols[k.val]!
  let src (j : Fin 28) : Fin d.rk := Fin.ofNat d.rk d.source[j.val]!
  apply le_antisymm
  · let F : Matrix (Fin d.rk) (Fin 28) K :=
      .of fun k j => if k = src j then (d.factor[j.val]! : K) else 0
    have fac : A = A.submatrix id c * F := by
      ext i j
      have h := columnOK_sound (Bool.and_eq_true_iff.mp (allBelow_iff.mp H.2 j j.isLt)).2 i.val
      simp only [Matrix.mul_apply, F, of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, submatrix_apply, id_eq]
      change (orbitEntry o i j : K) = (orbitEntry o i (d.cols[d.source[j.val]! % d.rk]! % 28) : K) * _
      exact_mod_cast h
    change A.rank ≤ d.rk
    rw [fac]
    exact (rank_mul_le_left ..).trans (rank_le_width _)
  · exact rank_lower_of_packed (orbitWedgeMatrix o) (fun k : Fin d.rk => Fin.ofNat 28 d.rows[k.val]!) c
      (fun i j => orbitEntry o (d.rows[i]! % 28) (d.cols[j]! % 28)) (fun _ _ => rfl)
      (of_decide_eq_true L.2) _ _ g.2

theorem z412_orbit_ranks_and_incidence (K : Type*) [Field K] [CharZero K] (o : Fin 18) :
    let r := ((orbitWedgeMatrix o).map (Int.castRingHom K)).rank
    r = (#[6,10,15,12,12,15,16,18,21,6,10,14,12,12,14,14,14,14] : Array ℕ)[o.val]! ∧
    (o.val < 9 → orbitProjectiveDim o + 3*(28-r) + 1 ≤ 83) ∧
    orbitProjectiveDim o + 3*(28-r) + 1 ≤ 84 ∧
    (orbitProjectiveDim o + 3*(28-r) + 1 = 84 ↔ o.val = 17) := by
  dsimp only
  rw [orbit_rank]
  revert o
  decide +kernel

private def orient {n : ℕ} (a b : Fin n) (h : a ≠ b) : Pair n :=
  if hl : a < b then ⟨(a,b),hl⟩ else ⟨(b,a),lt_of_le_of_ne (le_of_not_gt hl) h.symm⟩

private def localQuad (f : Fin 4 ↪o Fin 6) : Quad4 6 :=
  ⟨Finset.univ.map f.toEmbedding, by simp⟩

private def missingQuad (p : Pair 6) : Quad4 6 :=
  let j : Fin 5 := ⟨p.val.2.val - 1, by have := p.val.2.isLt; omega⟩
  localQuad ((Fin.succAboveOrderEmb j).trans (Fin.succAboveOrderEmb p.val.1))

private def deletedPair (c : Fin 6) (b : Fin 5) : Pair 6 :=
  orient c (c.succAbove b) (c.succAbove_ne b).symm

private theorem deletedQuad : ∀ (c : Fin 6) (b : Fin 5),
    localQuad ((Fin.succAboveOrderEmb b).trans (Fin.succAboveOrderEmb c)) =
    missingQuad (deletedPair c b) := by decide +kernel

private theorem missing_inj : Function.Injective missingQuad := by decide +kernel

private def localVar (c : Fin 6) (a : Fin 5) (u : Fin 4) (p : Pair 6) : DoubleExc 6 6 :=
  let w := orient a (a.succAbove u) (a.succAbove_ne u).symm
  (⟨(c.succAbove w.val.1, c.succAbove w.val.2), (Fin.succAboveOrderEmb c).strictMono w.property⟩,p)

private def localSign (a : Fin 5) (u : Fin 4) (p : Pair 6) : Bool :=
  let b := a.succAbove u
  (decide (b < a) ^^ (b.val % 2 == 1)) ^^ ((p.val.1.val + p.val.2.val - 1) % 2 == 1)

private def signedValue {R : Type*} [Neg R] (b : Bool) (v : R) := if b then -v else v

private def rowValue {R : Type*} [CommRing R] (t : DoubleExc 6 6 → R)
    (c : Fin 6) (a : Fin 5) (h p : Pair 6) :=
  (List.ofFn fun u : Fin 4 => if deletedPair c (a.succAbove u) = h
    then signedValue (localSign a u p) (t (localVar c a u p)) else 0).sum

private theorem rowValue_eq_eval {R : Type*} [CommRing R] (t : DoubleExc 6 6 → R)
    (c : Fin 6) (a : Fin 5) (h p : Pair 6) :
    MvPolynomial.eval t (z612HoleRow R c a (missingQuad h, missingQuad p)) =
      rowValue t c a h p := by
  change MvPolynomial.eval t (∑ z : Fin 4 × Pair 6,
    if (localQuad ((Fin.succAboveOrderEmb (a.succAbove z.1)).trans (Fin.succAboveOrderEmb c)),
       missingQuad z.2) = (missingQuad h, missingQuad p)
    then signedValue (localSign a z.1 z.2) (MvPolynomial.X (localVar c a z.1 z.2)) else 0) = _
  rw [map_sum, Fintype.sum_prod_type, rowValue, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro u _
  simp only [deletedQuad, Prod.mk.injEq, missing_inj.eq_iff]
  by_cases he : deletedPair c (a.succAbove u) = h
  · simp only [he, true_and, ite_true, apply_ite (MvPolynomial.eval t), map_zero,
      Finset.sum_ite_eq', Finset.mem_univ]
    cases localSign a u p <;> simp [signedValue]
  · simp [he]

private def pairOrdinal (p : Pair 6) :=
  let a := p.val.1.val
  a*(11-a)/2 + p.val.2.val-a-1

private def coordinatePair (i : ℕ) : Pair 6 :=
  #[⟨(0,1),by decide⟩, ⟨(0,2),by decide⟩, ⟨(0,3),by decide⟩, ⟨(0,4),by decide⟩, ⟨(0,5),by decide⟩, ⟨(1,2),by decide⟩, ⟨(1,3),by decide⟩, ⟨(1,4),by decide⟩, ⟨(1,5),by decide⟩, ⟨(2,3),by decide⟩, ⟨(2,4),by decide⟩, ⟨(2,5),by decide⟩, ⟨(3,4),by decide⟩, ⟨(3,5),by decide⟩, ⟨(4,5),by decide⟩][i % 15]'(by simpa using Nat.mod_lt i (by decide : 0 < 15))

private def amplitude612 (v : ℕ → ℤ) (e : DoubleExc 6 6) := v (15*pairOrdinal e.1+pairOrdinal e.2)

/-- A flattened row stores the excluded hole first and the local contraction index second.
A column stores the missing hole pair and the complementary virtual pair. -/
private def entry612 (v : ℕ → ℤ) (i j : ℕ) :=
  rowValue (amplitude612 v) (Fin.ofNat 6 (i/5)) (Fin.ofNat 5 i)
    (coordinatePair (j/15)) (coordinatePair j)

noncomputable def z612HoleMatrix (v : ℕ → ℤ) : Matrix (Fin 30) (QuadExc 6 6) ℤ :=
  .of fun i α => MvPolynomial.eval (amplitude612 v)
    (z612HoleRow ℤ (Fin.ofNat 6 (i.val/5)) (Fin.ofNat 5 i.val) α)

private def column612 (j : Fin 225) : QuadExc 6 6 :=
  (missingQuad (coordinatePair (j.val/15)), missingQuad (coordinatePair j.val))

set_option maxRecDepth 4096 in
private theorem rank612_of_minor {v : ℕ → ℤ} (r c b p : ℕ → ℕ)
    (h : packedOK 30 (fun i j => entry612 v (r i % 30) (c j % 225)) b p = true) :
    ((z612HoleMatrix v).map (Int.castRingHom ℚ)).rank = 30 := by
  apply le_antisymm (by simpa using Matrix.rank_le_card_height ((z612HoleMatrix v).map (Int.castRingHom ℚ)))
  let A : Matrix (Fin 30) (Fin 225) ℤ := .of fun i j => entry612 v i j
  have H := rank_lower_of_packed (K := ℚ) A (fun i : Fin 30 => Fin.ofNat 30 (r i.val))
    (fun j : Fin 30 => Fin.ofNat 225 (c j.val)) _ (fun _ _ => rfl) (by decide) b p h
  have e : (((z612HoleMatrix v).map (Int.castRingHom ℚ)).submatrix id column612) =
      A.map (Int.castRingHom ℚ) := by
    ext i j
    dsimp only [Matrix.map_apply, Matrix.submatrix_apply, z612HoleMatrix, column612, A, of_apply, id_eq, entry612]
    exact congrArg (Int.castRingHom ℚ) (rowValue_eq_eval (amplitude612 v)
      (Fin.ofNat 6 (i.val/5)) (Fin.ofNat 5 i.val) (coordinatePair (j.val/15)) (coordinatePair j.val))
  rw [← e] at H
  exact H.trans (Matrix.rank_submatrix_le _ _ _)
private def z612SparseData : ℕ :=
  0x295665459454922505555a156456905911699a1494469245525555959155055955145a4a5191566025556a641062595695565564492946596
def z612Sparse (i : ℕ) : ℤ :=
  (((z612SparseData >>> (2*(i%225))) % 4 : ℕ) : ℤ) - 1
private def z612SparseRows : Array ℕ := #[21,27,26,25,20,22,23,28,16,18,17,15,29,19,24,12,13,11,10,14,8,7,6,5,9,3,0,2,1,4]
private def z612SparseCols : Array ℕ := #[224,223,222,221,220,219,218,217,209,208,206,205,203,194,193,179,178,177,175,164,134,133,131,130,119,74,73,72,71,59]
private def z612SparseB : Array ℕ := #[
  0x1a10000000138e000000138d0000000d070000000d070000000686000000000000000000010000001a10000000138b0000000d070000000684000000138c0000000d080000002716000000138a0000000d080000000d08000000068400000020930000002093000000000000000006840000001a100000000d08000000138b000000138c000000138c00000006840000000d08,
  0x1a10000000000200000000020000000d070000000d070000001a10000000000000000000010000001a1000000000000000000d070000001a1000000000000000000d08000000271600000000000000000d080000000d080000001a0f0000000d080000000d0800000000000000001a100000001a100000000d080000000000000000000000000000000000001a0f0000000d07,
  0x1a10000000271600000027160000000d080000000d080000001a10000000000000000000000000001a0f00000000000000000d070000001a0f00000000000000000d08000000000000000000000000000d080000000d080000001a0f0000000d080000000d0800000000000000001a0f0000001a100000000d080000000000000000000000000000000000001a0f0000000d07,
  0x1a0f000000271600000027160000000d080000000d080000001a10000000000000000000000000001a0f00000000000000000d080000001a0f00000000000000000d08000000000000000027160000000d080000000d080000001a0f0000000d080000000d0800000000000000001a0f0000001a0f0000000d080000000000000000000000000000000000001a0f0000000d08,
  0xd07000000138c000000138c0000001a0f0000001a0f0000002094000000000000000027160000000d07000000138c0000001a100000002093000000138c0000001a0f0000000000000000138a0000001a100000001a0f000000209300000006840000000684000000271600000020930000000d070000001a0f000000138b000000138b000000138c00000020930000001a10,
  0x1a0f000000271600000027160000000d080000000d080000001a0f000000000000000000000000001a0f00000000000000000d080000001a0f00000000000000000d08000000000000000000000000000d080000000d080000001a0f0000000d080000000d0800000000000000001a0f0000001a0f0000000d070000000000000000000000000000000000001a0f0000000d08,
  0x1a10000000271300000027140000000d090000000d090000001a10000000000000000000000000001a0f00000000000000000d070000001a0f00000027160000000d08000000000100000000000000000d080000000d080000001a0f0000000d080000000d0800000000010000001a0f0000001a100000000d080000000000000000000000000027160000001a0f0000000d07,
  0x138f000000138e00000027160000002716000000138c000000000000000000010000000001000000138b0000000000000000138c000000138c00000000000000002716000000138b00000000000000000000000000138c000000138b000000138b0000000000000000138c00000000000000000000000000138b000000138c000000138c000000138c0000000000,
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000002716000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000271600000000010000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000002716000000000000000000000000000001000000271600000000000000000001000000271600000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x27160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027160000000001000000000000000000000000002716000000000000000000000000002716000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2716000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2716000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000027160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x27160000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x271600000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2716000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000001000000271600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x271600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000001000000000000000027160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000001000000271600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
private def z612SparseP : Array ℕ := #[
  0x3fac7700008f440bc0008f419a50007f5199b0007f5199b0006f6dd04000000000000000027170003fac7700002fbee7d0001fd3ca10006f68ed60002fc15940001fd63b80005f7dcfa0002fbee7d0001fd63b80001fd63b80006f68ed60004f952350004f9523500000000000006f68ed60003fac7700001fd63b80002fbee7d0002fc15940002fc15940006f68ed60001fd3ca2,
  0xbefb9f4000befe10b000befb9f40005f7dcfa0005f7dcfa000befe10b00000000000000002717000befb9f400000000000005f7dcfa000befb9f400000000000005f804110005f7dcfa0005f7dcfa0005f804110005f80411000befb9f40005f804110005f804110000002717000befb9f4000befb9f40005f7dcfa000000000000000000000000000000000bef92de0005f7dcfa,
  0x3fac7700005f7dcfa0005f7dcfa0007f540b20007f540b20003fac770000000000000000000000003faa05900000000000001fd3ca10003faa0590005f7dcfa0001fd63b8000000271700000000000001fd63b80001fd63b80003faa0590001fd63b80001fd63b800000027170003faa0590003fac7700001fd63b8000000000000000000000005f7b5e40003faa0590001fd3ca1,
  0x1fd63b80002fc8ad90002fc63c20003fac7700003fac7700004f9a06300000000000005f804110001fd8acf0008f3cb770003fac7700004f9794c0002fc15940003fac7700005f7dcfa0002fbee7d0003fac7700003fac7700004f9794c0000fed8f30000fed8f30005f7dcfa0004f9794c0001fd63b80003faa0590002fbee7d0002fbee7e0002fc15940004f9794c0003fac770,
  0x5f7dcfa000befb9f4000befb9f4000befb9f4000befb9f40017df73e800000000000005f7dcfa0005f7dcfa0005f7dcfa0005f7dcfa000befb9f4000befb9f40005f7dcfa0005f7dcfa0005f7dcfa000befb9f40005f7dcfa000befb9f40005f7dcfa0005f7dcfa0005f7dcfa000befb9f40005f7dcfa0005f7dcfa0005f7b5e40005f7dcfa000befb9f4000befb9f40005f7dcfa,
  0x3faa0590005f7dcfa0005f7dcfa0001fd63b80001fd63b80003fac770000000000000000000000003faa05900000000000001fd63b80003faa05900000000000001fd63b8000000000000000027170001fd63b80001fd63b80003faa0590001fd63b80001fd63b800000000000003faa0590003faa0590001fd3ca20000000000000000000000000000000003faa0590001fd63b8,
  0x3fac7700008f440bc0008f419a50007f5199b0007f5199b0006f6dd04000000000000000027170003fac7700002fbee7d0001fd63b80006f68ed60002fc15940001fd63b80005f7dcfa0008f3a4600001fd63b80001fd63b80006f68ed60004f952350004f9523500000000000006f68ed60003faa05a0001fd63b80002fbee7d0002fc15940002fc15940006f68ed60001fd63b8,
  0x3fac7700005f82b280005f82b280007f5199b0007f5199b0003fac770000000000000000027170003fac77000000000000001fd3ca10003fac77000000000000001fd63b8000000271700000000000001fd63b80001fd63b80003faa0590001fd63b80001fd63b800000000000003faa05a0003fac7700001fd63b80000000000000000000000000000000003faa0590001fd3ca1,
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x5f7dcfa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f7dcfa0005f7dcfa000000000000000000000005f7dcfa000000000000000000000005f7b5e4000000271700000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2717000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000271700000027170000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x5f7dcfa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f7dcfa0005f7dcfa000000000000000000000005f7dcfa0005f7b5e400000000000005f7dcfa0005f7dcfa00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x27170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027170000002717000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x5f7dcfa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027170005f7b5e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2717000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x5f7b5e40000002717000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x5f7b5e400000000000000002717000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x5f7b5e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x271700000027170005f7b5e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x27170000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x5f7b5e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2717000000271700000000000005f7b5e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x271700000027170005f7b5e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x27170000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

theorem z612_sparse_amplitude_values (j : Fin 225) :
    z612Sparse j = -1 ∨ z612Sparse j = 0 ∨ z612Sparse j = 1 := by revert j; decide +kernel

theorem z612_hole_syzygy_rank_30 : ((z612HoleMatrix z612Sparse).map (Int.castRingHom ℚ)).rank = 30 := by
  apply rank612_of_minor (fun i => z612SparseRows[i]!) (fun i => z612SparseCols[i]!)
    (fun i => z612SparseB[i]!) (fun i => z612SparseP[i]!)
  decide +kernel
private def z612OnLocusData : ℕ :=
  0x15555518555552055555494555556255555519555558a5555561455555a2555554aa55555009555546a55555659555550155555aa15555556
def z612OnLocus (i : ℕ) : ℤ :=
  (((z612OnLocusData >>> (2*(i%225))) % 4 : ℕ) : ℤ) - 1
private def z612OnLocusRows : Array ℕ := #[1,2,3,4,8,0,7,9,11,12,13,6,16,17,14,18,19,21,22,23,24,26,27,28,10,5,29,15,20,25]
private def z612OnLocusCols : Array ℕ := #[0,1,2,3,4,15,16,17,18,19,30,31,33,34,45,46,47,48,49,60,61,62,63,64,75,76,77,90,105,120]
private def z612OnLocusB : Array ℕ := #[
  0x2716000000138a00000027160000002716000000138900000027150000000000000000138c000000138d000000138b000000138a0000002716000000271600000000000000000000000000138c00000000000000000000000000138a000000138d00000000010000002715000000271600000027140000000000000000271600000000000000000000000000138b0000000000,
  0x1a100000001d50000000138b0000001a0e00000009c600000006840000001d51000000068400000000010000002093000000138b0000001a0f00000023d50000001d5100000009c600000006840000001d5100000009c60000000342000000138b00000003420000000d080000001d52000000104a0000000000000000138b0000001d51000000138c00000020930000001d51,
  0x1d4f000000138b000000271500000009c5000000138b0000001d51000000138c0000000002000000138b000000138a000000271600000009c50000001d5100000009c6000000138c0000001d5100000009c60000001d50000000138c0000001d5200000027160000001d510000001d500000000000000000138b0000001d51000000138c000000138b0000001d51,
  0xd06000000271600000000000000000d0700000027150000000d0600000000000000000d0800000000010000001a0f00000027160000000d070000000d07000000000000000000000000000d08000000000000000000000000001a0e00000000010000001a100000001a0e00000027160000000d0500000000000000000000000000000000000000000000001a0f0000000000,
  0x2715000000138a00000027160000002716000000138800000027140000000000000000138c000000138d000000138b000000138a0000002716000000271600000000000000000000000000138c000000000000000000000000001389000000138d00000000010000002715000000271600000027130000000000000000271600000000000000000000000000138b0000000000,
  0x271600000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3430000001d4f0000001d510000000342000000138d0000000d090000001d510000002093000000000000000023d400000009c4000000034100000016ce0000001d510000001d520000000d08000000138b0000001d5000000023d6000000138b0000000684000000104a000000138c0000000d090000001d510000000000000000138b000000000000000023d50000000000,
  0x1d530000001d500000001d510000001d52000000138e00000000030000001d51000000138b000000271600000009c500000009c50000001d5100000009c70000001d510000001d520000000000000000138b0000001d5000000009c7000000138b000000138c0000001d52000000138c00000000020000001d510000000000000000138b000000000000000009c60000000000,
  0x1a0f000000000200000000000000001a1000000000000000001a0f00000000000000001a0f00000027160000000d0800000000010000001a100000001a10000000000000000000000000001a0f000000000000000000000000000d0800000000000000000d070000000d0800000000000000001a1000000000000000000000000000000000000000000000000d080000000000,
  0x1a10000000000100000000000000001a1000000000010000001a1000000000000000001a0f00000027160000000d0800000000010000001a100000001a10000000000000000000000000001a10000000000000000000000000000d0800000000000000000d080000000d0700000000000000001a1000000000000000000000000000000000000000000000000d080000000000,
  0x2716000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x138c000000138b0000000000000000138c000000138c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000002716000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x27160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138c000000138c0000000000000000138b000000138a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x271600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x684000000138c000000138b000000068300000027160000001a0e000000138c0000001a1000000000010000002094000000138c00000006840000000683000000138c000000138c0000001a0f0000000000000000138b000000209300000000000000000d07000000209300000000000000001a0f000000138c00000000000000000000000000000000000020930000000000,
  0x684000000138b000000138b000000068300000027160000001a0e000000138c0000001a1000000000010000002093000000138b00000006830000000683000000138c000000138c0000001a0f0000000000000000138b000000209300000000000000000d07000000209300000000000000001a0f000000138c00000000000000000000000000000000000020930000000000,
  0x27150000000000000000000000000000000000000000000000000000000000000000000000000000271600000027150000002716000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x27150000000000000000000000000000000000000000000000000000000000000000000000000000000000000027160000002716000000271600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2716000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x16cd00000009c700000009c500000016cc000000138b0000000d070000001d510000000d08000000138d00000023d600000009c700000016ce00000016cd00000009c600000009c70000002093000000138b00000009c4000000104900000000000000001a0f00000023d50000000000000000209300000009c600000000000000000000000000000000000023d5000000138b,
  0x16ce00000009c700000009c500000016cd000000138b0000000d070000001d520000000d08000000138c00000023d600000009c700000016ce00000016cd00000009c600000009c70000002093000000138b00000009c4000000104900000000000000001a0f00000023d50000000000000000209300000009c600000000000000000000000000000000000023d5000000138b,
  0x100000000000000000000000000000000000000000000002716000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x271500000000000000000000000000000000000000000000000000000000271600000027160000002716000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2716000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xd08000000138c00000000000000000d08000000138c0000000d0800000000000000002093000000138b0000000684000000138c0000000d080000000d08000000000000000000000000002093000000000000000000000000000684000000138b0000001a0f0000001a1000000000000000000d08000000000000000000000000000000000000000000000006840000000000,
  0xd07000000138d00000000000000000d08000000138b0000000d0700000000000000002093000000138b0000000684000000138c0000000d080000000d08000000000000000000000000002093000000000000000000000000000684000000138b0000001a0f0000001a1000000000000000000d08000000000000000000000000000000000000000000000006840000000000,
  0x2716000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x27160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x271600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
private def z612OnLocusP : Array ℕ := #[
  0x12e621b30016614207000befb9f40012e5fa9c00106916df000cedf68b000d6debd50009f2f298000eec6be4001cd8ed340014e35e540018de25c40014640566000a72246f0007765d09000feaa87b000d6dc4be000775c0ad000c6ec4b40005f8523f000c6f61100016e0c20c001069b33b001463b7380002fc15940008f3cb77000479f9470002fc15940016e0e923000a71af2b,
  0xfeacf92000d6dc4be000eeba871000feaa87b000a71d641000cee92e7001365c8cf0012e6be0f0011e881780010e9816e0008f3f28e000feaf6a9000e6d12f6000a71fd580007765d09000cef082c000a71d6410007759996000f6b015f0008f440bc000973c0c10013e521bd000d6e12ec00116865170005f804110008f3cb77000775e7c40002fc15940010e95a58000775e7c4,
  0x9f27d530008f3cb77000befb9f40009f27d530008f3a4600009f2563c0008f3f28e0009f2cb81000bf05650000ded44c30005f7dcfa0009f2a46a000cee92e70005f82b280005f8523f0009f2cb810005f804110005f7dcfa000af108180005f82b280004f9a063000ded1dac0008f419a5000cee44b90005f7dcfa0005f7dcfa0002fc15940000002718000ded44c30002fc1594,
  0x11e796ee0014e3373d0011e796ee0011e796ee0014e3373d0011e76fd7000befb9f40014e3ac82000eebf69f0014e3856b000eeb5a430011e796ee0017df73e8000eebcf88000eebf69f000eebcf880008f3cb77000eeb815a0014e35e540008f419a5000befe10b0017df4cd10011e796ee0011e748c0000befb9f40005f7dcfa0005f7b5e400000000000014e3856b0000000000,
  0xdeccf7e0005f7dcfa0005f7dcfa0007f5199b0005f7b5e30007f4f28400000000000007f540b20005f804110003faa0590005f7dcfa0007f5199b0007f5199b000000000000000000000007f540b2000000000000000000000003fa79420005f804110003fac7700009f2563c0005f7dcfa0007f4cb6d00000000000005f7b5e4000000000000000000000003faa0590000000000,
  0x47a6e8c000a71d641000a71d64100047a47750002fc8ad90005f8523f00047a47750008f440bc000bf0082200077635f2000775e7c4000a71fd58000d6debd5000a72246f000a724b860005f82b280008f3cb770010698c240007765d090002fbee7d0002fc1594000a72246f0002fc15940005f8795600047a205f00000000000002fbee7d000000000000077635f20000000000,
  0x7f5199b000d6dc4be0002fbee7d0007f5199b000a71af2a0004f92b1e000479f9470007f567c90002fc3cab0009f27d53000befb9f40007f540b20009732465000479f94700017e0aca0007f567c9000479f94700017e0aca000578840c0005f80411000874c0b70009f2a46a000a71d6410006770ed200000000000002fbee7d000479f9470002fc15940009f27d53000479f947,
  0x9f27d53001365538a0008f3cb77000fea3336000a7160fc000cee1da2000479f947000fea81640008f440bc0007f540b2000bef92dd000fea5a4d000b70881d000479f94700017e0aca000fea8164000479f94700017e0aca000972d637000bf00822000c6f39f90013e4d38f000a71d642000e6c015500000000000008f3cb77000479f9470002fc15940007f540b2000479f947,
  0x5f7b5e400000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x67784160007760edb000479f94700067784160005f8523f0007f58ee0000479f947000ded1dac0008f3cb770008747289000479f9470006775cff0009737293000479f94700047a205e000af12f2f0002fbee7d000479d230000874c0b70005f7dcfa0006f68ed7000874e7ce0002fc15940007f58ee0000479f94700000000000002fbee7d000000000000087499a00000000000,
  0x3faa0590005f82b2800000000000003fac7700005f7dcfa0003faa05900000000000009f27d530005f7dcfa0001fd63b80005f804110003fac7700003fac770000000000000000000000009f27d53000000000000000000000001fd63b80005f7b5e40007f5199b000ded1dac00000000000003fac77000000000000000000000000000000000000000000001fd63b80000000000,
  0x5f7dcfa00077599960008f3cb77000bef92dd00047984020008f37d49000479f9470005f82b280002fc8ad90005f804110005f7b5e3000befb9f4000775e7c4000479f94700017e0aca0005f82b28000479f94700017e0aca00077572800005f8523f00047a4775000bef92dd000a71fd58000a7139e500000000000008f3cb77000479f9470002fc15940005f80411000479f947,
  0x5f7b5e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x5f7dcfa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fc15940002fc159400000000000002fbee7e0002fc1594000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x47a4775000479d230000479f94700047a205e0002fc63c20005f8523f000479f9470002fc15940005f7dcfa00017e0aca00017de3b3000479f94700017e58f8000479f94700047a205e00000027180002fbee7d000479d23000017e58f80002fbee7d0002fc1594000a71d6410002fc15940000007545000479f94700000000000002fbee7d000000000000017e31e10000000000,
  0x1000000000000000000000005f7dcfa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x5f7dcfa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027180000002717000000000000000027170005f7dcfa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x5f7b5e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xfeb1dc0008f3cb770002fbee7d0000fe8ac50005f7dcfa0003fa79420002fc15940003fac77000000027170004f9794c0008f3cb770006f667c00006f667bf0002fc15940002fc15940003faa05900000000000002fbee7d0004f9523500000000000001fd3ca10004f9523500000000000003faa0590002fc15940000000000000000000000000000000004f952350000000000,
  0xfeb1dc0008f3cb770002fbee7d0000fe8ac50005f7dcfa0003fa79420002fc15940003fac7700000002717000af12f2f0008f3a4610006f667bf0000fe8ac50002fc15940002fc15940003faa05900000000000002fbee7d0004f9523500000000000001fd3ca10004f9523500000000000003faa0590002fc15940000000000000000000000000000000004f952350000000000,
  0xfeb1dc0008f3cb770002fbee7d0000fe8ac50005f7dcfa0003fa79420002fc15940003fac77000000027170004f952360002fc15940000feb1dc0006f667bf0002fc15940002fc15940003faa05900000000000002fbee7d0004f9523500000000000001fd3ca10004f9523500000000000003faa0590002fc15940000000000000000000000000000000004f952350000000000,
  0x5f7b5e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x973246500017e31e100017de3b300037b476b0002fbee7d0001fd3ca1000a71d6410007f5199c0008f419a5000578d23a00017e31e100037b6e8200037b476b00017e0aca00017e31e10004f952350002fbee7d00017dbc9c00027c958f00000000000003faa059000578ab2300000000000004f9523500017e0aca000000000000000000000000000000000578ab230002fbee7d,
  0x37b6e8200017e31e100017de3b300037b476b0002fbee7d0001fd3ca1000479f9480001fd63b80008f3f28e000578d23a00017e31e100037b6e8200037b476b00017e0aca00017e31e10004f952350002fbee7d00017dbc9c00027c958f00000000000003faa059000578ab2300000000000004f9523500017e0aca000000000000000000000000000000000578ab230002fbee7d,
  0x5f7b5e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1fd63b80008f3f28e00000000000001fd63b80002fbee7e0001fd63b800000000000004f952350002fbee7d0000feb1dc0002fc15940001fd63b80001fd63b8000000000000000000000004f95235000000000000000000000000feb1dc0002fbee7d0003faa0590003fac77000000000000001fd63b800000000000000000000000000000000000000000000feb1dc0000000000,
  0x100000000000000000000000000000000000000000005f7dcfa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x5f7b5e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x5f7b5e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x5f7b5e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

theorem z612_hole_syzygy_rank_30_particle_fixed : ((z612HoleMatrix z612OnLocus).map (Int.castRingHom ℚ)).rank = 30 := by
  apply rank612_of_minor (fun i => z612OnLocusRows[i]!) (fun i => z612OnLocusCols[i]!)
    (fun i => z612OnLocusB[i]!) (fun i => z612OnLocusP[i]!)
  decide +kernel

noncomputable def z612EvaluatedRows {K : Type*} [CommRing K] (t : DoubleExc 6 6 → K) :
    Matrix (Fin 30) (QuadExc 6 6) K :=
  .of fun i α => MvPolynomial.eval t (z612HoleRow K (Fin.ofNat 6 (i.val/5)) (Fin.ofNat 5 i.val) α)

theorem z612_jacobian_corank_on_rank_locus {K : Type*} [Field K] (t : DoubleExc 6 6 → K)
    (hz : ∀ α, MvPolynomial.eval t (ccdQuad K 6 6 α) = 0) (hr : (z612EvaluatedRows t).rank = 30) :
    (ccdJacobian K 6 6 t).rank ≤ 195 ∧
      30 ≤ Module.finrank K (LinearMap.ker (ccdJacobian K 6 6 t)ᵀ.mulVecLin) := by
  let J := ccdJacobian K 6 6 t
  have hj : z612EvaluatedRows t * J = 0 := by
    ext i e
    have H := congrArg (fun q => MvPolynomial.eval t (MvPolynomial.pderiv e q))
      (z612_hole_rows_linear_syzygies K (Fin.ofNat 6 (i.val/5)) (Fin.ofNat 5 i.val)).2
    simpa [Matrix.mul_apply, z612EvaluatedRows, J, ccdJacobian, map_sum, Derivation.leibniz, hz] using H
  have hc : Fintype.card (QuadExc 6 6) = 225 := by rw [card_quadExc]; decide
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero hj
  rw [hr, hc] at h
  have hn := Jᵀ.mulVecLin.finrank_range_add_finrank_ker
  change Jᵀ.rank + _ = _ at hn
  rw [rank_transpose, Module.finrank_pi, hc] at hn
  change J.rank ≤ 195 ∧ 30 ≤ Module.finrank K (LinearMap.ker Jᵀ.mulVecLin)
  omega

private def ePair {m n : ℕ} (f : Fin m ↪o Fin n) (p : Pair m) : Pair n :=
  ⟨(f p.val.1,f p.val.2),f.strictMono p.property⟩

private def firstTwo : Fin 3 → Pair 4 :=
  ![⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(0,3),by decide⟩]
private def lastTwo : Fin 3 → Pair 4 :=
  ![⟨(2,3),by decide⟩,⟨(1,3),by decide⟩,⟨(1,2),by decide⟩]

private theorem particle_fixed_zero {K : Type*} [CommRing K] (t : DoubleExc 6 6 → K)
    (ht : ∀ e : DoubleExc 6 6, e.2.val.1 ≠ 0 → t e = 0) (α : QuadExc 6 6) :
    MvPolynomial.eval t (ccdQuad K 6 6 α) = 0 := by
  let H := α.1.val.orderEmbOfFin α.1.property
  let V := α.2.val.orderEmbOfFin α.2.property
  simp only [ccdQuad, map_sum]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  let h := ePair H (firstTwo a)
  let h' := ePair H (lastTwo a)
  let p := ePair V (firstTwo b)
  let p' := ePair V (lastTwo b)
  have hp : p'.val.1 ≠ 0 := by
    have ha : ∀ b : Fin 3, 0 < (lastTwo b).val.1 := by decide
    exact (lt_of_le_of_lt (Fin.zero_le (V 0)) (V.strictMono (ha b))).ne'
  change MvPolynomial.eval t (signedValue (decide (a=1) ^^ decide (b=1))
    (MvPolynomial.X (h,p)*MvPolynomial.X (h',p') + MvPolynomial.X (h,p')*MvPolynomial.X (h',p))) = 0
  unfold signedValue
  split <;> simp [ht (h,p') hp, ht (h',p') hp]

set_option maxRecDepth 4096 in
private theorem mapRows612 (x : ℕ → ℤ) :
    (z612HoleMatrix x).map (Int.castRingHom ℚ) =
    z612EvaluatedRows (fun e => (amplitude612 x e : ℚ)) := by
  ext i α
  let c := Fin.ofNat 6 (i.val/5)
  let a := Fin.ofNat 5 i.val
  let idx (z : Fin 4 × Pair 6) :=
    (localQuad ((Fin.succAboveOrderEmb (a.succAbove z.1)).trans (Fin.succAboveOrderEmb c)),missingQuad z.2)
  let term (R : Type) [CommRing R] (z : Fin 4 × Pair 6) : MvPolynomial (DoubleExc 6 6) R :=
    if idx z = α then signedValue (localSign a z.1 z.2) (MvPolynomial.X (localVar c a z.1 z.2)) else 0
  dsimp only [Matrix.map_apply, z612HoleMatrix, z612EvaluatedRows, of_apply, Int.coe_castRingHom]
  change ((MvPolynomial.eval (amplitude612 x) (∑ z, term ℤ z) : ℤ) : ℚ) =
    MvPolynomial.eval (fun e => (amplitude612 x e : ℚ)) (∑ z, term ℚ z)
  rw [map_sum, map_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hm : idx z = α <;> cases hsg : localSign a z.1 z.2 <;> simp [term,hm,signedValue,hsg]

theorem z612_nonempty_corank_locus :
    ∃ t : DoubleExc 6 6 → ℚ, (∀ α, MvPolynomial.eval t (ccdQuad ℚ 6 6 α) = 0) ∧
    (z612EvaluatedRows t).rank = 30 ∧ (ccdJacobian ℚ 6 6 t).rank ≤ 195 := by
  let t (e : DoubleExc 6 6) : ℚ := amplitude612 z612OnLocus e
  have ht : ∀ e : DoubleExc 6 6, e.2.val.1 ≠ 0 → amplitude612 z612OnLocus e = 0 := by decide +kernel
  have hz := particle_fixed_zero t (fun e he => by dsimp [t]; rw [ht e he]; simp)
  have hr := z612_hole_syzygy_rank_30_particle_fixed
  rw [mapRows612] at hr
  exact ⟨t,hz,hr,(z612_jacobian_corank_on_rank_locus t hz hr).1⟩

/- Splitting off particle 7 gives 35 linear equations in its 42 amplitudes.
The eight particle contractions give eight columns killed by this matrix. -/
private def signedPairCode (h a b : ℕ) : ℤ :=
  if a = b then 0 else
    let u := min a b
    let v := max a b
    let k := h*28 + (u*(15-u)/2 + v-u-1)
    if a < b then ((k+1 : ℕ) : ℤ) else -((k+1 : ℕ) : ℤ)

private def triple : ℕ → List ℕ :=
  lookupTable%[
  [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6],
  [0, 3, 4], [0, 3, 5], [0, 3, 6], [0, 4, 5], [0, 4, 6], [0, 5, 6], [1, 2, 3], [1, 2, 4], [1, 2, 5],
  [1, 2, 6], [1, 3, 4], [1, 3, 5], [1, 3, 6], [1, 4, 5], [1, 4, 6], [1, 5, 6], [2, 3, 4], [2, 3, 5],
  [2, 3, 6], [2, 4, 5], [2, 4, 6], [2, 5, 6], [3, 4, 5], [3, 4, 6], [3, 5, 6], [4, 5, 6]]

theorem z412_triple_coordinates : ∀ t : Fin 35, triple t = (basis 7 3)[t.val]! := by decide +kernel

private def offCode (t k : ℕ) : ℤ :=
  let h := (k/7+3)%6
  let d := k%7
  let s := triple t
  let a := s[0]!
  let b := s[1]!
  let c := s[2]!
  if d = a then signedPairCode h b c else if d = b then -signedPairCode h a c
    else if d = c then signedPairCode h a b else 0

private def contractionCode (k i : ℕ) := signedPairCode (k/7) (k%7) i

private def offFastBits : ℕ :=
  0x1ee587d2a150a85436ce8de542a150a85fa4184a8542a1514b0253950a8542a25e20992a150a85444c7916542a150a87a16d50fa542a150d83baa1bca8542a178935430950a8545200ea8a72a150a89608d5132542a151101faa22ca8542a1e6a82dbe150a85435d50776e2a150a85daa126c0542a151475401e98a8542a256a811cc150a85443d503f8a2a150a8543ccb8f7542a150a86b9e1b6a8542a150bb4a2fd50a8542a28e08a5aa150a8544ac492f542a150a88790226a8542a1e05f542a1f4a854350f6a85437950a85c25d50a8612a1514405aa1514e542a25027542a264a85443086a85445950a877aa0bea87c2a150d3541ed50dc542a16ea84baa180a85450d500b5453150a893aa04ea8982a1510b5410d5114542a150ef302a1eea8542a1a67c5436d50a8542dd30a85faa150a8a1831514b542a15127142a25ea8542a216445444d50a8772a1505f7aaa150d2542a0f6d9542a16ca85425d7aa85450950a805d2550a8932a1502796aa1510a542a08711542a150ee54181e8a8542a1a4a83e36150a8542d950985e2a150a8a12a01948542a15126540a258a8542a214a82244150a8542a1dc6179aa150a854348fad7542a150a85b26576a8542a1514206d1d50a8542a24c2995aa150a8544288b0f542a1d664542a150fa5433d00a8542a1bca859a7150a854309513f082a150a8a72a2462c542a151325441c90a8542a22ca8752a0c8a8543e150ce5420150a86e2a164a84e2a150c0544f95010542a298a8912a058a8544c151065412150a88a2a150ea32aa150f7542a19c81542a1b6a8542c93aa8542fd50a89f04550a8a5aa1512216aa1512f542a20c49542a226a874aa15064543d550cd542a100a86caa162a85427150bd544f550a8082a292a890aa1502c544b55105542a090a888aa150e95419550f4542a19aa840aa1b0a8542c5509d542f150a89eaa022a8a42a15121540b5512c542a20aa824aa220a8542a1d266543cd50a85433504a86baa150a858a7950bb542a1513d092a28ea8542a2422e544ad50a85441494a887aa1d0a8542a0c8f15433150a854201aaa8582a150a84e2e5513c542a15010a2aa240a8542a059295441150a8541221aa8543a150a832bc150a8662a150816a2a150b0542a13ab8542a278a85404688a85448150a816ca150a8822a15049862a150a8742a0ccef542a150cc54209a6a8542a160a84f2dd50a8544f15012a1aa150a8902a05d27542a151045412a16a8542a150e833bb950a8542a19883692a150a8542c13eb6542a150a89e04e84a8542a1512017c9950a8542a2084b852a1ca6a542a150a87d3250ca8542a150de56a8950a8542a185390b2a150a85453a3a32542a150a8994049ca8542a15116722a0d4a8542a1f0c85421950a85437158a8512a150a8604e15016542a1514c8e2a064a8542a261005413950a85445150e435aa150a87baa19087542a150db542b146a8542a17ea89c05d50a85452d511c19aa150a897aa2004f542a1511371aa1506a542a1eac7542a10ca85436556a85428950a85ecdd50a80b2a151498daa15032542a25aff542a09ca85444550e3541ad50a87a2a18ea843aa150d8542ad50a3542a178a89baa02ea854521511b540cd50a8962a1fea827aa15110542a1c66c542a1e6a85431d10a85435d50a855a9150a85daa151370c2a15147542a23634542a256a8543fca0a85443dc4a8542a0d4a878b1950a85421950d5552a150a8512a17336542a150165451634a8542a064a894bf950a854139510d5438950a835aa1e0a8632a150875435150aa542a146a85c2a26ca85405d51445446950a819aa250a87f2a1504f5443150a8712a0d8a877aa150c65422150d3542a154a8522a16ea8544d950185450d50a88d2a068a893aa150fe54141510b542a150e236aa1dca8542a18c895434950a8542a94aa85b2a150a89b0655142542a1511a1aaa24ca8542a1fc5154429c2a8542a1506a7631550a8542a10cd054aa150a8542896935542a150a80b50232a8542a15032923f550a8542a09d085438550a8541add6a862aa150a843b3d50a9542a150a359aa26aa8542a02f3f5446550a8540ce46a87eaa150a827c1d50a870aa1506c752a150c5542a110ce542a152a85429164a8544d550a80c4f950a88caa15034912a150fd542a0a106542a150e1541b5d2a8542a18aa844b3550a8542a550a558aa150a89aaa0333d542a15119540d642a8542a1faa828c1550a8542a1c26e742a150a85431514cc542a150a854a9960a8542a151350d4f150a8542a23236902a150a8543f4a504
private def offFast (i j : ℕ) : ℤ := (((offFastBits >>> (9*(42*i+j))) % 512 : ℕ) : ℤ) - 168

theorem z412_off_plane_coordinates : ∀ t : Fin 35, ∀ k : Fin 42, offFast t k = offCode t k := by
  have h : allBelow (fun t => allBelow (fun k => offFast t k == offCode t k) 42) 35 = true := by
    decide +kernel
  exact fun t k => beq_iff_eq.mp (allBelow_iff.mp (allBelow_iff.mp h t t.isLt) k k.isLt)

def z412OffPlane {R : Type*} [AddGroup R] (x : ℕ → R) : Matrix (Fin 35) (Fin 42) R :=
  .of fun i k => slotValue x (offFast i k)

def z412Contractions {R : Type*} [AddGroup R] (x : ℕ → R) : Matrix (Fin 42) (Fin 8) R :=
  .of fun k j => slotValue x (contractionCode k j)

private structure Monomials where
  pos : List (ℕ × ℕ)
  neg : List (ℕ × ℕ)
  deriving Inhabited

private def Monomials.plus (a b : Monomials) : Monomials := ⟨a.pos ++ b.pos, a.neg ++ b.neg⟩
private def Monomials.flip (a : Monomials) : Monomials := ⟨a.neg,a.pos⟩
private def emptyTerms : Monomials := ⟨[],[]⟩
private def mono (a b : ℕ) := (min a b, max a b)
private def term (a b : ℕ) (minus : Bool) : Monomials :=
  if minus then ⟨[],[mono a b]⟩ else ⟨[mono a b],[]⟩
private def signedTerm (a b : ℤ) : Monomials :=
  if a = 0 ∨ b = 0 then emptyTerms else
    term (a.natAbs-1) (b.natAbs-1) (decide (a<0) ^^ decide (b<0))

private def blockSum (f : ℕ → Monomials) : ℕ → Monomials
  | 0 => emptyTerms
  | n+1 => (f n).plus (blockSum f n)

private def quadIndex (t i : ℕ) : ℤ :=
  let l := triple t ++ [i]
  if (triple t).contains i then 0 else
    permSign l * (((basis 8 4).toList.idxOf ((List.range 8).filter l.contains) : ℤ) + 1)

private def quadIndexFastBits : ℕ :=
  0x8c464646040812268b464688460b15298a460446460d172b89884646460e182c8746468481461b2f864608467f461d31858446467e461e3283460b0d464620348281460e46462135807f7e46464622367d46467a777146397c461246756f463b7b7a4646746e463c79461517466c463e78774618466b463f76757446466a464073461b1d204646427271461e21464643706f6e46224646446d6c6b6a4646464569464666635d534668462646615b514667664646605a50466546292b46584e466463462c46574d466261604646564c465f462f3134464a465e5d4632354649465c5b5a463646484659585756464647465546393b3e4246465453463c3f43464652515046404446464f4e4d4c464546464b4a494847464646
private def quadIndexFast (i j : ℕ) : ℤ := (((quadIndexFastBits >>> (8*(8*i+j))) % 256 : ℕ) : ℤ) - 70

theorem z412_oriented_quadruples : ∀ t : Fin 35, ∀ i : Fin 8,
    quadIndexFast t i = quadIndex t i := by decide +kernel

private def localOffBits : ℕ := 0x27a0a4e1c3871ac26e70e1c38988dc5270e1c680ee373870e25b84741c38719dc07d8e1c38712d24f70e1c38ce235b870e242770e293871905b871b9c388ee13b8a0e1c63702dc6c70e1c4750e27b870e318c71adc388ce1c279ae1c6270e05e970e1c4670a263870e313819a1c3870e232996e1c3871886e770e21ac70e1c52717c83870e373884e16387141c5e7041c38d8e1c425ae1c4f70e2f1170e35b882e1c2c7135c5d70e0838d2e1c4170b5c4c70e2eb822e343870e20ae712dc387174938cee203870e16497171c3870432b87101c385b21c38b8e1c11c8e1c3880e174770e1c5c704b1b870e1c405f19c3870e2e13c4e1eb270e1c38a564b3870e1c6e78e193870e28587059c3871b1c3c66e1c389ee2c1770e1c6b76e1c3270e26d770e0b3871a5c3b70cdc3898e2bb82ee1c6870e1db470e25b8715cc38719dd3870e19389359c387059c6570e9c3866e2438ace1c177191c3874e1a388ee1c567061c6370e1c3a6ae233870e2b197189cb870e1c328955c3870e0b6070e5c3870ce1b8aae1c382f7dc3872e1c3484e1c5570e0c5e70e1c3970d60b870e2ab83375c3870e1cb680e1c387154d5c
private def localOff (i j : ℕ) : ℤ := (((localOffBits >>> (7*(14*i+j))) % 128 : ℕ) : ℤ)-56

private def localContractionBits : ℕ := 0xe0e01040e2c816dfb9c051030897dbb35b81234918d5a74677038999cd97263c4e0a1ac382fdebb71c1bb76acd8af5aab8a8e0f20469d632a749c2148a16b3a3427b84aa57349d3664b70a97b595264478ce18368b121c28301c377ef9ebc76e9cb8
private def localContraction (i j : ℕ) : ℤ := (((localContractionBits >>> (7*(8*i+j))) % 128 : ℕ) : ℤ)-56

private def localIndex (h k : ℕ) :=
  if k < 28 then 28*h+k else 28*(h+3)+(k-28)

private def moveCode (h : ℕ) : ℤ → ℤ
  | .ofNat 0 => 0
  | .ofNat (k+1) => .ofNat (localIndex h k + 1)
  | .negSucc k => .negSucc (localIndex h k)

private theorem slot_move {R : Type*} [AddGroup R] (x : ℕ → R) (h : ℕ) (s : ℤ) :
    slotValue x (moveCode h s) = slotValue (x ∘ localIndex h) s := by
  cases s with
  | negSucc k => rfl
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ k =>
      have h₁ : 0 < Int.ofNat (localIndex h k+1) := Int.ofNat_succ_pos _
      have h₂ : 0 < Int.ofNat (k+1) := Int.ofNat_succ_pos _
      simp only [moveCode, slotValue, h₁.ne', h₂.ne', h₁, h₂, ite_true, ite_false]
      rfl

private def globalIndex (h u : ℕ) := if u < 7 then 7*h+u else 7*(h+3)+(u-7)
private def blockEquiv : Fin 3 × Fin 14 ≃ Fin 42 where
  toFun z := Fin.ofNat 42 (globalIndex z.1 z.2)
  invFun k := (Fin.ofNat 3 (k.val/7),Fin.ofNat 14 (if k.val < 21 then k.val%7 else 7+k.val%7))
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem blockCoordinates (t : Fin 35) (i : Fin 8) (z : Fin 3 × Fin 14) :
    offFast t (blockEquiv z) = moveCode z.1 (localOff t z.2) ∧
      contractionCode (blockEquiv z) i = moveCode z.1 (localContraction z.2 i) := by
  have a : ∀ t : Fin 35, ∀ z : Fin 3 × Fin 14,
      offFast t (blockEquiv z) = moveCode z.1 (localOff t z.2) := by decide +kernel
  have b : ∀ i : Fin 8, ∀ z : Fin 3 × Fin 14,
      contractionCode (blockEquiv z) i = moveCode z.1 (localContraction z.2 i) := by decide +kernel
  exact ⟨a t z,b i z⟩

private def localQTerms (j : ℕ) := blockSum (fun u =>
    term (quadSlot j u) (28+quadSlot j (5-u)) (decide (u=1 ∨ u=4))) 6

private def localSignedQuad (t i : ℕ) : Monomials :=
  let k := quadIndexFast t i
  let q := localQTerms ((k.natAbs-1)%70)
  if k = 0 then emptyTerms else if 0 < k then q else q.flip

private def Monomials.matches (a b : Monomials) : Bool :=
  decide ((a.pos ++ b.neg).Perm (b.pos ++ a.neg))

private theorem localContractionIdentity (t : Fin 35) (i : Fin 8) :
    (blockSum (fun k => signedTerm (localOff t k) (localContraction k i)) 14).matches
      (localSignedQuad t i) = true := by
  have h : allBelow (fun t => allBelow (fun i => (blockSum
    (fun k => signedTerm (localOff t k) (localContraction k i)) 14).matches (localSignedQuad t i)) 8)
      35 = true := by decide +kernel
  exact allBelow_iff.mp (allBelow_iff.mp h t t.isLt) i i.isLt

private def Monomials.value {R : Type*} [CommRing R] (x : ℕ → R) (a : Monomials) :=
  (a.pos.map (fun (i,j) => x i * x j)).sum - (a.neg.map (fun (i,j) => x i * x j)).sum

private theorem Monomials.sound {R : Type*} [CommRing R] (x : ℕ → R) {a b : Monomials}
    (h : a.matches b = true) : a.value x = b.value x := by
  have p := of_decide_eq_true h
  have g := (p.map (fun (i,j) => x i * x j)).sum_eq
  simp only [List.map_append, List.sum_append] at g
  unfold value
  linear_combination g

private theorem blockEval {R : Type*} [CommRing R] (x : ℕ → R) (f : ℕ → Monomials) (n : ℕ) :
    (blockSum f n).value x = sumUp (fun k => (f k).value x) n := by
  induction n with
  | zero => simp [blockSum, emptyTerms, Monomials.value, sumUp]
  | succ n ih =>
    rw [blockSum, sumUp, ← ih]
    simp only [Monomials.plus, Monomials.value, List.map_append, List.sum_append]
    ring

private theorem termEval {R : Type*} [CommRing R] (x : ℕ → R) (a b : ℕ) (sg : Bool) :
    (term a b sg).value x = if sg then -(x a * x b) else x a * x b := by
  rcases le_total a b with h|h <;> cases sg <;>
    simp [term, mono, Monomials.value, h, mul_comm]

private theorem signedTermEval {R : Type*} [CommRing R] (x : ℕ → R) (a b : ℤ) :
    (signedTerm a b).value x = slotValue x a * slotValue x b := by
  have e : emptyTerms.value x = 0 := by simp [emptyTerms, Monomials.value]
  by_cases ha : a = 0
  · simp [signedTerm,ha,e,slotValue]
  by_cases hb : b = 0
  · simp [signedTerm,hb,e,slotValue]
  rcases lt_or_gt_of_ne ha with h|h <;> rcases lt_or_gt_of_ne hb with g|g <;>
    simp [signedTerm, ha, hb, termEval, slotValue, h, g, h.not_gt, g.not_gt]

private theorem sumUp_fin {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    sumUp f n = ∑ i : Fin n, f i := by rw [← sumUp_eq, Fin.sum_univ_eq_sum_range]

private theorem localQSum {R : Type*} [CommRing R] (x : ℕ → R) (j : Fin 70) :
    ∑ h : Fin 3, (localQTerms j).value (x ∘ localIndex h) = z412Quadrics x j := by
  have bound : ∀ j : Fin 70, ∀ u : Fin 6, quadSlot j u < 28 ∧ quadSlot j (5-u.val) < 28 := by
    decide +kernel
  simp only [z412Quadrics,localQTerms,blockEval,termEval,sumUp_fin,Function.comp_apply,decide_eq_true_eq]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro u _
  simp [localIndex,(bound j u).1]

theorem z412_offPlane_mul_contractions {R : Type*} [CommRing R] (x : ℕ → R)
    (hz : ∀ i, z412Quadrics x i = 0) : z412OffPlane x * z412Contractions x = 0 := by
  ext t i
  rw [Matrix.mul_apply,Matrix.zero_apply]
  let f (k : Fin 42) := slotValue x (offFast t k) * slotValue x (contractionCode k i)
  change ∑ k, f k = 0
  rw [← blockEquiv.sum_comp f,Fintype.sum_prod_type]
  have block (h : Fin 3) : (∑ u : Fin 14, f (blockEquiv (h,u))) =
      (localSignedQuad t i).value (x ∘ localIndex h) := by
    have H := Monomials.sound (x ∘ localIndex h) (localContractionIdentity t i)
    rw [blockEval, sumUp_fin] at H
    rw [← H]
    apply Finset.sum_congr rfl
    intro u _
    dsimp only [f]
    rw [(blockCoordinates t i (h,u)).1, (blockCoordinates t i (h,u)).2,
      slot_move,slot_move,signedTermEval]
  simp_rw [block]
  let j := Fin.ofNat 70 ((quadIndexFast t i).natAbs-1)
  have zero := (localQSum x j).trans (hz j)
  simp only [j, Fin.ofNat] at zero
  by_cases h : quadIndexFast t i = 0
  · simp [localSignedQuad,h,emptyTerms,Monomials.value]
  by_cases hp : 0 < quadIndexFast t i
  · simpa only [localSignedQuad,h,hp,ite_false,ite_true] using zero
  · have flip (v : Monomials) (y : ℕ → R) : v.flip.value y = -v.value y := by
      simp [Monomials.flip,Monomials.value]
    simp only [localSignedQuad,h,hp,ite_false,flip,Finset.sum_neg_distrib]
    exact neg_eq_zero.mpr zero

private def offPlaneRows : Array ℕ := #[0,1,5,6,7,8,15,9,4,10,2,11,16,17,14,3,12,13,22,19,20,21,18,23,24,25,26,27,28,29,30,32,33,31,34]
private def offPlaneCols : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29,31,32,33,37,38,41]
private def offPlaneB : Array ℕ := #[
  0xa1d0000000f0b000000051a00000007ec00000024e5000000138e000000170c0000001f9600000011be0000002519000000003400000000000000000b6f000000061b00000008ab000000218b0000000000000000001a000000000000000000000000001009000000103e000000000000000010250000000000000000097b0000000e3a0000001d6d00000016250000001bf70000002195000000081f00000010f3000000208100000010be,
  0xe4400000020930000001ed700000008480000000d8800000009c4000000198d00000018ce00000011460000000a8a0000001087000000138b00000004820000000fc90000001b1d0000000a2500000000000000000844000000000000000000000000000d850000000a87000000138c000000023f0000000000000000133a000000150d00000016f50000001d5500000000c10000000e4900000005430000001d5300000019340000000cc7,
  0x109200000018490000001c1a00000018020000001afa0000001d55000000098600000011510000001368000000088a000000011b000000138a00000017c40000000e130000001bed0000001c120000000000000000008f000000000000000000000000001d920000000b21000000138a0000000a9600000000000000000d0100000013a30000000570000000048c000000248900000008c700000005920000000f0000000002f60000000de3,
  0x1870000000cdd0000001da9000000168600000014f100000009c10000000f880000000cc50000001ae3000000269b000000252a000000271500000008b6000000008f0000000fe90000000dc5000000000000000012970000000000000000000000000003fe000000021b000000138c000000030a000000000000000007d000000015280000000dbb000000182300000007f90000000d48000000010d000000228900000003c3000000246d,
  0x1bc40000000b6a00000026c30000001a5b00000025b300000013900000000401000000108e00000015f6000000140d000000157600000000010000000ad60000001cc100000017440000001e3900000000000000000aba0000000000000000000000000023160000001172000000000000000006bb00000000000000002438000000257a000000148000000018bd0000001559000000239600000008b90000000e5700000001200000001ffb,
  0x259000000006af000000096e000000109100000012260000001d56000000178f0000001a520000000c34000000007c00000001ed00000000020000001e610000002688000000172e00000005c70000000000000000148000000000000000000000000000231900000024fc000000138b000000240d00000000000000000bbb00000011ef00000005d00000000ef40000001f1e00000019cf000000260a000000048e0000000fc800000002aa,
  0x1a4c0000001fe9000000024100000024d60000000a8800000009c70000001c9200000020570000001ed400000006070000002294000000138a000000108b0000002656000000151300000007e6000000000000000024d7000000000000000000000000001e12000000198f000000138a0000001bd1000000000000000015700000001f92000000162f00000009c4000000235500000006c50000000cc900000009c80000001e750000000e49,
  0x16d0000000b9400000000e50000000c1e0000001e4400000000000000000e080000001c8e0000000c540000000b8200000000cf0000000002000000069d00000004e9000000226c0000001a9a000000000000000013f100000000000000000000000000058500000019dc000000000100000005eb00000000000000001c1500000025630000001db30000001df70000000e2100000024940000000ced000000091c000000030a0000000852,
  0x1fe9000000131c00000005e4000000072e0000000e540000001d4e00000006830000001d4f00000001f0000000209500000025c6000000271600000003e700000012e600000002a5000000242a000000000000000012e4000000000000000000000000000d050000000bba000000138c0000000c5e0000000000000000243300000018c300000017cb0000000c660000000daf00000023d50000001968000000072b00000017250000000877,
  0x128600000025e10000000e04000000191b0000001a220000001d490000001c910000000cbb00000022b500000005fa00000012ef000000000200000018550000000aff0000000d1e000000158500000000000000001d01000000000000000000000000000a8500000009ea000000138e000000006d0000000000000000231c000000238000000018210000001588000000179a0000001a4c000000187e000000251b0000000516000000122e,
  0x11a7000000237600000021a9000000126f00000000ce0000000002000000140c000000180f0000000438000000160b00000015420000000001000000267e00000016a60000000e9b00000023c800000000000000000aa000000000000000000000000000130d000000013400000000000000001dad00000000000000001abb00000017400000001e28000000029800000020790000000201000000009a000000247b00000007b30000000f3d,
  0x18890000001db000000019950000001a93000000020100000027150000000b0600000001810000000a8300000023990000000e05000000138a000000120a000000118b00000011190000000b4a00000000000000000704000000000000000000000000001c0e000000030200000000000000000f8700000000000000001bdc000000130c00000010ce0000000688000000168e000000188f0000000181000000209500000026db000000128a,
  0x6dc00000024320000000ee70000000b2f000000044e00000009c30000001d91000000023f00000007f50000000b0700000006b5000000138b0000001ef70000001cec00000022b10000001ca20000000000000000035b000000000000000000000000001d0f00000023c8000000138c000000206a0000000000000000182900000007b90000000842000000267400000025bd0000000ac6000000256f0000001432000000222d0000000d7a,
  0xbb800000019640000000bba0000001b5d0000000fa3000000138c0000000001000000138d00000003ea00000000020000001774000000271600000007d20000000bba0000001f48000000213a00000000000000000bbb000000000000000000000000000000000000177400000027160000000bba0000000000000000213c000000177400000015810000000bb90000001b5d000000138c0000000bbb0000001b5e000000213d00000003e9,
  0x242d0000000208000000051a00000014f300000017dd000000138e0000000a050000001f9600000011bf0000000b090000001a4400000000000000000b6f000000132400000022b7000000218b00000000000000000d22000000000000000000010000001d11000000103e0000000000000000031d000000000000000009780000001b42000000035c000000091e0000001bf7000000148d000000081f0000001dfa000000137b00000003b6,
  0xecb0000000f3b000000234f0000002453000000020300000009c90000000b060000000b49000000144f00000010090000002197000000138d000000259800000007c300000011040000001027000000000000000010ca000000000000000000010000001c12000000168e000000000000000005c6000000138c00000020ae000000130a0000001f7200000023d10000000cc70000000ec90000000b470000000342000000182c0000001c52,
  0xcda00000001990000001de5000000233c000000166000000009cc0000000b86000000235f00000004fa000000261f0000000fbe000000138a00000025010000000adc0000001fc8000000032200000000000000001b6c00000000000000000000000000080500000017c3000000138a000000237300000000000000000a9a00000016bd0000000cc2000000266b00000019b600000010cd0000001f6f0000001439000000028a0000000478,
  0x1870000000cdd0000001da9000000168600000014f100000009c10000000f880000000cc50000001ae3000000269b000000252a000000271500000008b6000000008f0000000fe80000000dc4000000000000000012970000000000000000000000000003fe000000021b000000138c000000030a000000000000000007d100000015280000000dbc000000182300000007f90000000d48000000010d000000228900000003c4000000246d,
  0x1e70000000d7800000018f3000000011a000000264b000000138d000000130a00000022960000000f57000000110c00000011d80000000000000000009b00000023fa000000187a0000000d17000000271600000008ec00000000010000000000000000140c00000025e400000000000000001cf90000000000000000161a0000000fd5000000263d00000010ef0000001a29000000118b00000012f20000001628000000020b0000000450,
  0x2940000000778000000269900000013fa000000117300000009cb000000199000000018d200000020f30000001e0e0000002032000000000200000023cb000000040d00000022d2000000238d00000000000000001017000000138b00000000000000000d8c0000001a29000000138b0000001da3000000000000000018f700000024ad00000014f3000000118f000000200500000021d40000000d15000000157f0000001f0300000008e1,
  0x4f1000000032a0000001d020000000a1400000005200000001d540000000a8600000006ca0000001fbb00000021190000001bf7000000138a0000001e6100000020040000000a4b00000023220000000000000000218800000000000000000000000000090500000024fd000000138a0000000377000000000000000015960000001ef70000001ca6000000157d0000000b940000002055000000128000000025270000000c8a000000092d,
  0x1e200000026fc0000001fcb000000072a00000005690000001392000000120e000000060200000012b10000001f8300000006a90000001391000000194400000019db0000000a96000000020c0000000000000000034f0000000000000000000000000015160000001ba8000000000000000004d6000000000000000009740000000098000000033f00000007c3000000043300000021110000000dd40000001f3e0000001ba000000018ab,
  0x2464000000006500000014fe00000011c600000014c40000001d660000000a8d00000006ca000000103600000020f70000000c7000000013970000002639000000182d00000001f200000026ec000000000000000019b800000000000000000000000000091c0000001557000000138a00000022d00000000000000000191b0000000f4e00000001240000000d88000000135f00000020500000000aad00000005d1000000105500000020a9,
  0x253d00000010f4000000174c0000001cdd0000001e9f0000001d5b0000001586000000085900000012c90000001daa00000012880000002712000000018a000000124200000023770000001714000000000000000009490000000000000000000000000025100000001090000000138a0000001ad700000000000000001a080000001a880000000e3300000023d40000001a5200000011d20000001bd500000016df0000001bd60000000445,
  0x199700000015290000001f2b00000015040000000eec0000001d4b000000158c000000084000000022670000001d940000002228000000138a00000020c30000001a1f00000003d70000001300000000000000000024a1000000000000000000000000001186000000202c000000138c000000229b0000000000000000161b00000016aa00000002770000000498000000127f00000011ca00000023a10000000efc000000181600000013e3,
  0x107b00000009a1000000062200000013a5000000036c0000000012000000070a0000000487000000083a0000000f6f0000001fc50000001396000000073f000000084c00000020780000000a4d00000000000000000fd800000000000000000000000000202700000018a600000027160000001c700000000000000000148d000000149f00000005ef000000012c00000014ba00000008820000000c5400000025be0000001bca0000000625,
  0x22f0000000158e0000000d5b00000026bb000000175d00000009ca000000249600000006c800000000780000001a8f00000016c4000000138c00000006ed0000001d6900000014a5000000176700000000000000001eed00000000000000000000000000028400000005b7000000138b0000000de600000000000000001d58000000204400000006770000001fe70000001b36000000134c00000002dc0000001ab7000000074d00000003f7,
  0x12a40000000736000000000f0000000ce40000000dcd0000001d650000001e8c0000001eed0000001c27000000101b000000025600000027160000000e300000001f2b00000001b100000018220000000000000000012c0000000000000000000000000008870000001e66000000138a00000009be000000000000000001630000001ad0000000235900000000970000001c6b000000225c00000022c000000012f50000000c43000000109d,
  0x1b110000001e1800000009040000001e110000000302000000138c00000024150000000c0700000006040000000482000000150d000000138c0000001b10000000241400000006000000001f9000000000000000000a86000000000000000000000000000302000000180e0000000000000000211400000000000000001b1000000009050000000a870000002715000000180e0000001b100000000c070000000000000000180e000000120b,
  0x157000000003a1000000056e00000014a800000026490000002715000000130b0000000f0800000022df000000110c00000011d5000000271600000000990000001071000000187c000000035000000000000000001c7700000000000000000000000000140a00000025e30000000000000000096a00000000000000000c5c0000000fd700000008ee000000247f000000069e0000002516000000267d000000029c0000001f6300000017da,
  0x116f0000001abb000000086b0000001ead0000000d3c0000000001000000120a00000006050000000ad30000000c0800000025e3000000000000000009a000000002670000001a7c00000021610000000000000000267d00000000000000000000000000150c00000013d9000000000000000014730000000000000000155c0000001fdf00000012f400000017740000001baa00000021140000001d780000000fa4000000004c00000010d7,
  0x16fc00000013b400000012e800000007180000001742000000000400000022150000000d890000001860000000218e0000001de4000000138e00000015a80000000bec00000021630000000b8f0000000000000000227b00000000000000000000000000050700000022e1000000000000000013f6000000000000000003fd00000009d100000018ae00000010e90000001726000000269600000024fc0000001624000000261c0000001f61,
  0x1e70000000d7a00000018f3000000011a000000264b000000138d000000130b00000022960000000f57000000110b00000011d80000000000000000009b00000023fa000000187a0000000d18000000000000000008ec00000000000000000000000000140c00000025e400000000000000001cf9000000000000000016180000000fd5000000263c00000010ef0000001a29000000118b00000012f2000000162800000002090000000450,
  0x138c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138c0000000000000000138c00000000000000000000000000000000000000000000000000000000138c0000000000,
  0x11700000000732000000086b0000001eac0000000d3c0000000001000000120a00000006050000000ad30000000c0800000025e3000000000000000009a000000002670000001a7c0000000dd80000000000000000267d00000000000000000000000000150c00000013d900000000000000001473000000000000000001ce0000001fdf000000267d00000017740000001baa00000021140000001d780000000fa400000013d500000010d7]
private def offPlaneP : Array ℕ := #[
  0xed3883f0011f10e80000bc854c6000e187b30000b317802000d6e611a00110f389f0008d84f4b000bb95df80007be2143000b759214000befb9f40008c56027000c62dbb2000c794de7000d2e3f5e00000000000008b72ccc000000000000000000000009ca2d9b000952ec700008f440bc00098ec7a800000000000010678ff9000e10636d000af798f500133476ca000b6981fb000d0d6b0d000aa15332000da2c0eb000c8cd967000822734b,
  0x8258116000af12f2f000aad634b00073b9372000808cc3200077599960009dea3a50009c1797c00089b1444000d8bb25a00087dea1b0002fbee7d000c9fefa2000860e709000423da9b000d7c4647000000000000073af7160000000000000000000000080856ed000793601b0002fc1594000c47869d00000000000008e76d3000092ebc250009793ffd00047a95a3000c0d324b00082644890006c58aff000a72246f0009d0e5900007eb53db,
  0x2b2070100056a299a000523c52f0002d0b81000002010de000000c37300030fc82b0003ac99700000a55e4d00035df62b00033ef6ee0000009c5c0005e0803b00037552ea00023b3b1b000576aef8000000000000019f7b77000000000000000000000002e8d84200002f7cf10000002717000487de740000000000000414e3cd00038cfdd700049acd98000065d8ed0004f559df00004ef173000017d204000592040e00012d4443000253f7a9,
  0x81b6d2800107cf08d000dd4611e000a06cc46000ae2114a00106ac4dc0009695ea500089ce958000a2136d100113676b600035babd20008f419a5000bfc66690009b4f41e0009d0704a000b71247900000000000001adaed200000000000000000000000e76ffcd0008dc6eb80002fbc766000730bc110000000000000921252600082b4e800008621fc100064212a4000dee7d7b000f43c34800046eaca2000e9f286e000f8ff51d000b45c6f5,
  0x41559120010f431b8000b8e9cd00008512cc8000a3957030008f52b46000ade18f4000843bce00008ea2cce00098e52630002557e8f0008f48eea000d393dd6000b432e6e00106e961b000d07ebd10000000000000425fddd00000000000000000000000d037e36000f55529d0005f7dcfa00083514400000000000000b67ace70009f9f8ba00071f2cbc000c532171000e2379a8000d9e7a68000aa6ab57000b88f67d000a5a043d000936faff,
  0x8e87ed100116e328100092284f5000ebc04690014bf7c37000eeae4fe000b79ffaf0010c0e388000d731ce30009a33db20006cb58690008f3a460000b4aa9d500074cad8200119e99fc0015d31962000000000000095d4e8c00000000000000000000000969378e000d387a63000bef6bc60006d6f33d000000000000122743650013e0b4220010d2c10b000db9f6930013c8bb0800130cc36e000997f10c00101c48ae000bba96b00009518ca1,
  0x42253b5000498d16d0001612ecf000497bfcc0000762f8a0002fc8ad9000582bf110001d69ae60000ebc2b80000b12038000337a29e0002fd001e0004222c9e00058270e30000eaff450004d2624c000000000000019bd14f00000000000000000000000075e15c0003ac72590000009c5c00050d2be3000000000000042253b50001612ecf00019bf8660005f82b290003ac997000042253b50001d64cb8000000c3730003ac99700002c20f70,
  0x7bee4b6000442d9d8000b46b17f000a9df738000ecca934000a7188130005e4034c0006c5d92d000cc86671000b8f392c000bac8a6c000bef92dd00031372530006fc5c400009b85018000739220200000000000008d281e100000000000000000000000906ba9b0008c511f90002fc15940002ede239000000000000089c25e5000b5ef8c80006971fb0000d08fd7200057cca90000d1fbdd500075e63ee0007dc8424000589ec4a000e1630d7,
  0xbf90a6f0012d220ee000c42cad4000999c620000993aa8800106d364c000c514c5d0010e33ebf000aaf1148000ddb8e57000d3e6ee40017df73e8000880a9b9000fcabeb4000b319f190010248788000000000000069ee94400000000000000000000000892fc81000fd7e06e000eeb332c00063fa1340000000000000f30fb3b000ec29547001050a87f00096fef82000b5d4acb0014eed211000de3f44800116a3a2b00128c58df000a24e0f9,
  0x5f804110002fc3cab0005f804110005f804110005f804110005f804110005f804110005f804110005f804110005f804110005f804110005f804110005f804110005f804110005f804110002fc3cab00000000000005f80411000000000000000000000005f804110005f804110005f7dcfa0005f8041100000000000002fc15950005f804110002fc15940005f804110005f804110005f804110005f804110005f804110002fc15940005f80411,
  0x12189ac5000fe1cd45000bb5177400101c6fc50006ff6a0c000d70845c000db2c95a000b5e0e3e00092088ca000bc67fb20010bd3960000bf140da000a6d8fbd000ec94d3a0011ec79ce000ec94d3a000000000000085d3ce1000000000000000027170010279554000bfbca0d0008f3a460000c94f12a0000002718000fe7c1c6000ecf41bb000919347a000d03cc64000eaa9c2b000e8029310005fdf8920013ca901b0014abf0b700090ada08,
  0x8c64ab100147f8192000fa4b955000e2e02db000b62f11e0008f4dd18001011986400104cb029000f048c160014a75c05000f3ee068000befe10b000f55c7e2000e469852000ad0d023000e34458a0000000000000a9ae96c00000000000000000000000dc6ca1f000b1c176e0005f78ecc000c71d2810000000000000b6febc1000ddc9ff8000f1334b6000a2332fc00107acd4b000d8aeee700058e32ce0013b13731000f9489cf001063e5d1,
  0xff383b1000b54487e000fc3434d000c0d8079000e084baa000ef0d97f000a40843c0008be32ee000af1a474000c7a115a00076bfaed000eec44cd000a63a2e6000b0a12d4000e1dac3e000f4d61f100000000000006b1632300000000000000000000000da13a0500091849f0000beef682000b5fbc3b0000000000000cbaf689000c99fb210006ad91e4000cb5ec92000cabd8a4000b2d7fac000788d6e8000b25b617000b0afd5e0009b605bf,
  0xc646298000338db560008ab6ae1000930b8500008c698df000a75ce9700045db9a8000ae9dadf0003881af7000fd3e818000a11cabe000bf0f2ac000c154a0e00083cb6be00058e0bb7000bf140da0000000000000affb0b80000000000000000000000049af4af0008addc520008f3a460000c9e41a50000000000000afaa6c100099706820005c159e70009d356ff0008f971ca000cf87fbe000a4f7b0a0005120ec300066a625c0006f61991,
  0xb3bb307000b85c19a0006ca6ddf000d1905e10007d61a5e0008f440bc000adda3af0008440b0e0005542caa000398bfc2000aaf11480008f3f28e000c0764e1000c74921e0011a79c49000c70c0df0000000000000b4f3e8700000000000000000000000d021e680011b8682b000bef6bc6000f5d6a600000000000000ad45334000c5d355f000b4ef059000d86331e0012e9f2f2000d9ec8950011cfec01000a587d57000fbb04730005a20c7c,
  0x88fa087000dca9b5e000905f7280008e2d87e00064a789500047a205e000e00821500052aa43a0003ec941500075932e000070649170008f3f28e000679592a000b513ab2000c96c63e00097ebf39000000000000067f2694000000000000000000010006e2b5280007f1968a0008f3f28e00076a25d90000000000000b1b05cd00095201e60005c0e4a2000f389db9000a08532c0006c600440006f4b9c2000ba3d64d000a2e7fa200049d3f08,
  0x4a2972d0002e26e7c000bcfd02d00071343ba00086be58100047bce5b0004840d350006517eb70008626def0007a6c4840008316a180000009c5c00071ede8e000502a2b00008deb911000a0b12ca00000000000004188df50002fbc767000000000000076d5abc0006a8d61b0002fbee7d00058de4a00000000000000957a839000b529a81000654656c00067587eb0008266ba0000a99b0b4000354ccc7000578f9510004e8865300063d56db,
  0x8bd6f7b0006c27d33000e4055a300099ed0170006d8a13a000d6e88310003e73bf00003cbe6db0009cdb0ac000d8d12290009afc3100005f78ecc00090c12c0000bf4eb020007bbfe01000bb405d300000000000007d41e3400000000000000000000000b0493980008c560270002fbc7660003edcccd0000000000000d142301000d5b990d000a12400300080e4b6e000879073b000e1ebddf000462eab6000cd62487000805703800091d53e7,
  0xaf995200033298a70009b3e27d00033817e3000882f41200047b31ff0006cf9eed0009122e5800075f758f0007310a3f0007a3ddcf000000754500058ecf2a00061cf7cf00090de7d400076d33a50005f7b5e40003d1db5c0002fbee7d000000000000052153bf0009c7bc2b0002fc15940008f30804000000000000072fd18700080485ae0009097a3900054472690008e23c220007d816890004e418b80006aa5d0100050c1a42000203a667,
  0x86135370006f02510000f34cc7a000aac037c000b3b64d90008f2e0ed000645e3e30005bcc535000cb613a9000d78ea4d000e2aa6e10008f3a4600007fc9502000876bce2000691795c00099e33bc0000000000000a11a3a7000000000000000000000008a464bf0007e5ad880005f82b280006c675890000000000000a191f0e000c69babd00059a69fe00082a15c800074cfbb0000a2d6e010006ee9e2a0009c040c400046c895f000d7b34a6,
  0x5f7dcfa0002fc15940005f7dcfa0005f7dcfa0005f7dcfa0005f7dcfa0005f7dcfa0005f7dcfa0005f7dcfa0005f7dcfa0005f7dcfa0005f7dcfa0005f7dcfa0005f7dcfa0005f7b5e40002fbee7d00000000000005f7dcfa000000000000000000000005f7dcfa0005f7dcfa0005f7dcfa0005f7dcfa00000000000002fc15940005f7dcfa0002fc15940005f7dcfa0005f7dcfa0005f7dcfa0005f7dcfa0005f7dcfa0002fc15940005f7dcfa,
  0xbfba2f6000bde78cd000cc8dbb6000d0a362a000a0a766e0008f63ce7000c3eab67000bb5dae7000dec5a39000d74559b000f5fb4b9000eec44cd000a613176000c0a4b97000a1526b8000acc899f0000000000000da6b941000000000000000000000008a7e7d00009171138000bef1d98000a5e98ef0000000000000b3c0135000d9997870009296400000bb825400009af26b4000a2cf8bc00048bfde1000c210bf9000b910e40000ead82e0,
  0x994bc29000b994d1a0009e582b0000606fadf00085f11f5000a7139e5000659bd91000ae805cb0005e58a320007e33c18000876479d000bef44af0004e970de00077216850008ce898b000b5ad95b000000000000043bfacd00000000000000000000000891276d00051914e50008f3a4600003d956c30000000000000a72c0cb0009fe66550007f82767000710f9610007c85c480008fe067c000588b3920007dc84240007d5f34700055d07e0,
  0x4fe834300023a9ebf000a58a46e0005902ef900068988b0000776d24e000238a294000390f62d000832c9e700081d423c00078c32e20002fc8ada00064aedda000947519c0005201b070009fa46e800000000000006c22f05000000000000000000000006bbec5600084fccf90002fc63c200018ed6ac00000000000008d34554000a7336100007815b8100070efd36000507104b000a5e71d800042848360007dd2080000216e3b90006487c6a,
  0xc875a2b0006b6e25f00041a3bf2000bcd85d40005402be50007768420000bdc2e740006c5d92d00046f48fd000299e6cf00094b49f30002fcb1f0000a3d2842000bc1c3e900087f98180007d0e9500000000000000a9d0cae000000000000000000000009077e0e000c593d090002fbc766000dacd4d90000000000000632f4bf0008fb46de00085f390c000bd4da24000ca56ede000d1f6fa7000c2440dc000315bcac00091c42460005bbdaab,
  0x5efc5370004a3338900021e38090007d72bff0007de59380005f8523f0005a9d6110003372d590006fad55a0004719357000882ccfb0005f8a06d0001900f640002e0e7960007c8d18d00059ab82c0000000000000a397e1a00000000000000000000000646803f0008d0fafb0000009c5c00048fa809000000000000052684cd0007499fb60004423d7c000927b60300053c81bd000ab701f4000a606e030002ca4e4a0004d6cfe7000637625a,
  0x382e9e9000302cd880002e3801d000115c06d00038d4c05000000ea8a000534b828000211647d0003b8f7b800051ff3f0000490b9aa0002fc8ad900034f26740001d2a29000051963130001c46f350000000000000544243b000000000000000000000000c4f9e6000553b7650000004e2e00030ce176000000000000009c83170001802e0c0003c507d0000295521d0003897ac60005e478910005a604d2000361ee810005d1feb20004cabfce,
  0x881e27100085b199f000ba8921600083e3da4000ea4597c000bf2527b0007a64f3f00093377ef00082cd56600086fddd70005b9b7690008f37d490003f5211d000a6e5330000d6ade090009cf85c000000000000002de00e100000000000000000000000d3c4ba2000a03be7a0005f7dcfa000a23a8410000000000000955ac0e00097807450008d6a14e0008c05630000d97e98a0006bdc16a0007fe6a1600092aeae6000503b45100036ec20d,
  0xb11b55200045022a900037af93d0008718bd4000656afc50005f963e000092ee33d00050dc83f0001ef7e8b00042190420003c57d150002fcb1f00005b214eb000a5f83790006b13c0c000474c83900000000000007da12b4000000000000000000000005be4c1b000684f3fe0005f7b5e30007a05abe0000000000000645bccc0007aa47950001e0398f0007276b960008e8098c0006e32a6d00063e687c0004c6c77800038694110001036da5,
  0x6dcc0a70005f963e000005b4fba000797f4cd0003b7beff0005fbd55100090693840009a8e405000901898d000361793c0005a2a8d80008f3a4600004b18dfb000a9cbe8000037a5ce10004e4b51400000000000005cd6a00000000000000000000000005e53c0400088b32ec0005f78ecc0005bc01c2000000000000037c80230008ea53e50008c8bc21000194f2440009bc486e0006480725000741fd38000463ae29000685905a0004b81ed8,
  0x74cad82000613ce6b0003160ada000ad47a4b00068457a300077991ec00076bacbf0008a0938000068cbd9300044c516a0009b8ec74000bef92dd0004d4d3bc0006eb1b1900091478b1000adf51ac00000000000007d8d9fc00000000000000000000000484a991000b4132430008f3a4600006670662000000000000059007e2000c8ab625000e8eaaba00057660ca000cbe2b6c000d4834a4000b99260300097632310009f9d1a30005b4865b,
  0x4e2e0000007545000000c373000000c3740000009c5c0000004e2e00000075450000007545000000c373000000ea8a00000111a1000000ea8a0000004e2e0000004e2e0000009c5c000000754500000000000000009c5c0000000000000000000000000075450000004e2e0000009c5c0000004e2e00000000000000007545000000c37300000075450000009c5c000000754500000075450000002717000000ea8a0000004e2e000000ea8a,
  0x3464b3e00008e28a50000d48d11000327c1460005d8b6a60005f7dcfa0002e8b12b00024bb8cf000553422000029aaa420002b95b510005f80411000017aaed000282ff550003bd3e3b000081ca5e0000000000000458fddf0000000000000000000000030f79fd0005c9237c0000004e2e0001704cb400000000000001e36e7200026b7b7f00015d3679000592c780000102f8600005a9d6110005e0a7520000664e320004cb0dfc0003a481ad,
  0x27170000002718000000271700000027170000002717000000271700000027170000002717000000271700000027170000002717000000271700000027170000002717000000271700000027170000000000000000271700000000000000000000000000271700000027170000002717000000271700000000000000002717000000271700000027170000002717000000271700000027170000002717000000271700000027170000002717,
  0x86554a500051a26860002b9a97f000736b0920004ca98b700047a6e8c000659bd910004efdaa300038422a10001e962f300061491de000000754500061b49d200063fa134000795352f0005fa9c980000000000000901b0a40000000000000000000000089260250008ad18de0002fbc7660008a01e3b000000000000050d7a1100079adb820003c83cb30005dd24410008f971ca0008fd9137000a4e425200031595950002747dcc0002fa8eae]
private def offPlaneR (i : Fin 35) := Fin.ofNat 35 offPlaneRows[i.val]!
private def offPlaneC (j : Fin 35) := Fin.ofNat 42 offPlaneCols[j.val]!

private noncomputable def offPlaneMinor {R : Type*} [CommRing R] (x : ℕ → R) :=
  ((z412OffPlane x).submatrix offPlaneR offPlaneC).det

private theorem offPlaneMinor_nonzero : offPlaneMinor v7point412 ≠ 0 := by
  let atEntry (i j : ℕ) := slotValue v7point412 (offFast (offPlaneRows[i]! % 35) (offPlaneCols[j]! % 42))
  have h : packedOK 35 atEntry (fun i => offPlaneB[i]!) (fun i => offPlaneP[i]!) = true := by decide +kernel
  have H := det_ne_zero_of_zmod_right_inv _ _ (packed_right_inverse (by decide) h)
  rw [← RingHom.map_det] at H
  intro e
  apply H
  change (Int.castRingHom ℚ) (offPlaneMinor v7point412) = 0
  rw [e, map_zero]
private def contractionRows : Array ℕ := #[1,0,3,2,6,9,4,7]
private def contractionCols : Array ℕ := #[0,1,2,3,4,5,6,7]
private def contractionB : Array ℕ := #[
  0x27160000002716000000000000000000000000002716000000000000000000000000000000,
  0x10000000d0800000000000000001a0f0000001a100000000d080000000d080000001a0f,
  0x10000000d0800000000000000001a100000001a100000000d080000000d080000001a0f,
  0x27160000000000000000000000000000000000002716000000000000000000000000000000,
  0x20000001a1000000000000000000d080000000d090000001a0f0000001a100000000d07,
  0x30000001a1000000027160000000d080000000d090000001a0f0000001a100000000d07,
  0x10000000000000000000000000000000000000000000000000000000000000000000000,
  0x27140000002716000000000000000000000000002715000000000000000000000000000001]
private def contractionP : Array ℕ := #[
  0xbef92dd0005f7dcfa00000000000000000000000bef92dd000000000000000000000000000001,
  0x27170000004e2e000000000000000027170000004e2e000000271700000027180000002717,
  0x4e2e0003fac77000000000000001fd8acf0001fdb1e60003faa05a0003fac7700001fd63b8,
  0x5f7dcfa0000000000000000000000000000000005f7b5e4000000000000000000000000000000,
  0x27170001fd63b800000000000003faa05a0003fac7700001fd63b80001fd63b80003faa059,
  0x75450003fac7700005f7b5e40001fd63b80001fd8acf0003faa0590003fac7700001fd3ca1,
  0x5f7dcfa0005f7b5e4000000000000000000000005f7dcfa000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000]
private def contractionR (i : Fin 8) := Fin.ofNat 42 contractionRows[i.val]!
private def contractionC (j : Fin 8) := Fin.ofNat 8 contractionCols[j.val]!

private noncomputable def contractionMinor {R : Type*} [CommRing R] (x : ℕ → R) :=
  ((z412Contractions x).submatrix contractionR contractionC).det

private theorem contractionMinor_nonzero : contractionMinor full412 ≠ 0 := by
  let atEntry (i j : ℕ) := slotValue full412 (contractionCode (contractionRows[i]! % 42) (contractionCols[j]! % 8))
  have h : packedOK 8 atEntry (fun i => contractionB[i]!) (fun i => contractionP[i]!) = true := by decide +kernel
  have H := det_ne_zero_of_zmod_right_inv _ _ (packed_right_inverse (by decide) h)
  rw [← RingHom.map_det] at H
  intro e
  apply H
  change (Int.castRingHom ℚ) (contractionMinor full412) = 0
  rw [e, map_zero]

private theorem minor_cover {K : Type*} [Field K] (x : ℕ → K) (hx : ∀ i, z412Quadrics x i = 0) :
    offPlaneMinor x = 0 ∨ contractionMinor x = 0 := by
  by_contra! h
  have b := rank_submatrix_le (z412OffPlane x) offPlaneR offPlaneC
  have k := rank_submatrix_le (z412Contractions x) contractionR contractionC
  rw [rank_of_det_ne_zero h.1, Fintype.card_fin] at b
  rw [rank_of_det_ne_zero h.2, Fintype.card_fin] at k
  have g := rank_add_rank_le_card_of_mul_eq_zero (z412_offPlane_mul_contractions x hx)
  rw [Fintype.card_fin] at g
  omega

private theorem slot_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : ℕ → R) (k : ℤ) : f (slotValue x k) = slotValue (f ∘ x) k := by
  unfold slotValue
  split <;> simp [apply_ite f]

private theorem minor_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : ℕ → R) :
    f (offPlaneMinor x) = offPlaneMinor (f ∘ x) ∧
    f (contractionMinor x) = contractionMinor (f ∘ x) := by
  constructor <;> (first | unfold offPlaneMinor | unfold contractionMinor) <;> rw [RingHom.map_det] <;>
    congr 1 <;> ext i j <;> apply slot_map

private theorem sumUp_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : ℕ → R) (n : ℕ) :
    f (sumUp x n) = sumUp (f ∘ x) n := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih => simp [sumUp, ih]

private theorem quad_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : ℕ → R) (i : Fin 70) : f (z412Quadrics x i) = z412Quadrics (f ∘ x) i := by
  simp only [z412Quadrics,sumUp_map,Function.comp_def,apply_ite f,map_neg,map_mul]

def z412ZeroSet (K : Type*) [CommRing K] : Set (Fin 168 → K) :=
  {x | ∀ i, z412Quadrics (fun j => x (Fin.ofNat 168 j)) i = 0}

set_option maxRecDepth 4096 in
/-- Two explicit determinantal hypersurfaces cover the common zero set, and both
are proper there. Thus the complex vanishing ideal of the seventy quadrics is not prime. -/
theorem z412_reducible : ¬ (MvPolynomial.vanishingIdeal ℂ (z412ZeroSet ℂ)).IsPrime := by
  let Xs (j : ℕ) : MvPolynomial (Fin 168) ℂ := MvPolynomial.X (Fin.ofNat 168 j)
  let f := offPlaneMinor Xs
  let g := contractionMinor Xs
  have ev (x : Fin 168 → ℂ) : (MvPolynomial.aeval x) f =
      offPlaneMinor (fun j => x (Fin.ofNat 168 j)) ∧
      (MvPolynomial.aeval x) g = contractionMinor (fun j => x (Fin.ofNat 168 j)) := by
    simpa [Xs,f,g,Function.comp_def] using minor_map (MvPolynomial.aeval x).toRingHom Xs
  have both : f * g ∈ MvPolynomial.vanishingIdeal ℂ (z412ZeroSet ℂ) := by
    intro x hx
    rw [map_mul, (ev x).1, (ev x).2, mul_eq_zero]
    exact minor_cover _ hx
  let p (i : Fin 168) : ℂ := v7point412 i.val
  let q (i : Fin 168) : ℂ := full412 i.val
  have ep : (fun j => p (Fin.ofNat 168 j)) = (Int.castRingHom ℂ) ∘ v7point412 := by
    funext j; simp [p,v7point412,Fin.ofNat]
  have eq' : (fun j => q (Fin.ofNat 168 j)) = (Int.castRingHom ℂ) ∘ full412 := by
    funext j; simp [q,full412,Fin.ofNat]
  have hp : p ∈ z412ZeroSet ℂ := by
    intro i
    rw [ep, ← quad_map, v7point412_quadrics_zero, map_zero]
  have hq : q ∈ z412ZeroSet ℂ := by
    intro i
    rw [eq', ← quad_map, full412_quadrics_zero, map_zero]
  intro prime
  rcases prime.mem_or_mem both with h | h
  · have H := h p hp
    rw [(ev p).1, ep, ← (minor_map (Int.castRingHom ℂ) v7point412).1] at H
    change ((offPlaneMinor v7point412 : ℤ) : ℂ) = 0 at H
    exact offPlaneMinor_nonzero (by exact_mod_cast H)
  · have H := h q hq
    rw [(ev q).2, eq', ← (minor_map (Int.castRingHom ℂ) full412).2] at H
    change ((contractionMinor full412 : ℤ) : ℂ) = 0 at H
    exact contractionMinor_nonzero (by exact_mod_cast H)

private def splitPositionBits : ℕ :=
  0xb1a236db6db6db6db6db6b1ed911b6db6db6db6db6bb4791c36db6db6db6db6d74cd6236db6db6db6db6dae8f2236db6db6db6db6b1edb6d911b6db6db6db6bb47b6d91c36db6db6db6d74cf6d96236db6db6db6dae8f6db2236db6db6db6bb6da3d91d86db6db6db6d76da6796386db6db6db6daedb47b2386db6db6db6db5da6cd6c46db6db6db6db6bb4cf2c46db6db6db6db6d768f6446db6db6db6b1edb6db6db2236db6db6bb47b6db6db2386db6db6d74cf6db6db2c46db6db6dae8f6db6db6446db6db6bb6da3db6db23b0db6db6d76da67b6db2c70db6db6daedb47b6db6470db6db6db5da6cf6db2d88db6db6db6bb4cf6db6588db6db6db6d768f6db6c88db6db6bb6db6da3db23b61b6db6d76db6da67b2c761b6db6daedb6db47b64761b6db6db5db6da6cf2d8e1b6db6db6bb6db4cf658e1b6db6db6d76db68f6c8e1b6db6db6daeda6d9adb11b6db6db6db5db4d9e5b11b6db6db6db6bb699ecb11b6db6db6db6d76d1ed911b6db6b1edb6db6db6db6c88db6bb47b6db6db6db6c8e1b6d74cf6db6db6db6cb11b6dae8f6db6db6db6d911b6bb6da3db6db6db6c8ec36d76da67b6db6db6cb1c36daedb47b6db6db6d91c36db5da6cf6db6db6cb6236db6bb4cf6db6db6d96236db6d768f6db6db6db2236bb6db6da3db6db6c8ed86d76db6da67b6db6cb1d86daedb6db47b6db6d91d86db5db6da6cf6db6cb6386db6bb6db4cf6db6d96386db6d76db68f6db6db2386db6daeda6d9edb6cb6c46db6db5db4d9edb6d96c46db6db6bb699edb6db2c46db6db6d76d1edb6db6446bb6db6db6db47b6c8edb0d76db6db6db4cf6cb1db0daedb6db6db68f6d91db0db5db6db6db4d9ecb63b0db6bb6db6db699ed963b0db6d76db6db6d1edb23b0db6daedb6db4db3cb6c70db6db5db6db69b3d96c70db6db6bb6db6d33db2c70db6db6d76db6da3db6470db6db6daedb4db66b6d88db6db6db5db69b6796d88db6db6db6bb6d367b2d88db6db6db6d76da67b6588db6db6db6daedb47b6c88
private def splitPosition (i j : ℕ) : ℕ := (splitPositionBits >>> (3*(28*i+j))) % 8

private theorem splitFacts (i : Fin 70) (p : Fin 28) :
    (∀ u : Fin 6, quadSlot i u < 28 ∧ (quadSlot i u = p.val ↔ u.val = splitPosition i p)) ∧
    slot412 i p = (if splitPosition i p < 6 then
      let u := splitPosition i p
      let z := ((quadSlot i (5-u) + 1 : ℕ) : ℤ)
      if u = 1 ∨ u = 4 then -z else z
    else 0) := by
  have L : ∀ i : Fin 70, ∀ u : Fin 6, quadSlot i u < 28 ∧ splitPosition i (quadSlot i u) = u.val := by
    decide +kernel
  have M : ∀ i : Fin 70, ∀ p : Fin 28,
      (splitPosition i p < 6 → quadSlot i (splitPosition i p) = p.val) ∧
      slot412 i p = (if splitPosition i p < 6 then
        let u := splitPosition i p
        let z := ((quadSlot i (5-u)+1 : ℕ) : ℤ)
        if u = 1 ∨ u = 4 then -z else z
      else 0) := by decide +kernel
  refine ⟨fun u => ⟨(L i u).1,⟨fun h => h ▸ (L i u).2.symm,fun h => ?_⟩⟩,(M i p).2⟩
  rw [h]
  exact (M i p).1 (h ▸ u.isLt)

private def wedgeSign (u : ℕ) := decide (u = 1 ∨ u = 4)

private theorem slot_signed {R : Type*} [AddGroup R] (x : ℕ → R) (k : ℕ) (sg : Bool) :
    slotValue x (if sg then -((k+1 : ℕ) : ℤ) else ((k+1 : ℕ) : ℤ)) =
    signedValue sg (x k) := by
  cases sg with
  | true => rfl
  | false =>
    change slotValue x (Int.ofNat (k+1)) = x k
    unfold slotValue
    have hk : 0 < Int.ofNat (k+1) := Int.ofNat_succ_pos k
    simp only [hk.ne', hk, ite_false, ite_true]
    rfl

private theorem partialSum {R : Type*} [CommRing R] (x : ℕ → R) (i : Fin 70) (j : Fin 168)
    (a b : ℕ) :
    (∑ u : Fin 6, if j.val = 28*a + quadSlot i u then
      signedValue (wedgeSign u) (x (28*b + quadSlot i (5-u.val))) else 0) =
    if j.val / 28 = a then slotValue (fun k => x (28*b+k)) (slot412 i (j.val%28)) else 0 := by
  let p : Fin 28 := Fin.ofNat 28 j.val
  let w := splitPosition i p
  have H := splitFacts i p
  have crit (u : Fin 6) : j.val = 28*a + quadSlot i u ↔ j.val / 28 = a ∧ u.val = w := by
    rw [← (H.1 u).2]
    change _ ↔ j.val / 28 = a ∧ quadSlot i u = j.val % 28
    have := (H.1 u).1
    omega
  simp_rw [crit]
  by_cases ha : j.val / 28 = a
  · simp only [ha, true_and, ite_true]
    change _ = slotValue _ (slot412 i p)
    rw [H.2]
    by_cases hw : w < 6
    · let v : Fin 6 := ⟨w,hw⟩
      have hv (u : Fin 6) : u.val = w ↔ u = v := by change u.val = v.val ↔ u = v; exact Fin.ext_iff.symm
      simp only [hv, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      change signedValue (wedgeSign w) _ = slotValue _ (if w < 6 then _ else _)
      simp only [hw, ite_true]
      simpa only [wedgeSign,decide_eq_true_eq] using
        (slot_signed (fun k => x (28*b+k)) (quadSlot i (5-w)) (wedgeSign w)).symm
    · have hv (u : Fin 6) : u.val ≠ w := by omega
      simp [hv, show ¬ splitPosition i p < 6 from hw, slotValue]
  · simp [ha]

private theorem reverse_partial {R : Type*} [CommRing R] (x : ℕ → R)
    (i : Fin 70) (j : Fin 168) (a b : ℕ) :
    (∑ u : Fin 6, if j.val = 28*a + quadSlot i (5-u.val) then
      signedValue (wedgeSign u) (x (28*b + quadSlot i u)) else 0) =
    if j.val / 28 = a then slotValue (fun k => x (28*b+k)) (slot412 i (j.val%28)) else 0 := by
  rw [← partialSum x i j a b]
  let f (u : Fin 6) := if j.val = 28*a + quadSlot i u then
      signedValue (wedgeSign u) (x (28*b + quadSlot i (5-u.val))) else 0
  change _ = ∑ u, f u
  rw [← Equiv.sum_comp (Fin.revPerm (n := 6)) f]
  apply Finset.sum_congr rfl
  intro u _
  fin_cases u <;> rfl

private theorem partialTerm {R : Type*} [CommRing R] (x : ℕ → R) (j a b : ℕ) (sg : Bool) :
    MvPolynomial.eval x (MvPolynomial.pderiv j
      (signedValue sg (MvPolynomial.X a * MvPolynomial.X b))) =
    (if j = a then signedValue sg (x b) else 0) + (if j = b then signedValue sg (x a) else 0) := by
  classical
  by_cases ha : j = a <;> by_cases hb : j = b <;> cases sg <;>
    simp_all [signedValue, Derivation.leibniz, MvPolynomial.pderiv_X, eq_comm, add_comm]

theorem z412Jacobian_pderiv {R : Type*} [CommRing R] (x : ℕ → R) (i : Fin 70) (j : Fin 168) :
    MvPolynomial.eval x (MvPolynomial.pderiv j.val (z412Quadrics MvPolynomial.X i)) =
      z412Jacobian x i j := by
  have q : z412Quadrics (MvPolynomial.X : ℕ → MvPolynomial ℕ R) i =
      ∑ a : Fin 3, ∑ u : Fin 6, signedValue (wedgeSign u)
        (MvPolynomial.X (28*a.val+quadSlot i u) * MvPolynomial.X (28*(a.val+3)+quadSlot i (5-u.val))) := by
    simp only [z412Quadrics,sumUp_fin,signedValue,wedgeSign,decide_eq_true_eq]
  rw [q]
  simp only [map_sum,partialTerm,Finset.sum_add_distrib,partialSum,reverse_partial]
  let k : Fin 6 := ⟨j.val/28, by have := j.isLt; omega⟩
  change _ = slotValue (fun w => x (((k.val+3)%6)*28+w)) (slot412 i (j.val%28))
  change (∑ a : Fin 3, if k.val = a.val then _ else 0) +
    (∑ a : Fin 3, if k.val = a.val+3 then _ else 0) = _
  generalize k = k'
  fin_cases k' <;> simp [Fin.sum_univ_succ]

theorem z412_witness_tangent_dimensions :
    Module.finrank ℚ (LinearMap.ker ((z412Jacobian full412).map (Int.castRingHom ℚ)).mulVecLin) = 98 ∧
    Module.finrank ℚ (LinearMap.ker ((z412Jacobian v7point412).map (Int.castRingHom ℚ)).mulVecLin) = 98 := by
  have h (A : Matrix (Fin 70) (Fin 168) ℚ) (hr : A.rank = 70) :
      Module.finrank ℚ (LinearMap.ker A.mulVecLin) = 98 := by
    have eq := A.mulVecLin.finrank_range_add_finrank_ker
    change A.rank + _ = _ at eq
    rw [hr, Module.finrank_pi, Fintype.card_fin] at eq
    omega
  exact ⟨h _ full412Jac_rank,h _ v7point412Jac_rank⟩

noncomputable def z412Relation (K : Type*) [CommRing K] (i : Fin 70) : MvPolynomial (Fin 168) K :=
  z412Quadrics (fun n => MvPolynomial.X (Fin.ofNat 168 n)) i

noncomputable def z412Ideal (K : Type*) [CommRing K] :=
  Ideal.span (Set.range (z412Relation K))

theorem z412_quadric_scheme_reducible :
    ¬ IsIrreducible (PrimeSpectrum.zeroLocus (z412Ideal ℂ : Set (MvPolynomial (Fin 168) ℂ))) := by
  have he : MvPolynomial.zeroLocus ℂ (z412Ideal ℂ) = z412ZeroSet ℂ := by
    ext x
    rw [z412Ideal, MvPolynomial.zeroLocus_span]
    have ev (i : Fin 70) : MvPolynomial.aeval x (z412Relation ℂ i) =
        z412Quadrics (fun j => x (Fin.ofNat 168 j)) i := by
      let f := (MvPolynomial.aeval x : MvPolynomial (Fin 168) ℂ →ₐ[ℂ] ℂ).toRingHom
      change f (z412Quadrics _ _) = _
      rw [quad_map]
      simp [f,Function.comp_def]
    change (∀ p ∈ Set.range (z412Relation ℂ), MvPolynomial.aeval x p = 0) ↔ _
    simp only [Set.forall_mem_range, ev, z412ZeroSet, Set.mem_ofPred_eq]
  rw [PrimeSpectrum.isIrreducible_zeroLocus_iff, ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical
    (K := ℂ), he]
  exact z412_reducible

private theorem renamedRelation (i : Fin 70) {K : Type*} [CommRing K] :
    MvPolynomial.rename (fun j : Fin 168 => j.val) (z412Relation K i) =
      z412Quadrics (MvPolynomial.X : ℕ → MvPolynomial ℕ K) i := by
  let r := (MvPolynomial.rename (R := K) (fun j : Fin 168 => j.val)).toRingHom
  change r (z412Quadrics _ _) = _
  rw [quad_map]
  simp only [z412Quadrics,sumUp_fin]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro u _
  have hu := ((splitFacts i 0).1 u).1
  have hv := ((splitFacts i 0).1 (Fin.rev u)).1
  have hrev : (Fin.rev u).val = 5-u.val := by simp [Fin.rev]
  rw [hrev] at hv
  have ha := a.isLt
  simp [r,Fin.ofNat,Nat.mod_eq_of_lt (by omega : 28*a.val+quadSlot i u < 168),
    Nat.mod_eq_of_lt (by omega : 28*(a.val+3)+quadSlot i (5-u.val) < 168)]

private theorem finiteJac {K : Type*} [CommRing K] (x : ℕ → K) (i : Fin 70) (j : Fin 168) :
    MvPolynomial.eval (fun s : Fin 168 => x s.val) (MvPolynomial.pderiv j (z412Relation K i)) =
    z412Jacobian x i j := by
  rw [← z412Jacobian_pderiv]
  have e := MvPolynomial.pderiv_rename Fin.val_injective j (z412Relation K i)
  rw [renamedRelation] at e
  rw [e, MvPolynomial.eval_rename]; rfl

noncomputable abbrev z412Presentation (c : Fin 70 ↪ Fin 168) :=
  Algebra.PreSubmersivePresentation.naive (v := z412Relation ℂ) c c.injective

noncomputable def z412ChartMinor (c : Fin 70 ↪ Fin 168) : MvPolynomial (Fin 168) ℂ :=
  (z412Presentation c).jacobiMatrix.det

noncomputable abbrev z412ChartRing (c : Fin 70 ↪ Fin 168) :=
  Localization.Away (z412Presentation c).jacobian

private theorem smoothChart (c : Fin 70 ↪ Fin 168) :
    Algebra.IsStandardSmoothOfRelativeDimension 98 ℂ (z412ChartRing c) := by
  let P := z412Presentation c
  let T := Localization.Away P.jacobian
  let Q := Algebra.PreSubmersivePresentation.localizationAway T P.jacobian
  let U : Algebra.SubmersivePresentation ℂ T (Unit ⊕ Fin 168) (Unit ⊕ Fin 70) :=
    { toPreSubmersivePresentation := Q.comp P
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
          Algebra.smul_def, Algebra.PreSubmersivePresentation.localizationAway_jacobian]
        exact (IsLocalization.Away.algebraMap_isUnit P.jacobian).mul
          (IsLocalization.Away.algebraMap_isUnit P.jacobian) }
  apply U.isStandardSmoothOfRelativeDimension
  change Nat.card (Unit ⊕ Fin 168) - Nat.card (Unit ⊕ Fin 70) = 98
  simp

private theorem exists_chart_minor {n m : ℕ} (J : Matrix (Fin n) (Fin m) ℤ)
    (r : Fin n → Fin n) (c : Fin n → Fin m) (hd : (J.submatrix r c).det ≠ 0) :
    ∃ e : Fin n ↪ Fin m, (J.submatrix id e).det ≠ 0 := by
  classical
  have hc : Function.Injective c := by
    intro i j h
    by_contra ne
    exact hd (det_zero_of_column_eq ne (fun k => by simp [h]))
  have hr : Function.Injective r := by
    intro i j h
    by_contra ne
    exact hd (det_zero_of_row_eq ne (by ext k; simp [h]))
  let s := Equiv.ofBijective r ((Finite.injective_iff_bijective).mp hr)
  refine ⟨⟨c,hc⟩,fun h => hd ?_⟩
  change ((J.submatrix id c).submatrix s id).det = 0
  rw [det_permute, show (J.submatrix id c).det = 0 from h, mul_zero]

private theorem witnessChart (x : ℕ → ℤ) (c : Fin 70 ↪ Fin 168)
    (hn : ((z412Jacobian x).submatrix id c).det ≠ 0) :
    MvPolynomial.eval (fun j : Fin 168 => (x j.val : ℂ)) (z412ChartMinor c) ≠ 0 := by
  let A := (z412Jacobian x).submatrix id c
  change (MvPolynomial.eval (fun j : Fin 168 => (x j.val : ℂ)))
      (z412Presentation c).jacobiMatrix.det ≠ 0
  rw [RingHom.map_det]
  have he : (MvPolynomial.eval (fun j : Fin 168 => (x j.val : ℂ))).mapMatrix
      (z412Presentation c).jacobiMatrix = (Int.castRingHom ℂ).mapMatrix Aᵀ := by
    ext i j
    change MvPolynomial.eval (fun t : Fin 168 => (x t.val : ℂ)) ((z412Presentation c).jacobiMatrix i j) = _
    rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
    change MvPolynomial.eval (fun t : Fin 168 => (x t.val : ℂ)) (MvPolynomial.pderiv (c i) (z412Relation ℂ j)) = _
    rw [finiteJac (fun j => (x j : ℂ))]
    exact (slot_map (Int.castRingHom ℂ) (fun k => x ((((c i).val/28+3)%6)*28+k))
      (slot412 j ((c i).val%28))).symm
  rw [he, ← RingHom.map_det,det_transpose]
  change (((z412Jacobian x).submatrix id c).det : ℂ) ≠ 0
  exact_mod_cast hn

theorem z412_witnesses_smooth_dimension_98 (x : ℕ → ℤ) (hx : x = full412 ∨ x = v7point412) :
    ∃ c : Fin 70 ↪ Fin 168, MvPolynomial.eval (fun j : Fin 168 => (x j.val : ℂ))
      (z412ChartMinor c) ≠ 0 ∧ Algebra.IsStandardSmoothOfRelativeDimension 98 ℂ (z412ChartRing c) := by
  obtain ⟨c,hc⟩ : ∃ c : Fin 70 ↪ Fin 168, ((z412Jacobian x).submatrix id c).det ≠ 0 := by
    rcases hx with rfl|rfl
    · exact exists_chart_minor _ _ _ full412Jac_det
    · exact exists_chart_minor _ _ _ v7point412Jac_det
  exact ⟨c,witnessChart x c hc,smoothChart c⟩

end W4_CoupledCluster.CCInfiniteFamiliesAndPfaffian
