import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Cert44

/-! Bivariate integer polynomial identities are checked by exact interpolation
on a rectangular integer grid. The grid sizes follow from syntactic degree
bounds, including when the leading coefficient vanishes on an edge. -/
private inductive E where
  | k (v : ℤ) | varX | varY
  | plus (p q : E) | minus (p q : E) | times (p q : E) | power (p : E) (n : ℕ)

private def E.ev {R : Type*} [CommRing R] (x y : R) : E → R
  | .k n => n
  | .varX => x
  | .varY => y
  | .plus p q => p.ev x y + q.ev x y
  | .minus p q => p.ev x y - q.ev x y
  | .times p q => p.ev x y * q.ev x y
  | .power p n => p.ev x y ^ n

private def E.deg (dx dy : ℕ) : E → ℕ
  | .k _ => 0
  | .varX => dx
  | .varY => dy
  | .plus p q | .minus p q => max (p.deg dx dy) (q.deg dx dy)
  | .times p q => p.deg dx dy + q.deg dx dy
  | .power p n => n * p.deg dx dy

private theorem E.map_ev {R S : Type*} [CommRing R] [CommRing S]
    (p : E) (f : R →+* S) (x y : R) : f (p.ev x y) = p.ev (f x) (f y) := by
  induction p <;> simp [E.ev, *]

private theorem E.eval_ev (p : E) (x y : Polynomial ℝ) (v : ℝ) :
    (p.ev x y).eval v = p.ev (x.eval v) (y.eval v) := p.map_ev (Polynomial.evalRingHom v) _ _

private theorem E.bound (p : E) (x y : Polynomial ℝ) (dx dy : ℕ)
    (hx : x.natDegree ≤ dx) (hy : y.natDegree ≤ dy) :
    (p.ev x y).natDegree ≤ p.deg dx dy := by
  induction p with
  | k z => simp only [E.ev, E.deg, ← Polynomial.C_eq_intCast, Polynomial.natDegree_C, le_refl]
  | varX => exact hx
  | varY => exact hy
  | plus p q hp hq => exact Polynomial.natDegree_add_le_of_le hp hq
  | minus p q hp hq => exact Polynomial.natDegree_sub_le_of_le hp hq
  | times p q hp hq => exact Polynomial.natDegree_mul_le_of_le hp hq
  | power p n hp => exact Polynomial.natDegree_pow_le_of_le n hp

private theorem interpolate (p q : Polynomial ℝ) (n : ℕ)
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (h : ∀ i : Fin (n+1), p.eval (i.val : ℝ) = q.eval (i.val : ℝ)) : p = q :=
  Polynomial.eq_of_natDegree_lt_card_of_eval_eq p q (f := fun i : Fin (n+1) => (i.val : ℝ))
    (fun _ _ h => Fin.ext (Nat.cast_injective h)) h (by simp; omega)

private def checkRow (p q : E) (dy i : ℕ) : Bool :=
  (List.range (dy+1)).all fun j => p.ev (i : ℤ) (j : ℤ) == q.ev (i : ℤ) (j : ℤ)

private theorem grid_identity (p q : E) (dx dy : ℕ)
    (hx : max (p.deg 1 0) (q.deg 1 0) ≤ dx)
    (hy : max (p.deg 0 1) (q.deg 0 1) ≤ dy)
    (h : ∀ i : Fin (dx+1), checkRow p q dy i.val = true)
    (x y : ℝ) : p.ev x y = q.ev x y := by
  have grid (i : Fin (dx+1)) (j : Fin (dy+1)) :
      p.ev (i.val : ℝ) (j.val : ℝ) = q.ev (i.val : ℝ) (j.val : ℝ) := by
    have e := List.all_eq_true.mp (h i) j.val (List.mem_range.mpr j.isLt)
    have e' := congrArg (Int.castRingHom ℝ) (beq_iff_eq.mp e)
    simpa only [E.map_ev, Int.coe_castRingHom, Int.cast_natCast] using e'
  have vary (i : Fin (dx+1)) : p.ev (i.val : ℝ) y = q.ev (i.val : ℝ) y := by
    let c := Polynomial.C (i.val : ℝ)
    have hc : c.natDegree ≤ 0 := by simp [c]
    have he := interpolate (p.ev c Polynomial.X) (q.ev c Polynomial.X) dy
      ((p.bound _ _ 0 1 hc (by simp)).trans ((max_le_iff.mp hy).1))
      ((q.bound _ _ 0 1 hc (by simp)).trans ((max_le_iff.mp hy).2))
      (fun j => by simpa only [E.eval_ev, c, Polynomial.eval_C, Polynomial.eval_X] using grid i j)
    have e := congrArg (Polynomial.evalRingHom y) he
    simpa [E.map_ev, c] using e
  have hc : (Polynomial.C y).natDegree ≤ 0 := by simp
  have he := interpolate (p.ev Polynomial.X (Polynomial.C y)) (q.ev Polynomial.X (Polynomial.C y)) dx
    ((p.bound _ _ 1 0 (by simp) hc).trans ((max_le_iff.mp hx).1))
    ((q.bound _ _ 1 0 (by simp) hc).trans ((max_le_iff.mp hx).2))
    (fun i => by simpa only [E.eval_ev, Polynomial.eval_C, Polynomial.eval_X] using vary i)
  simpa [E.map_ev] using congrArg (Polynomial.evalRingHom x) he

/- A single integer evaluation certifies the whole grid. Modulo B-i the
values at B and i coincide. When the absolute difference on the grid is
smaller than B-i, this congruence gives integer equality. -/
private def E.mag (x y : ℕ) : E → ℕ
  | .k n => n.natAbs
  | .varX => x
  | .varY => y
  | .plus p q | .minus p q => p.mag x y + q.mag x y
  | .times p q => p.mag x y * q.mag x y
  | .power p n => p.mag x y ^ n

private theorem E.mag_bound (p : E) {x y : ℤ} {a b : ℕ}
    (hx : x.natAbs ≤ a) (hy : y.natAbs ≤ b) : (p.ev x y).natAbs ≤ p.mag a b := by
  induction p with
  | k n => simp [ev, mag]
  | varX => exact hx
  | varY => exact hy
  | plus p q hp hq => exact (Int.natAbs_add_le ..).trans (Nat.add_le_add hp hq)
  | minus p q hp hq => exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add hp hq)
  | times p q hp hq => simpa only [ev, mag, Int.natAbs_mul] using Nat.mul_le_mul hp hq
  | power p n hp => simpa only [ev, mag, Int.natAbs_pow] using Nat.pow_le_pow_left hp n

private theorem E.congr (p : E) {m x x' y y' : ℤ}
    (hx : Int.ModEq m x x') (hy : Int.ModEq m y y') :
    Int.ModEq m (p.ev x y) (p.ev x' y') := by
  induction p with
  | k n => rfl
  | varX => exact hx
  | varY => exact hy
  | plus p q hp hq => exact hp.add hq
  | minus p q hp hq => exact hp.sub hq
  | times p q hp hq => exact hp.mul hq
  | power p n hp => exact hp.pow n

private theorem small_zero {v m : ℤ} (h : Int.ModEq m 0 v) (hs : v.natAbs < m.natAbs) : v = 0 := by
  have hd : m ∣ v := by simpa using h.dvd
  by_contra hn
  exact (Nat.not_le_of_lt hs) (Nat.le_of_dvd (by omega) (Int.natAbs_dvd_natAbs.mpr hd))

private def baseX (p : E) (dx dy : ℕ) := p.mag dx dy + dx + 1
private def baseY (p : E) (dx dy : ℕ) := p.mag (baseX p dx dy) dy + dy + 1

private theorem packed_identity (a b : E)
    (dx dy : ℕ) (hx : max (a.deg 1 0) (b.deg 1 0) ≤ dx)
    (hy : max (a.deg 0 1) (b.deg 0 1) ≤ dy)
    (h : let p := E.minus a b
         p.ev (baseX p dx dy : ℤ) (baseY p dx dy : ℤ) = 0)
    (x y : ℝ) : a.ev x y = b.ev x y := by
  let p := E.minus a b
  let u := baseX p dx dy
  let v := baseY p dx dy
  change p.ev (u : ℤ) (v : ℤ) = 0 at h
  apply grid_identity a b dx dy hx hy _ x y
  intro i
  apply List.all_eq_true.mpr
  intro j hj
  have hj' : j ≤ dy := by have := List.mem_range.mp hj; omega
  have hi : i.val ≤ dx := by have := i.isLt; omega
  have h₁ : p.ev (u : ℤ) (j : ℤ) = 0 := by
    have he := p.congr (m := (j : ℤ) - v) (x := (u : ℤ)) (x' := (u : ℤ)) (Int.ModEq.refl _)
      (y := (v : ℤ)) (y' := (j : ℤ)) (Int.modEq_iff_dvd.mpr dvd_rfl)
    rw [h] at he
    apply small_zero he
    have ht := p.mag_bound (x := (u : ℤ)) (y := (j : ℤ)) (a := u) (b := dy) (by simp) (by simpa)
    dsimp [v, baseY, u] at *
    omega
  have he := p.congr (m := (i.val : ℤ) - u) (x := (u : ℤ)) (x' := (i.val : ℤ))
    (Int.modEq_iff_dvd.mpr dvd_rfl) (y := (j : ℤ)) (y' := (j : ℤ)) (Int.ModEq.refl _)
  rw [h₁] at he
  have ht := p.mag_bound (x := (i.val : ℤ)) (y := (j : ℤ)) (a := dx) (b := dy) (by simpa) (by simpa)
  have hz := small_zero he (by dsimp [u, baseX] at *; omega)
  exact beq_iff_eq.mpr (sub_eq_zero.mp hz)


private instance : Add E := ⟨.plus⟩
private instance : Sub E := ⟨.minus⟩
private instance : Mul E := ⟨.times⟩
private instance : Pow E ℕ := ⟨.power⟩
private instance (n : ℕ) : OfNat E n := ⟨.k n⟩
private instance : NatCast E := ⟨fun n => .k n⟩

private theorem ev_add (a b : E) (x y : ℝ) : (a+b).ev x y = a.ev x y + b.ev x y := rfl
private theorem ev_sub (a b : E) (x y : ℝ) : (a-b).ev x y = a.ev x y - b.ev x y := rfl
private theorem ev_mul (a b : E) (x y : ℝ) : (a*b).ev x y = a.ev x y * b.ev x y := rfl
private theorem ev_pow (a : E) (n : ℕ) (x y : ℝ) : (a^n).ev x y = a.ev x y ^ n := rfl
private theorem ev_num (n : ℕ) (x y : ℝ) : (OfNat.ofNat n : E).ev x y = (n : ℝ) := by
  change ((n : ℤ) : ℝ) = _
  simp
private theorem ev_c0 (u v : ℝ) : (0 : E).ev u v = 0 := by change ((0 : ℤ) : ℝ) = _; norm_num
private theorem ev_c1 (u v : ℝ) : (1 : E).ev u v = 1 := by change ((1 : ℤ) : ℝ) = _; norm_num
private theorem ev_c4 (u v : ℝ) : (4 : E).ev u v = 4 := by change ((4 : ℤ) : ℝ) = _; norm_num
private theorem ev_nat (n : ℕ) (x y : ℝ) : (n : E).ev x y = (n : ℝ) := ev_num n x y

/-- Homogeneous Horner evaluation in the basis x^i t^(d-i). -/
private def basis {R : Type*} [Add R] [Mul R] [Pow R ℕ] [OfNat R 0]
    (x t : R) : List R → R
  | [] => 0
  | c :: cs => c * t ^ cs.length + x * basis x t cs

private theorem ev_basis (x t : E) (cs : List E) (u v : ℝ) :
    (basis x t cs).ev u v = basis (x.ev u v) (t.ev u v) (cs.map (E.ev u v)) := by
  induction cs <;> simp [basis, ev_add, ev_mul, ev_pow, ev_c0, *]

private theorem basis_nonneg (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t)
    (cs : List ℝ) (h : ∀ c ∈ cs, 0 ≤ c) : 0 ≤ basis x t cs := by
  induction cs with
  | nil => exact le_rfl
  | cons a l ih =>
    exact add_nonneg (mul_nonneg (h a (by simp)) (pow_nonneg ht _))
      (mul_nonneg hx (ih (fun c hc => h c (by simp [hc]))))

private def table {R : Type*} [Add R] [Mul R] [Pow R ℕ] [OfNat R 0] [NatCast R]
    (x xt y yt : R) (cs : List (List ℕ)) : R :=
  basis x xt (cs.map fun row => basis y yt (row.map Nat.cast))

private theorem ev_table (x xt y yt : E) (cs : List (List ℕ)) (u v : ℝ) :
    (table x xt y yt cs).ev u v = table (x.ev u v) (xt.ev u v) (y.ev u v) (yt.ev u v) cs := by
  simp [table, ev_basis, List.map_map, Function.comp_def, ev_nat]

private theorem table_nonneg {x xt y yt : ℝ} (hx : 0 ≤ x) (hxt : 0 ≤ xt)
    (hy : 0 ≤ y) (hyt : 0 ≤ yt) (cs : List (List ℕ)) : 0 ≤ table x xt y yt cs := by
  apply basis_nonneg _ _ hx hxt
  intro v hv
  obtain ⟨row, _, rfl⟩ := List.mem_map.mp hv
  apply basis_nonneg _ _ hy hyt
  intro c hc
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hc
  exact Nat.cast_nonneg _

-- BEGIN COEFFICIENTS
private def bernstein0 : List (List ℕ) :=
  [[0, 0, 36, 400, 2208, 8432, 25576, 64128, 132236, 221280, 296820, 315000, 259900, 162000, 72500, 21000, 3000],
   [0, 280, 3976, 25816, 106960, 336840, 890960, 2034172, 3938032, 6291180, 8112440, 8292900, 6585600, 3940300, 1684200, 462000, 61600],
   [840, 17080, 140084, 670768, 2250871, 6040860, 14137914, 29489740, 53382147, 80805480, 99377152, 97160112, 73829112, 42210560, 17179680, 4459840, 557480],
   [16464, 270088, 1905708, 8106854, 24674244, 60754904, 131092640, 253167222, 426991488, 606383624, 703823456, 652244684, 470936256, 255985800, 98905520, 24290280, 2857680],
   [147000, 2122680, 13560995, 53338460, 152612558, 356253716, 727396327, 1320751488, 2086620116, 2778120856, 3033542764, 2654809024, 1815416288, 935934496, 342911408, 79736328, 8859592],
   [740880, 9535400, 55535816, 203274148, 551006176, 1230087180, 2397833424, 4123964460, 6132466816, 7672993692, 7888640536, 6519875712, 4221852544, 2064453888, 717731616, 158284896, 16661568],
   [2181480, 24819480, 130773552, 443736356, 1137746092, 2428455092, 4524250948, 7388660412, 10377842300, 12249146028, 11899151572, 9316373920, 5727770720, 2662862664, 880491976, 184616320, 18461632],
   [3457440, 33998160, 160809376, 504363664, 1220591568, 2486053024, 4424754880, 6878346384, 9170129696, 10272592064, 9486754368, 7075382048, 4149811568, 1841547792, 581080416, 116169984, 11063808],
   [2074464, 17978688, 77033684, 223888448, 511278544, 994129248, 1696124024, 2526620320, 3225522608, 3461512096, 3065875316, 2195013408, 1236073216, 526299200, 159119072, 30425472, 2765952]]

private def bernstein1 : List (List ℕ) :=
  [[0, 0, 596, 12704, 125752, 773412, 3328828, 10680864, 26512239, 52074820, 82025200, 104222200, 106649710, 86999300, 55356200, 26454700, 8923475, 1890000, 189000],
   [0, 1400, 43288, 579712, 4590292, 24548860, 95400270, 281633254, 649681480, 1192386356, 1759265564, 2094008588, 2004010876, 1524355560, 901392310, 399498470, 124925920, 24616200, 2318400],
   [840, 47432, 939036, 9981468, 67742031, 322093716, 1134948717, 3072745130, 6545886396, 11141779124, 15282071994, 16930250988, 15086141987, 10683280720, 5881875741, 2429322070, 709206106, 130937800, 11625600],
   [16464, 630728, 9949548, 89922154, 536523344, 2286886644, 7313494412, 18120038594, 35534517760, 55919690624, 71143169972, 73287411246, 60836032320, 40194313292, 20680553684, 7997855558, 2191498736, 380959320, 31951920],
   [147000, 4521720, 60293275, 474175450, 2508885113, 9610726132, 27893279547, 63196424550, 114022388529, 165910790304, 195972401289, 188055943110, 145806979507, 90187476652, 43538970433, 15834950250, 4090323755, 672027160, 53366880],
   [740880, 19111960, 218968456, 1507458932, 7090120072, 24434148312, 64415578360, 133624821820, 222209841672, 299657444352, 329536286856, 295500560124, 214743231080, 124818443624, 56758501240, 19488199444, 4762928184, 741919976, 55911744],
   [2181480, 47375160, 466029984, 2812206236, 11781130760, 36618191568, 87952227384, 167610773764, 257816962536, 323412998720, 332363402616, 279542704644, 191114400120, 104771786672, 45037477800, 14648636828, 3397977520, 503181000, 36064392],
   [3457440, 62118672, 525454048, 2792920032, 10478693904, 29537678240, 64982700048, 114343303200, 163464075264, 191594729088, 184763058144, 146323854880, 94457606544, 49010133984, 19980507344, 6174757344, 1363153344, 192348912, 13138272],
   [2074464, 31808448, 236075924, 1120959672, 3807400156, 9818476528, 19930038324, 32583394760, 43528391676, 47898682272, 43528391676, 32583394760, 19930038324, 9818476528, 3807400156, 1120959672, 236075924, 31808448, 2074464]]

private def bernstein2 : List (List ℕ) :=
  [[3000, 51800, 372884, 1541140, 4163268, 7876120, 10912824, 11545180, 9973375, 8073850, 7362885, 7655400, 7511325, 5863950, 3253475, 1134000, 189000],
   [61600, 1019480, 7287672, 30727004, 87195360, 179827256, 284771256, 362512360, 386324974, 357127638, 295738856, 225452500, 158355330, 96958330, 46369120, 14796600, 2318400],
   [557480, 8746360, 60640328, 252135184, 715560552, 1493484300, 2412698708, 3135538588, 3377004127, 3084853478, 2442288128, 1715758464, 1083409411, 596924426, 261980306, 78323000, 11625600],
   [2857680, 42009464, 278116944, 1119049064, 3104313072, 6378091860, 10179588496, 13063038576, 13826393504, 12312016850, 9401701932, 6291872048, 3741529652, 1932257474, 798009296, 226127160, 31951920],
   [8859592, 121390248, 762153448, 2943376296, 7904434608, 15813606144, 24652482904, 30915467296, 31923963736, 27652134328, 20464254307, 13209835716, 7532566258, 3712476180, 1461514915, 395310440, 53366880],
   [16661568, 213669792, 1273199536, 4712973664, 12218828944, 23716095648, 35973444864, 43942126508, 44191129416, 37253461868, 26810765128, 16804767756, 9274645912, 4405260132, 1665994904, 432226648, 55911744],
   [18461632, 223339648, 1268263080, 4508405720, 11289139792, 21249075008, 31336379844, 37263340268, 36501567452, 29985604684, 21042439460, 12861702868, 6909404348, 3182067252, 1162051072, 290235624, 36064392],
   [11063808, 127233792, 691872160, 2368845808, 5738774160, 10484725216, 15040248160, 17419504704, 16634051168, 13334616176, 9144237312, 5466980960, 2869636784, 1286743920, 455460096, 109831344, 13138272],
   [2765952, 30425472, 159119072, 526299200, 1236073216, 2195013408, 3065875316, 3461512096, 3225522608, 2526620320, 1696124024, 994129248, 511278544, 223888448, 77033684, 17978688, 2074464]]
-- END COEFFICIENTS

/-- Complete homogeneous polynomial of degree 4 in 4 variables. -/
def h4 {R : Type*} [Add R] [Mul R] [Pow R ℕ] (x y z w : R) : R :=
  w^4 + z * w^3 + z^2 * w^2 + z^3 * w + z^4 +
  y * w^3 + y * z * w^2 + y * z^2 * w + y * z^3 + y^2 * w^2 +
  y^2 * z * w + y^2 * z^2 + y^3 * w + y^3 * z + y^4 +
  x * w^3 + x * z * w^2 + x * z^2 * w + x * z^3 + x * y * w^2 +
  x * y * z * w + x * y * z^2 + x * y^2 * w + x * y^2 * z + x * y^3 +
  x^2 * w^2 + x^2 * z * w + x^2 * z^2 + x^2 * y * w + x^2 * y * z +
  x^2 * y^2 + x^3 * w + x^3 * z + x^3 * y + x^4

noncomputable def delta4 (x y z w : ℝ) := h4 x y z w / 35 - x*y*z*w

noncomputable def L (p r : ℝ) := delta4 p p p r
noncomputable def M (p q : ℝ) := delta4 p p q q
noncomputable def D (p q r : ℝ) := delta4 p p q r
noncomputable def g (p q : ℝ) := (p-q)^2

private def disc {R : Type*} [Add R] [Sub R] [Mul R] [Pow R ℕ] [OfNat R 4]
    (x y z lpr lpq mpq mpr dp dq dr : R) : R :=
  let A := z*(y+z)*lpr*dq
  let B := z*(x+z)*lpq*dr
  let C := x*y*mpq*mpr
  let J := (x+z)*(y+z)*dp^2
  4*(A*B+A*C+B*C) - (J-A-B-C)^2

private theorem ev_disc (x y z l l' m m' d e f : E) (s t : ℝ) :
    (disc x y z l l' m m' d e f).ev s t =
    disc (x.ev s t) (y.ev s t) (z.ev s t) (l.ev s t) (l'.ev s t)
      (m.ev s t) (m'.ev s t) (d.ev s t) (e.ev s t) (f.ev s t) := by
  simp only [disc, ev_mul, ev_add, ev_sub, ev_pow, ev_c4]

private theorem disc_scale (k h x y z l l' m m' d e f : ℝ) :
    disc (k*x) (k*y) (k*z) (h*l) (h*l') (h*m) (h*m') (h*d) (h*e) (h*f) =
      k^4*h^4*disc x y z l l' m m' d e f := by
  unfold disc
  simp only [← mul_add]
  ring

private noncomputable def raw (p q r : ℝ) :=
  disc (g p q) (g p r) (g q r) (L p r) (L p q) (M p q) (M p r)
    (D p q r) (D q p r) (D r p q)

private theorem delta_scale (k x y z w : ℝ) :
    delta4 (k*x) (k*y) (k*z) (k*w) = k^4*delta4 x y z w := by unfold delta4 h4; ring

private theorem g_scale (k x y : ℝ) : g (k*x) (k*y) = k^2 * g x y := by unfold g; ring

private theorem raw_scale (k p q r : ℝ) : raw (k*p) (k*q) (k*r) = k^24 * raw p q r := by
  simp only [raw, L, M, D, delta_scale, g_scale, disc_scale]
  ring

/-- The positive denominator and common interval coordinates, also at an interior tie. -/
private theorem chart_exists {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hxz : x < z) :
    ∃ k s t : ℝ, 0 ≤ k ∧ 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
      k*s = x ∧ k*(s+(1-s)*t) = y ∧ k*1 = z := by
  have hz := hx.trans_lt hxz
  have hd := sub_pos.mpr hxz
  refine ⟨z, x/z, (y-x)/(z-x), hz.le, div_nonneg hx hz.le,
    (div_le_one hz).mpr hxz.le, div_nonneg (sub_nonneg.mpr hxy) hd.le,
    (div_le_one hd).mpr (by linarith), ?_, ?_, by ring⟩
  · field_simp
  · field_simp; ring

theorem sq_le_sum_three_sqrt_sq {A B C J : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (_hj : 0 ≤ J)
    (h : 0 ≤ 4*(A*B+A*C+B*C)-(J-A-B-C)^2) : J ≤ (√A+√B+√C)^2 := by
  let x := √A*√B
  let y := √A*√C
  let z := √B*√C
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hs : 4*(A*B+A*C+B*C) = 4*(x^2+y^2+z^2) := by
    simp [x, y, z, mul_pow, Real.sq_sqrt, ha, hb, hc]
  have h₁ : (J-A-B-C)^2 ≤ (2*(x+y+z))^2 := by
    rw [hs] at h
    nlinarith only [h, mul_nonneg hx hy, mul_nonneg hx hz, mul_nonneg hy hz]
  have h₂ := le_of_sq_le_sq h₁ (by positivity)
  dsimp [x, y, z] at h₂
  nlinarith only [h₂, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc]

/-- Gap weights for the three terms assigned to the row at p. -/
noncomputable def rowSum (p q r : ℝ) :=
  √(g q r / (g p q + g q r) * L p r * D q p r) +
  √(g q r / (g p r + g q r) * L p q * D r p q) +
  √((g p r / (g p r + g q r)) * (g p q / (g p q + g q r)) * M p q * M p r)

private theorem weighted_roots {x y z l l' m m' d e f : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hfq : 0 < x+z) (hfr : 0 < y+z)
    (hl : 0 ≤ l) (hl' : 0 ≤ l') (hm : 0 ≤ m) (hm' : 0 ≤ m') (he : 0 ≤ e) (hf : 0 ≤ f)
    (h : 0 ≤ disc x y z l l' m m' d e f) :
    d ≤ √(z/(x+z)*l*e) + √(z/(y+z)*l'*f) + √(y/(y+z)*(x/(x+z))*m*m') := by
  let k := (x+z)*(y+z)
  let a := z/(x+z)*l*e
  let b := z/(y+z)*l'*f
  let c := y/(y+z)*(x/(x+z))*m*m'
  have hk : 0 < k := mul_pos hfq hfr
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have ea : z*(y+z)*l*e = k*a := by dsimp [k,a]; field_simp
  have eb : z*(x+z)*l'*f = k*b := by dsimp [k,b]; field_simp
  have ec : x*y*m*m' = k*c := by dsimp [k,c]; field_simp
  unfold disc at h
  rw [ea, eb, ec] at h
  change 0 ≤ 4*(k*a*(k*b)+k*a*(k*c)+k*b*(k*c))-(k*d^2-k*a-k*b-k*c)^2 at h
  have hd : 0 ≤ 4*(a*b+a*c+b*c)-(d^2-a-b-c)^2 := by
    apply nonneg_of_mul_nonneg_right (a := k^2) _ (sq_pos_of_pos hk)
    linarith only [h]
  exact le_of_sq_le_sq (sq_le_sum_three_sqrt_sq ha hb hc (sq_nonneg _) hd) (by positivity)
private def scaled0001 : E :=
    (E.varY^4) +
    (E.k (7)) * E.varX * (E.varY^3) +
    (E.k (-2)) * E.varX * (E.varY^4) +
    (E.k (21)) * (E.varX^2) * (E.varY^2) +
    (E.k (-7)) * (E.varX^2) * (E.varY^3) +
    (E.varX^2) * (E.varY^4)

private def scaled0002 : E :=
    (E.k (1)) +
    (E.k (5)) * E.varX +
    (E.k (15)) * (E.varX^2)

private def scaled0011 : E :=
    (E.k (5)) * (E.varY^4) +
    (E.k (28)) * E.varX * (E.varY^3) +
    (E.k (-10)) * E.varX * (E.varY^4) +
    (E.k (28)) * (E.varX^2) * (E.varY^2) +
    (E.k (-28)) * (E.varX^2) * (E.varY^3) +
    (E.k (5)) * (E.varX^2) * (E.varY^4)

private def scaled0012 : E :=
    (E.k (1)) +
    E.varY +
    (E.varY^2) +
    (E.varY^3) +
    (E.varY^4) +
    (E.k (5)) * E.varX +
    (E.k (5)) * E.varX * E.varY +
    (E.k (5)) * E.varX * (E.varY^2) +
    (E.k (5)) * E.varX * (E.varY^3) +
    (E.k (-2)) * E.varX * (E.varY^4) +
    (E.k (15)) * (E.varX^2) +
    (E.k (-20)) * (E.varX^2) * E.varY +
    (E.k (15)) * (E.varX^2) * (E.varY^2) +
    (E.k (-6)) * (E.varX^2) * (E.varY^3) +
    (E.varX^2) * (E.varY^4)

private def scaled0022 : E :=
    (E.k (5)) +
    (E.k (18)) * E.varX +
    (E.k (5)) * (E.varX^2)

private def scaled0112 : E :=
    (E.k (1)) +
    (E.k (2)) * E.varY +
    (E.k (3)) * (E.varY^2) +
    (E.k (4)) * (E.varY^3) +
    (E.k (5)) * (E.varY^4) +
    (E.k (5)) * E.varX +
    (E.k (10)) * E.varX * E.varY +
    (E.k (-20)) * E.varX * (E.varY^2) +
    (E.k (20)) * E.varX * (E.varY^3) +
    (E.k (-10)) * E.varX * (E.varY^4) +
    (E.k (15)) * (E.varX^2) +
    (E.k (-40)) * (E.varX^2) * E.varY +
    (E.k (45)) * (E.varX^2) * (E.varY^2) +
    (E.k (-24)) * (E.varX^2) * (E.varY^3) +
    (E.k (5)) * (E.varX^2) * (E.varY^4)

private def scaled0111 : E :=
    (E.k (15)) * (E.varY^4) +
    (E.k (35)) * E.varX * (E.varY^3) +
    (E.k (-30)) * E.varX * (E.varY^4) +
    (E.k (21)) * (E.varX^2) * (E.varY^2) +
    (E.k (-35)) * (E.varX^2) * (E.varY^3) +
    (E.k (15)) * (E.varX^2) * (E.varY^4)

private def scaled1112 : E :=
    (E.k (1)) +
    (E.k (3)) * E.varY +
    (E.k (6)) * (E.varY^2) +
    (E.k (-25)) * (E.varY^3) +
    (E.k (15)) * (E.varY^4) +
    (E.k (5)) * E.varX +
    (E.k (15)) * E.varX * E.varY +
    (E.k (-75)) * E.varX * (E.varY^2) +
    (E.k (85)) * E.varX * (E.varY^3) +
    (E.k (-30)) * E.varX * (E.varY^4) +
    (E.k (15)) * (E.varX^2) +
    (E.k (-60)) * (E.varX^2) * E.varY +
    (E.k (90)) * (E.varX^2) * (E.varY^2) +
    (E.k (-60)) * (E.varX^2) * (E.varY^3) +
    (E.k (15)) * (E.varX^2) * (E.varY^4)

private def scaled1122 : E :=
    (E.k (5)) +
    (E.k (8)) * E.varY +
    (E.k (-26)) * (E.varY^2) +
    (E.k (8)) * (E.varY^3) +
    (E.k (5)) * (E.varY^4) +
    (E.k (18)) * E.varX +
    (E.k (-44)) * E.varX * E.varY +
    (E.k (24)) * E.varX * (E.varY^2) +
    (E.k (12)) * E.varX * (E.varY^3) +
    (E.k (-10)) * E.varX * (E.varY^4) +
    (E.k (5)) * (E.varX^2) +
    (E.k (-20)) * (E.varX^2) * E.varY +
    (E.k (30)) * (E.varX^2) * (E.varY^2) +
    (E.k (-20)) * (E.varX^2) * (E.varY^3) +
    (E.k (5)) * (E.varX^2) * (E.varY^4)

private def scaled0122 : E :=
    (E.k (5)) +
    (E.k (4)) * E.varY +
    (E.k (3)) * (E.varY^2) +
    (E.k (2)) * (E.varY^3) +
    (E.varY^4) +
    (E.k (18)) * E.varX +
    (E.k (-22)) * E.varX * E.varY +
    (E.k (8)) * E.varX * (E.varY^2) +
    (E.k (3)) * E.varX * (E.varY^3) +
    (E.k (-2)) * E.varX * (E.varY^4) +
    (E.k (5)) * (E.varX^2) +
    (E.k (-10)) * (E.varX^2) * E.varY +
    (E.k (10)) * (E.varX^2) * (E.varY^2) +
    (E.k (-5)) * (E.varX^2) * (E.varY^3) +
    (E.varX^2) * (E.varY^4)

private def scaled0222 : E :=
    (E.k (15)) +
    (E.k (5)) * E.varX +
    (E.varX^2)

private def scaled1222 : E :=
    (E.k (15)) +
    (E.k (-25)) * E.varY +
    (E.k (6)) * (E.varY^2) +
    (E.k (3)) * (E.varY^3) +
    (E.varY^4) +
    (E.k (5)) * E.varX +
    (E.k (-13)) * E.varX * E.varY +
    (E.k (9)) * E.varX * (E.varY^2) +
    E.varX * (E.varY^3) +
    (E.k (-2)) * E.varX * (E.varY^4) +
    (E.varX^2) +
    (E.k (-4)) * (E.varX^2) * E.varY +
    (E.k (6)) * (E.varX^2) * (E.varY^2) +
    (E.k (-4)) * (E.varX^2) * (E.varY^3) +
    (E.varX^2) * (E.varY^4)

private theorem deltaChart0001 (s t : ℝ) :
    delta4 s s s (s+(1-s)*t) = ((1-s)^2/35) * scaled0001.ev s t := by
  norm_num [delta4, h4, scaled0001, ev_add, ev_mul, ev_pow, E.ev]
  ring

private theorem deltaChart0002 (s t : ℝ) :
    delta4 s s s 1 = ((1-s)^2/35) * scaled0002.ev s t := by
  norm_num [delta4, h4, scaled0002, ev_add, ev_mul, ev_pow, E.ev]
  ring

private theorem deltaChart0011 (s t : ℝ) :
    delta4 s s (s+(1-s)*t) (s+(1-s)*t) = ((1-s)^2/35) * scaled0011.ev s t := by
  norm_num [delta4, h4, scaled0011, ev_add, ev_mul, ev_pow, E.ev]
  ring

private theorem deltaChart0012 (s t : ℝ) :
    delta4 s s (s+(1-s)*t) 1 = ((1-s)^2/35) * scaled0012.ev s t := by
  norm_num [delta4, h4, scaled0012, ev_add, ev_mul, ev_pow, E.ev]
  ring

private theorem deltaChart0021 (s t : ℝ) :
    delta4 s s 1 (s+(1-s)*t) = ((1-s)^2/35) * scaled0012.ev s t := by
  norm_num [delta4, h4, scaled0012, ev_add, ev_mul, ev_pow, E.ev]
  ring

private theorem deltaChart0022 (s t : ℝ) :
    delta4 s s 1 1 = ((1-s)^2/35) * scaled0022.ev s t := by
  norm_num [delta4, h4, scaled0022, ev_add, ev_mul, ev_pow, E.ev]
  ring

private theorem deltaChart1100 (s t : ℝ) :
    delta4 (s+(1-s)*t) (s+(1-s)*t) s s = ((1-s)^2/35) * scaled0011.ev s t := by
  norm_num [delta4, h4, scaled0011, ev_add, ev_mul, ev_pow, E.ev]
  ring

private theorem deltaChart1102 (s t : ℝ) :
    delta4 (s+(1-s)*t) (s+(1-s)*t) s 1 = ((1-s)^2/35) * scaled0112.ev s t := by
  norm_num [delta4, h4, scaled0112, ev_add, ev_mul, ev_pow, E.ev]
  ring

private theorem deltaChart1110 (s t : ℝ) :
    delta4 (s+(1-s)*t) (s+(1-s)*t) (s+(1-s)*t) s = ((1-s)^2/35) * scaled0111.ev s t := by
  norm_num [delta4, h4, scaled0111, ev_add, ev_mul, ev_pow, E.ev]
  ring

private theorem deltaChart1112 (s t : ℝ) :
    delta4 (s+(1-s)*t) (s+(1-s)*t) (s+(1-s)*t) 1 = ((1-s)^2/35) * scaled1112.ev s t := by
  norm_num [delta4, h4, scaled1112, ev_add, ev_mul, ev_pow, E.ev]
  ring

private theorem deltaChart1120 (s t : ℝ) :
    delta4 (s+(1-s)*t) (s+(1-s)*t) 1 s = ((1-s)^2/35) * scaled0112.ev s t := by
  norm_num [delta4, h4, scaled0112, ev_add, ev_mul, ev_pow, E.ev]
  ring

private theorem deltaChart1122 (s t : ℝ) :
    delta4 (s+(1-s)*t) (s+(1-s)*t) 1 1 = ((1-s)^2/35) * scaled1122.ev s t := by
  norm_num [delta4, h4, scaled1122, ev_add, ev_mul, ev_pow, E.ev]
  ring

private theorem deltaChart2200 (s t : ℝ) :
    delta4 1 1 s s = ((1-s)^2/35) * scaled0022.ev s t := by
  norm_num [delta4, h4, scaled0022, ev_add, ev_mul, ev_pow, E.ev]
  ring

private theorem deltaChart2201 (s t : ℝ) :
    delta4 1 1 s (s+(1-s)*t) = ((1-s)^2/35) * scaled0122.ev s t := by
  norm_num [delta4, h4, scaled0122, ev_add, ev_mul, ev_pow, E.ev]
  ring

private theorem deltaChart2210 (s t : ℝ) :
    delta4 1 1 (s+(1-s)*t) s = ((1-s)^2/35) * scaled0122.ev s t := by
  norm_num [delta4, h4, scaled0122, ev_add, ev_mul, ev_pow, E.ev]
  ring

private theorem deltaChart2211 (s t : ℝ) :
    delta4 1 1 (s+(1-s)*t) (s+(1-s)*t) = ((1-s)^2/35) * scaled1122.ev s t := by
  norm_num [delta4, h4, scaled1122, ev_add, ev_mul, ev_pow, E.ev]
  ring

private theorem deltaChart2220 (s t : ℝ) :
    delta4 1 1 1 s = ((1-s)^2/35) * scaled0222.ev s t := by
  norm_num [delta4, h4, scaled0222, ev_add, ev_mul, ev_pow, E.ev]
  ring

private theorem deltaChart2221 (s t : ℝ) :
    delta4 1 1 1 (s+(1-s)*t) = ((1-s)^2/35) * scaled1222.ev s t := by
  norm_num [delta4, h4, scaled1222, ev_add, ev_mul, ev_pow, E.ev]
  ring

private def gap01 : E := ((0 : E) - E.varY)^2

private theorem gapChart01 (s t : ℝ) :
    g s (s+(1-s)*t) = (1-s)^2 * gap01.ev s t := by
  norm_num [g, gap01, ev_pow, ev_sub, ev_c0, ev_c1, E.ev]
  ring

private def gap02 : E := ((0 : E) - (1 : E))^2

private theorem gapChart02 (s t : ℝ) :
    g s 1 = (1-s)^2 * gap02.ev s t := by
  norm_num [g, gap02, ev_pow, ev_sub, ev_c0, ev_c1, E.ev]
  ring

private def gap10 : E := (E.varY - (0 : E))^2

private theorem gapChart10 (s t : ℝ) :
    g (s+(1-s)*t) s = (1-s)^2 * gap10.ev s t := by
  norm_num [g, gap10, ev_pow, ev_sub, ev_c0, ev_c1, E.ev]
  ring

private def gap12 : E := (E.varY - (1 : E))^2

private theorem gapChart12 (s t : ℝ) :
    g (s+(1-s)*t) 1 = (1-s)^2 * gap12.ev s t := by
  norm_num [g, gap12, ev_pow, ev_sub, ev_c0, ev_c1, E.ev]
  ring

private def gap20 : E := ((1 : E) - (0 : E))^2

private theorem gapChart20 (s t : ℝ) :
    g 1 s = (1-s)^2 * gap20.ev s t := by
  norm_num [g, gap20, ev_pow, ev_sub, ev_c0, ev_c1, E.ev]

private def gap21 : E := ((1 : E) - E.varY)^2

private theorem gapChart21 (s t : ℝ) :
    g 1 (s+(1-s)*t) = (1-s)^2 * gap21.ev s t := by
  norm_num [g, gap21, ev_pow, ev_sub, ev_c0, ev_c1, E.ev]
  ring

private def exprR0 : E := disc gap01 gap02 gap12 scaled0002 scaled0001 scaled0011 scaled0022 scaled0012 scaled0112 scaled0122

/-- Normalized row discriminant for the eigenvalue in position 0. -/
noncomputable def R0 (s t : ℝ) : ℝ := exprR0.ev s t

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem bernstein_identity0 (s t : ℝ) :
    R0 s t = t^2*(1-t)^2*table s (1-s) t (1-t) bernstein0 := by
  let rhs : E := E.varY^2*(1-E.varY)^2*table E.varX (1-E.varX) E.varY (1-E.varY) bernstein0
  have h := packed_identity exprR0 rhs 16 32 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) s t
  simpa only [R0, rhs, ev_table, ev_mul, ev_pow, ev_sub, ev_c1, E.ev,
    Int.cast_one, Int.natCast_one] using h

theorem R0_nonneg {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ R0 s t := by
  rw [bernstein_identity0]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (table_nonneg hs (sub_nonneg.mpr hs') ht (sub_nonneg.mpr ht') _)

private theorem raw_chart0 (s t : ℝ) : raw s (s+(1-s)*t) 1 =
    ((1-s)^2)^4 * ((1-s)^2/35)^4 * R0 s t := by
  simp only [raw, L, M, D, gapChart01 s t, gapChart02 s t, gapChart12 s t,
    deltaChart0002 s t, deltaChart0001 s t, deltaChart0011 s t, deltaChart0022 s t, deltaChart0012 s t, deltaChart1102 s t, deltaChart2201 s t,
    disc_scale, R0, exprR0, ev_disc]

private def exprR1 : E := disc gap10 gap12 gap02 scaled1112 scaled0111 scaled0011 scaled1122 scaled0112 scaled0012 scaled0122

/-- Normalized row discriminant for the eigenvalue in position 1. -/
noncomputable def R1 (s t : ℝ) : ℝ := exprR1.ev s t

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem bernstein_identity1 (s t : ℝ) :
    R1 s t = t^2*(1-t)^2*table s (1-s) t (1-t) bernstein1 := by
  let rhs : E := E.varY^2*(1-E.varY)^2*table E.varX (1-E.varX) E.varY (1-E.varY) bernstein1
  have h := packed_identity exprR1 rhs 16 32 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) s t
  simpa only [R1, rhs, ev_table, ev_mul, ev_pow, ev_sub, ev_c1, E.ev,
    Int.cast_one, Int.natCast_one] using h

theorem R1_nonneg {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ R1 s t := by
  rw [bernstein_identity1]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (table_nonneg hs (sub_nonneg.mpr hs') ht (sub_nonneg.mpr ht') _)

private theorem raw_chart1 (s t : ℝ) : raw (s+(1-s)*t) s 1 =
    ((1-s)^2)^4 * ((1-s)^2/35)^4 * R1 s t := by
  simp only [raw, L, M, D, gapChart10 s t, gapChart12 s t, gapChart02 s t,
    deltaChart1112 s t, deltaChart1110 s t, deltaChart1100 s t, deltaChart1122 s t, deltaChart1102 s t, deltaChart0012 s t, deltaChart2210 s t,
    disc_scale, R1, exprR1, ev_disc]

private def exprR2 : E := disc gap20 gap21 gap01 scaled1222 scaled0222 scaled0022 scaled1122 scaled0122 scaled0012 scaled0112

/-- Normalized row discriminant for the eigenvalue in position 2. -/
noncomputable def R2 (s t : ℝ) : ℝ := exprR2.ev s t

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem bernstein_identity2 (s t : ℝ) :
    R2 s t = t^2*(1-t)^2*table s (1-s) t (1-t) bernstein2 := by
  let rhs : E := E.varY^2*(1-E.varY)^2*table E.varX (1-E.varX) E.varY (1-E.varY) bernstein2
  have h := packed_identity exprR2 rhs 16 32 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) s t
  simpa only [R2, rhs, ev_table, ev_mul, ev_pow, ev_sub, ev_c1, E.ev,
    Int.cast_one, Int.natCast_one] using h

theorem R2_nonneg {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ R2 s t := by
  rw [bernstein_identity2]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (table_nonneg hs (sub_nonneg.mpr hs') ht (sub_nonneg.mpr ht') _)

private theorem raw_chart2 (s t : ℝ) : raw 1 s (s+(1-s)*t) =
    ((1-s)^2)^4 * ((1-s)^2/35)^4 * R2 s t := by
  simp only [raw, L, M, D, gapChart20 s t, gapChart21 s t, gapChart01 s t,
    deltaChart2221 s t, deltaChart2220 s t, deltaChart2200 s t, deltaChart2211 s t, deltaChart2201 s t, deltaChart0021 s t, deltaChart1120 s t,
    disc_scale, R2, exprR2, ev_disc]

private theorem positive_gap_sum {p q r : ℝ} (h : ¬ (p = q ∧ q = r)) : 0 < g p q + g q r := by
  rcases eq_or_ne p q with hp | hp
  · have hq : q ≠ r := fun he => h ⟨hp, he⟩
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hq))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hp)) (sq_nonneg _)


private theorem common_gap_sum {p q r : ℝ} (h : ¬ (p = r ∧ q = r)) : 0 < g p r + g q r := by
  rcases eq_or_ne p r with hp | hp
  · have hq : q ≠ r := fun he => h ⟨hp, he⟩
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hq))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hp)) (sq_nonneg _)

private theorem g_sym (a b : ℝ) : g a b = g b a := by unfold g; ring
private theorem M_sym (a b : ℝ) : M a b = M b a := by unfold M delta4 h4; ring
private theorem D_sym (a b c : ℝ) : D a b c = D a c b := by unfold D delta4 h4; ring

private theorem ordered_kernels {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    0 ≤ L x y ∧ 0 ≤ L x z ∧ 0 ≤ L y x ∧ 0 ≤ L y z ∧ 0 ≤ L z x ∧ 0 ≤ L z y ∧
    0 ≤ M x y ∧ 0 ≤ M x z ∧ 0 ≤ M y z ∧ 0 ≤ D x y z ∧ 0 ≤ D y x z ∧ 0 ≤ D z x y := by
  obtain ⟨a, ha, rfl⟩ := exists_nonneg_add_of_le hxy
  obtain ⟨b, hb, rfl⟩ := exists_nonneg_add_of_le hyz
  repeat' apply And.intro
  all_goals simp only [L, M, D, delta4, h4]; ring_nf; positivity

theorem row_ineq_p0 {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hxz : x < z) :
    D x y z ≤ rowSum x y z := by
  have hraw : 0 ≤ raw x y z := by
    obtain ⟨k,s,t,hk,hs,hs',ht,ht',e₀,e₁,e₂⟩ := chart_exists hx hxy hyz hxz
    have h : 0 ≤ raw (k*s) (k*(s+(1-s)*t)) (k*1) := by
      rw [raw_scale, raw_chart0]
      exact mul_nonneg (pow_nonneg hk _) (mul_nonneg (by positivity) (R0_nonneg hs hs' ht ht'))
    simpa only [e₀,e₁,e₂] using h
  obtain ⟨lxy, lxz, lyx, lyz, lzx, lzy, mxy, mxz, myz, dx, dy, dz⟩ := ordered_kernels hx hxy hyz
  exact weighted_roots (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (positive_gap_sum (by grind)) (common_gap_sum (by grind))
    lxz lxy mxy mxz dy dz hraw

theorem row_ineq_p1 {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hxz : x < z) :
    D y x z ≤ rowSum y x z := by
  have hraw : 0 ≤ raw y x z := by
    obtain ⟨k,s,t,hk,hs,hs',ht,ht',e₀,e₁,e₂⟩ := chart_exists hx hxy hyz hxz
    have h : 0 ≤ raw (k*(s+(1-s)*t)) (k*s) (k*1) := by
      rw [raw_scale, raw_chart1]
      exact mul_nonneg (pow_nonneg hk _) (mul_nonneg (by positivity) (R1_nonneg hs hs' ht ht'))
    simpa only [e₀,e₁,e₂] using h
  obtain ⟨lxy, lxz, lyx, lyz, lzx, lzy, mxy, mxz, myz, dx, dy, dz⟩ := ordered_kernels hx hxy hyz
  exact weighted_roots (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (positive_gap_sum (by grind)) (common_gap_sum (by grind))
    lyz lyx (by simpa only [M_sym y x] using mxy) myz dx
    (by simpa only [D_sym z y x] using dz) hraw

theorem row_ineq_p2 {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hxz : x < z) :
    D z x y ≤ rowSum z x y := by
  have hraw : 0 ≤ raw z x y := by
    obtain ⟨k,s,t,hk,hs,hs',ht,ht',e₀,e₁,e₂⟩ := chart_exists hx hxy hyz hxz
    have h : 0 ≤ raw (k*1) (k*s) (k*(s+(1-s)*t)) := by
      rw [raw_scale, raw_chart2]
      exact mul_nonneg (pow_nonneg hk _) (mul_nonneg (by positivity) (R2_nonneg hs hs' ht ht'))
    simpa only [e₀,e₁,e₂] using h
  obtain ⟨lxy, lxz, lyx, lyz, lzx, lzy, mxy, mxz, myz, dx, dy, dz⟩ := ordered_kernels hx hxy hyz
  exact weighted_roots (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (positive_gap_sum (by grind)) (common_gap_sum (by grind))
    lzy lzx (by simpa only [M_sym z x] using mxz) (by simpa only [M_sym z y] using myz)
    (by simpa only [D_sym x z y] using dx) (by simpa only [D_sym y z x] using dy) hraw


private theorem amgm (x y : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2*x*y*√(a*b) ≤ x^2*a + y^2*b := by
  rw [Real.sqrt_mul ha]
  have h := sq_nonneg (x*√a - y*√b)
  nlinarith only [h, show (x*√a)^2 = x^2*a by rw [mul_pow, Real.sq_sqrt ha],
    show (y*√b)^2 = y^2*b by rw [mul_pow, Real.sq_sqrt hb]]

/-- Weighted arithmetic–geometric mean for the three pairs in one row. -/
private theorem row_cost {p q r u v w l l' m m' d e f lamQ lamR μq μr : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hl : 0 ≤ l) (hl' : 0 ≤ l') (hm : 0 ≤ m) (hm' : 0 ≤ m')
    (he : 0 ≤ e) (hf : 0 ≤ f) (hq' : 0 ≤ lamQ) (hr' : 0 ≤ lamR)
    (hmq : 0 ≤ μq) (hmr : 0 ≤ μr)
    (row : d ≤ √(lamQ*l*e) + √(lamR*l'*f) + √(μq*μr*m*m')) :
    2*(u*v*w)*(p^2*q*r)*d ≤
      v^2*p^3*r*l + lamQ*(u^2*w^2*q^2*p*r*e) +
      u^2*p^3*q*l' + lamR*(v^2*w^2*r^2*p*q*f) +
      μq*(u^2*p^2*q^2*m) + μr*(v^2*p^2*r^2*m') := by
  have h₁ := mul_le_mul_of_nonneg_left (amgm (v*p) (u*w*q) hl (mul_nonneg hq' he))
    (mul_nonneg hp hr)
  have h₂ := mul_le_mul_of_nonneg_left (amgm (u*p) (v*w*r) hl' (mul_nonneg hr' hf))
    (mul_nonneg hp hq)
  have h₃ := mul_le_mul_of_nonneg_left (amgm (u*q) (v*r) (mul_nonneg hmq hm) (mul_nonneg hmr hm'))
    (sq_nonneg p)
  rw [show l*(lamQ*e) = lamQ*l*e by ring] at h₁
  rw [show l'*(lamR*f) = lamR*l'*f by ring] at h₂
  rw [show μq*m*(μr*m') = μq*μr*m*m' by ring] at h₃
  have h₄ := mul_le_mul_of_nonneg_left row (show 0 ≤ 2*(u*v*w)*(p^2*q*r) by positivity)
  have h₅ := mul_nonneg (sub_nonneg.mpr hw')
    (show 0 ≤ 2*u*v*(p^2*q*r)*√(μq*μr*m*m') by positivity)
  linarith only [h₁,h₂,h₃,h₄,h₅]

private noncomputable def share (a b : ℝ) := a/(a+b)

private theorem share_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ share a b :=
  div_nonneg ha (add_nonneg ha hb)

private theorem share_reverse {a b : ℝ} (h : 0 < a+b) : share b a = 1-share a b := by
  unfold share
  rw [add_comm b a]
  field_simp
  ring

/-- Real pairing of the three path types, with the two orientations of
the triangular path combined in t. The variables u, v, w are the edge
moduli for xy, xz and yz, respectively. -/
noncomputable def pairingValue (x y z p q r u v w t : ℝ) : ℝ :=
  4*(u^2*p^3*q*L x y + v^2*p^3*r*L x z +
     u^2*q^3*p*L y x + w^2*q^3*r*L y z +
     v^2*r^3*p*L z x + w^2*r^3*q*L z y) +
  (4*u^2+2*u^4)*p^2*q^2*M x y + (4*v^2+2*v^4)*p^2*r^2*M x z +
  (4*w^2+2*w^4)*q^2*r^2*M y z +
  (8*t+4*u^2*v^2)*p^2*q*r*D x y z +
  (8*t+4*u^2*w^2)*q^2*p*r*D y x z +
  (8*t+4*v^2*w^2)*r^2*p*q*D z x y

theorem pairing_d3_m4 {x y z p q r u v w t : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (ht : -(u*v*w) ≤ t) : 0 ≤ pairingValue x y z p q r u v w t := by
  rcases (hxy.trans hyz).eq_or_lt with hall | hxz
  · obtain rfl : x = y := by linarith
    subst z
    have hh : delta4 x x x x = 0 := by unfold delta4 h4; ring
    simp [pairingValue, L, M, D, hh]
  obtain ⟨lxy, lxz, lyx, lyz, lzx, lzy, mxy, mxz, myz, dx, dy, dz⟩ := ordered_kernels hx hxy hyz
  let a := g x y
  let b := g x z
  let c := g y z
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 < b := sq_pos_of_ne_zero (sub_ne_zero.mpr hxz.ne)
  have hc : 0 ≤ c := sq_nonneg _
  have hac : 0 < a+c := positive_gap_sum (by grind)
  have row0 := row_ineq_p0 hx hxy hyz hxz
  have cost0 := row_cost hp hq hr hu hv hw hw' lxz lxy mxy mxz dy dz
    (share_nonneg hc ha) (share_nonneg hc hb.le) (share_nonneg hb.le hc) (share_nonneg ha hc) (by
      simpa only [rowSum, share, a, b, c, g_sym y x, g_sym z x, g_sym z y,
        M_sym y x, M_sym z x, M_sym z y, D_sym x z y, D_sym y z x, D_sym z y x, add_comm] using row0)
  have row1 := row_ineq_p1 hx hxy hyz hxz
  have cost1 := row_cost hq hp hr hu hw hv hv' lyz lyx mxy myz dx dz
    (share_nonneg hb.le ha) (share_nonneg hb.le hc) (share_nonneg hc hb.le) (share_nonneg ha hb.le) (by
      simpa only [rowSum, share, a, b, c, g_sym y x, g_sym z x, g_sym z y,
        M_sym y x, M_sym z x, M_sym z y, D_sym x z y, D_sym y z x, D_sym z y x, add_comm] using row1)
  have row2 := row_ineq_p2 hx hxy hyz hxz
  have cost2 := row_cost hr hp hq hv hw hu hu' lzy lzx mxz myz dx dy
    (share_nonneg ha hb.le) (share_nonneg ha hc) (share_nonneg hc ha) (share_nonneg hb.le ha) (by
      simpa only [rowSum, share, a, b, c, g_sym y x, g_sym z x, g_sym z y,
        M_sym y x, M_sym z x, M_sym z y, D_sym x z y, D_sym y z x, D_sym z y x, add_comm] using row2)
  have sab := share_reverse (add_pos_of_nonneg_of_pos ha hb)
  have sac := share_reverse hac
  have sbc := share_reverse (add_pos_of_pos_of_nonneg hb hc)
  simp only [sab, sac, sbc] at cost0 cost1 cost2
  have hsign : 0 ≤ t+u*v*w := by linarith only [ht]
  have htriangle := mul_nonneg hsign (show 0 ≤ p^2*q*r*D x y z + q^2*p*r*D y x z +
      r^2*p*q*D z x y by positivity)
  have halt : 0 ≤ u^4*p^2*q^2*M x y + v^4*p^2*r^2*M x z + w^4*q^2*r^2*M y z := by positivity
  unfold pairingValue
  linarith only [cost0, cost1, cost2, htriangle, halt]

-- #print axioms R0_nonneg
-- #print axioms R1_nonneg
-- #print axioms R2_nonneg
-- #print axioms sq_le_sum_three_sqrt_sq
-- #print axioms row_ineq_p0
-- #print axioms row_ineq_p1
-- #print axioms row_ineq_p2
-- #print axioms pairing_d3_m4
end RefinedBMV.Cert44
