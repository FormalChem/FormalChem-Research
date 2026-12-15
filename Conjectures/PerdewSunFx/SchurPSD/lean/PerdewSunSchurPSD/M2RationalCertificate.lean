import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunSchurPSD

def m2Alpha : ℚ := 9 / 13

def m2Atoms : List (ℚ × ℚ) := [
  (259/30, 24/7),
  (191/15, 27/4),
  (175/11, 79/14),
  (221/12, 147/17),
  (680/31, 175/17),
  (393/16, 39/8),
  (425/16, 125/19),
  (863/30, 104/19),
  (859/27, 48/7),
  (1098/31, 54/13),
  (1109/29, 21/10),
  (373/9, 29/19),
  (501/11, 4/9)]

set_option maxHeartbeats 1000000 in
def m2Cells : List (ℚ × ℚ × ℕ) := [
  (0, 3/64, 2525643423),
  (3/64, 3/32, 10158212029),
  (3/32, 9/64, 10461653394),
  (9/64, 3/16, 3865944522),
  (3/16, 27/128, 261228681),
  (27/128, 57/256, 9147959),
  (57/256, 15/64, 359386),
  (15/64, 9/32, 124681034),
  (9/32, 21/64, 66675522),
  (21/64, 45/128, 683520),
  (45/128, 3/8, 14180562),
  (3/8, 27/64, 36601737),
  (27/64, 111/256, 861375),
  (111/256, 57/128, 0),
  (57/128, 15/32, 787980),
  (15/32, 33/64, 19893151),
  (33/64, 69/128, 4639301),
  (69/128, 9/16, 20210),
  (9/16, 75/128, 491785),
  (75/128, 39/64, 4533964),
  (39/64, 81/128, 3790546),
  (81/128, 21/32, 79968),
  (21/32, 45/64, 0),
  (45/64, 93/128, 1144921),
  (93/128, 3/4, 225446),
  (3/4, 51/64, 0),
  (51/64, 105/128, 71529),
  (105/128, 27/32, 1085493),
  (27/32, 15/16, 387405),
  (15/16, 33/32, 0),
  (33/32, 135/128, 0),
  (135/128, 273/256, 622697),
  (273/256, 69/64, 0),
  (69/64, 9/8, 0),
  (9/8, 75/64, 0),
  (75/64, 603/512, 360945),
  (603/512, 303/256, 891288),
  (303/256, 153/128, 0),
  (153/128, 39/32, 0),
  (39/32, 21/16, 0),
  (21/16, 45/32, 0),
  (45/32, 3/2, 0),
  (3/2, 387/256, 0),
  (387/256, 195/128, 0),
  (195/128, 99/64, 0),
  (99/64, 51/32, 0),
  (51/32, 27/16, 0),
  (27/16, 57/32, 0),
  (57/32, 915/512, 0),
  (915/512, 459/256, 0),
  (459/256, 231/128, 0),
  (231/128, 117/64, 0),
  (117/64, 15/8, 0),
  (15/8, 63/32, 0),
  (63/32, 33/16, 0),
  (33/16, 531/256, 0),
  (531/256, 2127/1024, 9527),
  (2127/1024, 1065/512, 788525),
  (1065/512, 267/128, 444892),
  (267/128, 135/64, 0),
  (135/64, 543/256, 0),
  (543/256, 273/128, 0),
  (273/128, 69/32, 0),
  (69/32, 9/4, 0),
  (9/4, 75/32, 0),
  (75/32, 153/64, 0),
  (153/64, 309/128, 0),
  (309/128, 621/256, 0),
  (621/256, 1245/512, 0),
  (1245/512, 39/16, 0),
  (39/16, 81/32, 0),
  (81/32, 21/8, 0),
  (21/8, 45/16, 0),
  (45/16, 3, 0),
  (3, 99/32, 0),
  (99/32, 51/16, 0),
  (51/16, 27/8, 0),
  (27/8, 57/16, 0),
  (57/16, 15/4, 0),
  (15/4, 63/16, 0),
  (63/16, 33/8, 0),
  (33/8, 69/16, 0),
  (69/16, 9/2, 0),
  (9/2, 75/16, 0),
  (75/16, 39/8, 0),
  (39/8, 81/16, 0),
  (81/16, 21/4, 0),
  (21/4, 87/16, 0),
  (87/16, 45/8, 0),
  (45/8, 93/16, 0),
  (93/16, 6, 0)]

def sinPoly (z : ℚ) : ℚ := z^1 / 1 - z^3 / 6 + z^5 / 120 - z^7 / 5040 + z^9 / 362880 - z^11 / 39916800 + z^13 / 6227020800 - z^15 / 1307674368000 + z^17 / 355687428096000 - z^19 / 121645100408832000 + z^21 / 51090942171709440000 - z^23 / 25852016738884976640000 + z^25 / 15511210043330985984000000 - z^27 / 10888869450418352160768000000 + z^29 / 8841761993739701954543616000000

def piApprox : ℚ := 314159265358979323846 / 10^20

structure TrigSample where
  turns : ℤ
  z : ℚ
  value : ℚ

def sampleShift (cosine : Bool) (n : ℤ) : ℚ :=
  (if cosine then 1/2 else 0) - 2*n

def sampleError (x : ℚ) (cosine : Bool) (s : TrigSample) : ℚ :=
  let shift := sampleShift cosine s.turns
  |x + shift*piApprox - s.z| + |shift| / 10^20 +
    |s.z|^30 / (30:ℕ).factorial + |sinPoly s.z - s.value|

def roundSample (q : ℚ) : ℚ := (⌊q*10^14 + 1/2⌋ : ℚ) / 10^14

def makeSample (x : ℚ) (b : Bool) : TrigSample :=
  let n := ⌊(x + (if b then 1/2 else 0)*piApprox)/(2*piApprox) + 1/2⌋
  let z := roundSample (x + sampleShift b n * piApprox)
  ⟨n, z, roundSample (sinPoly z)⟩

def trigTol : ℚ := 1 / 10^12
def goodSamples (a h : ℚ) (p : ℚ × ℚ) : Prop :=
  let x := p.1 * (a+h/2)
  sampleError x false (makeSample x false) ≤ trigTol ∧
  sampleError x true (makeSample x true) ≤ trigTol

instance (a h : ℚ) (p : ℚ × ℚ) : Decidable (goodSamples a h p) := by unfold goodSamples; infer_instance

/-- Centered power-to-Bernstein conversion on a cell of degree eight. -/
def basisCoeff (i j : Fin 9) : ℚ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![-1/2, -3/8, -1/4, -1/8, 0, 1/8, 1/4, 3/8, 1/2],
    ![1/4, 1/8, 1/28, -1/56, -1/28, -1/56, 1/28, 1/8, 1/4],
    ![-1/8, -1/32, 1/112, 3/224, 0, -3/224, -1/112, 1/32, 1/8],
    ![1/16, 0, -1/112, 0, 3/560, 0, -1/112, 0, 1/16],
    ![-1/32, 1/128, 1/448, -3/896, 0, 3/896, -1/448, -1/128, 1/32],
    ![1/64, -1/128, 1/448, 1/896, -1/448, 1/896, 1/448, -1/128, 1/64],
    ![-1/128, 3/512, -1/256, 1/512, 0, -1/512, 1/256, -3/512, 1/128],
    ![1/256, -1/256, 1/256, -1/256, 1/256, -1/256, 1/256, -1/256, 1/256]] j i

def phaseDerivative {R : Type*} [Neg R] (j : Fin 9) (s c : R) : R :=
  match j.val % 4 with
  | 0 => s
  | 1 => c
  | 2 => -s
  | _ => -c

def atomCoeff (k w h s c : ℚ) (j : Fin 9) :=
  (w/k) * (k*h)^j.val / j.val.factorial * phaseDerivative j s c

def atomError (k w h : ℚ) :=
  w/k * ((k*h/2)^9 / (Nat.factorial 9) +
    ∑ j : Fin 9, (k*h/2)^j.val / j.val.factorial * trigTol)

structure CellModel where
  coeff : Fin 9 → ℚ
  error : ℚ

def CellModel.add (p q : CellModel) : CellModel :=
  ⟨fun j => p.coeff j + q.coeff j, p.error + q.error⟩

def baseModel (a h : ℚ) : CellModel :=
  ⟨![1/2 - m2Alpha*(a+h/2), -m2Alpha*h, 0, 0, 0, 0, 0, 0, 0], 0⟩

def atomModel (a h : ℚ) (p : ℚ × ℚ) : CellModel :=
  let x := p.1 * (a+h/2)
  ⟨atomCoeff p.1 p.2 h (makeSample x false).value (makeSample x true).value,
   atomError p.1 p.2 h⟩

def fullModel (a h : ℚ) (l : List (ℚ × ℚ)) : CellModel :=
  l.foldr (fun p q => (atomModel a h p).add q) (baseModel a h)

def CellModel.upperCoeff (p : CellModel) (i : Fin 9) : ℚ :=
  max 0 ((∑ j : Fin 9, p.coeff j * basisCoeff i j) + p.error)

def CellModel.cellUpper (p : CellModel) (a h : ℚ) : ℚ :=
  h * ∑ i : Fin 9, p.upperCoeff i * ((a+h*(i.val+1)/10)/9)

def areaScale : ℚ := 10^12

def cellOK (c : ℚ × ℚ × ℕ) : Prop :=
  let a := c.1
  let h := c.2.1 - a
  0 ≤ a ∧ 0 < h ∧ (∀ p ∈ m2Atoms, goodSamples a h p) ∧
    (fullModel a h m2Atoms).cellUpper a h ≤ c.2.2 / areaScale

instance (c : ℚ × ℚ × ℕ) : Decidable (cellOK c) := by unfold cellOK; infer_instance

def partitionOK (a b : ℚ) : List (ℚ × ℚ × ℕ) → Bool
  | [] => a == b
  | c :: l => (a == c.1) && partitionOK c.2.1 b l

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem m2_all_cells_checked : ∀ c ∈ m2Cells, cellOK c := by decide +kernel

end PerdewSunSchurPSD
