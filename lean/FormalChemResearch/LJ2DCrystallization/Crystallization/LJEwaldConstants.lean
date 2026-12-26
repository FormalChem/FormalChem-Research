module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBochnerKernel
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36AtomicCert
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJ2DAnalyticBridgeAndUniqueness
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJA2ThetaPoisson
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36Spectral
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJKernelIV

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

open LJBochnerKernel LJMod36AtomicCert LJ2DAnalyticBridgeAndUniqueness
open LJKernelIV LJA2ThetaPoisson
open LJMod36Spectral hiding bGeom bGeom_pos

namespace LJEwaldConstants

/-! Dyadic enclosures at denominator `2^160`. The exported boxes contain only
integer endpoints. Their value lemmas check the arithmetic used to obtain them. -/

def sqrt3Box := sqrtBox 2531395091202226821444082793948437699496376808652
  2531395091202226821444082793948437699496376808653

theorem sqrt3Box_val : sqrt3Box =
    ⟨2531395091202226821444082793948437699496376808652,
     2531395091202226821444082793948437699496376808653⟩ := by decide +kernel

theorem sqrt3Box_mem : sqrt3Box.Mem (Real.sqrt 3) := by
  simpa only [Int.cast_ofNat, sqrt3Box, sqrtBox] using
    (mem_sqrtBox_int (x := 3) (lo := sqrt3Box.lo) (hi := sqrt3Box.hi)
      (by decide +kernel) (by decide +kernel))

theorem two_mem : (RI.point 2).Mem 2 := by
  simpa only [Int.cast_ofNat] using RI.mem_point 2

def bGeomBox : RI :=
  ⟨1265697545601113410722041396974218849748188404326, 1265697545601113410722041396974218849748188404327⟩

theorem bGeomBox_val : bGeomBox = sqrt3Box.divNat 2 := by decide +kernel

theorem bGeomBox_mem : bGeomBox.Mem bGeom := by
  rw [bGeomBox_val, bGeom]
  simpa only [Nat.cast_ofNat] using RI.mem_divNat sqrt3Box_mem (by decide : 0 < 2)

def tStarBox : RI :=
  ⟨1687596727468151214296055195965625132997584539100, 1687596727468151214296055195965625132997584539103⟩

theorem tStarBox_val : tStarBox = (RI.point 2).mul sqrt3Box.invPos := by decide +kernel

theorem tStarBox_mem : tStarBox.Mem tStar := by
  rw [tStarBox_val, tStar, div_eq_mul_inv]
  exact RI.mem_mul two_mem (RI.mem_invPos sqrt3Box_mem (by decide +kernel))

def cScaleBox : RI :=
  ⟨5301741481236120285437915476688668098259187692940, 5301741481236120285437915476688668098259187694567⟩

theorem cScaleBox_val : cScaleBox = piBox.mul tStarBox := by decide +kernel

theorem cScaleBox_mem : cScaleBox.Mem cScale := by
  rw [cScaleBox_val]
  exact RI.mem_mul mem_piBox tStarBox_mem

def kappaBox : RI :=
  ⟨127540077973561636705133477770647531345948750658, 127540077973561636705133477770647531345948750698⟩

theorem kappaBox_val : kappaBox = piBox.divNat 36 := by decide +kernel

theorem kappaBox_mem : kappaBox.Mem kappa := by
  rw [kappaBox_val, kappa]
  simpa only [Nat.cast_ofNat] using RI.mem_divNat mem_piBox (by decide : 0 < 36)

/-! Shell moments and the one-sided bound on the omitted positive tail. -/

def steps (q : ℤ) : ℕ :=
  if q ≥ 14 then 1 else if q ≥ 7 then 2 else if q ≥ 4 then 3 else if q ≥ 2 then 4 else 5

def argument (q : ℤ) : RI := cScaleBox.mul (RI.point q)

def shellRaw (s : ℕ) (q : ℤ) : RI :=
  let x := argument q
  let primal := (RI.rangeSum (fun j => (x.pow j).divNat j.factorial) s).divNat (q.toNat ^ s)
  let dual := ((cScaleBox.pow s).divNat (s-1).factorial).mul (scaledExpIntBox s (steps q) x)
  (expBox x.neg).mul (primal.add dual)

def shellData : List (ℤ × RI × RI) :=
  [(1, ⟨583936026463951953537729841966288344361247102511, 583936026463951953537729841966288344361247133382⟩,
     ⟨1309586222288582463043875909040093201803906649127, 1309586222288582463043875909040093201803906700252⟩),
   (3, ⟨120128637282153198871791761417912521687451647, 120128637282153198871791761417912521687451670⟩,
     ⟨112144962651234989664681917211560095479735371, 112144962651234989664681917211560095479735614⟩),
   (4, ⟨2380095046760537728283824503721675600780885, 2380095046760537728283824503721675600780893⟩,
     ⟨2080436673690429597244837693178063489283941, 2080436673690429597244837693178063489283965⟩),
   (7, ⟨25486460260580210108742088845918804442, 25486460260580210108742088845918804445⟩,
     ⟨20954981784171209165989735833886496765, 20954981784171209165989735833886496768⟩),
   (9, ⟨14016647134251112600870698340062892, 14016647134251112600870698340062894⟩,
     ⟨11381171211906834227378222458187250, 11381171211906834227378222458187252⟩),
   (12, ⟨197681341355571581870104346386, 197681341355571581870104346388⟩,
     ⟨159130492997995775372218673798, 159130492997995775372218673799⟩),
   (13, ⟨4852147144437392663520867836, 4852147144437392663520867838⟩,
     ⟨3899359175747300562191295611, 3899359175747300562191295613⟩),
   (16, ⟨74109010956068834892869, 74109010956068834892870⟩,
     ⟨59359051086112015692972, 59359051086112015692974⟩),
   (19, ⟨1172879432121915117, 1172879432121915118⟩,
     ⟨937651335420018235, 937651335420018236⟩),
   (21, ⟨750049306250060, 750049306250062⟩,
     ⟨599112077512206, 599112077512208⟩),
   (25, ⟨314701673, 314701674⟩,
     ⟨251085725, 251085726⟩)]

def ewaldShellBox (s : ℕ) (q : ℤ) : RI :=
  if s = 3 ∨ s = 6 then
    match shellData.lookup q with
    | some (x,y) => if s = 3 then x else y
    | none => shellRaw s q
  else shellRaw s q

theorem ewaldShellBox_val (s : ℕ) (q : ℤ) (hq : q ∈ ewaldShells.map Prod.fst) :
    ewaldShellBox s q = shellRaw s q := by
  by_cases h₃ : s = 3
  · subst s
    exact (by decide +kernel : ∀ r ∈ ewaldShells.map Prod.fst, ewaldShellBox 3 r = shellRaw 3 r) q hq
  by_cases h₆ : s = 6
  · subst s
    exact (by decide +kernel : ∀ r ∈ ewaldShells.map Prod.fst, ewaldShellBox 6 r = shellRaw 6 r) q hq
  unfold ewaldShellBox
  exact ite_eq_right (not_or.mpr ⟨h₃, h₆⟩)

def shellSum (s : ℕ) : List (ℤ × ℕ) → RI
  | [] => RI.point 0
  | (q,m) :: qs => ((RI.point m).mul (ewaldShellBox s q)).add (shellSum s qs)

def finiteBox (s : ℕ) : RI :=
  ((cScaleBox.pow s).divNat ((s-1).factorial * s * (s-1))).add (shellSum s ewaldShells)

theorem shell_bounds (q : ℤ) (hq : q ∈ ewaldShells.map Prod.fst) :
    0 < q ∧ 100 * scale ≤ 2 ^ steps q * (argument q).lo ∧
      2 ^ steps q * (argument q).hi ≤ 200 * scale ∧ (argument q).hi ≤ 128 * scale := by
  have h : ∀ r ∈ ewaldShells.map Prod.fst, 0 < r ∧
      100 * scale ≤ 2 ^ steps r * (argument r).lo ∧
      2 ^ steps r * (argument r).hi ≤ 200 * scale ∧ (argument r).hi ≤ 128 * scale := by
    decide +kernel
  exact h q hq

theorem ewaldShellBox_mem (s : ℕ) (hs : 1 ≤ s) (q : ℤ) (hq : q ∈ ewaldShells.map Prod.fst) :
    (ewaldShellBox s q).Mem (normalizedEwaldTerm s q) := by
  obtain ⟨hq0, hl, hu, he⟩ := shell_bounds q hq
  have hx : (argument q).Mem (cScale * q) := RI.mem_mul cScaleBox_mem (RI.mem_point q)
  have hx0 : 0 < cScale * q := mul_pos cScale_pos (by exact_mod_cast hq0)
  have hl' : 100 * (scale:ℝ) ≤ 2 ^ steps q * ((argument q).lo : ℝ) := by exact_mod_cast hl
  have hu' : (2:ℝ) ^ steps q * (argument q).hi ≤ 200 * (scale:ℝ) := by exact_mod_cast hu
  have he' : ((argument q).hi : ℝ) ≤ 128 * (scale:ℝ) := by exact_mod_cast he
  have hp : (0:ℝ) ≤ 2 ^ steps q := by positivity
  have hi := mem_scaledExpIntBox hs (steps q) hx hx0
    (by
      apply (mul_le_mul_iff_left₀ scale_pos).mp
      linarith only [hl', mul_le_mul_of_nonneg_left hx.1 hp])
    (.inr (by
      apply (mul_le_mul_iff_left₀ scale_pos).mp
      linarith only [hu', mul_le_mul_of_nonneg_left hx.2 hp]))
  have hq' : (q.toNat : ℝ) = q := by
    exact_mod_cast Int.toNat_of_nonneg hq0.le
  rw [ewaldShellBox_val s q hq, normalizedEwaldTerm_eq s hs q hq0]
  apply RI.mem_mul (mem_expBox (RI.mem_neg hx) 10 (by
    rw [abs_neg, abs_of_pos hx0]
    apply (mul_le_mul_iff_left₀ scale_pos).mp
    norm_num
    linarith only [hx.2, he']))
  apply RI.mem_add
  · simpa only [Nat.cast_pow, hq'] using
      RI.mem_divNat (RI.mem_rangeSum (f := fun j => ((argument q).pow j).divNat j.factorial)
        (g := fun j => (cScale * q)^j / (j.factorial:ℝ))
        (fun j => RI.mem_divNat (RI.mem_pow hx j) j.factorial_pos) s)
        (pow_pos (by omega : 0 < q.toNat) s)
  · exact RI.mem_mul (RI.mem_divNat (RI.mem_pow cScaleBox_mem s) (s-1).factorial_pos) hi

theorem shellSum_mem (s : ℕ) (hs : 1 ≤ s) (zs : List (ℤ × ℕ)) (hz : zs ⊆ ewaldShells) :
    (shellSum s zs).Mem (zs.map fun z => (z.2:ℝ) * normalizedEwaldTerm s z.1).sum := by
  induction zs with
  | nil => simpa [shellSum] using RI.mem_point 0
  | cons z zs ih =>
    obtain ⟨q,m⟩ := z
    rw [List.map_cons, List.sum_cons]
    have hm : (RI.point m).Mem (m:ℝ) := by simpa using RI.mem_point m
    exact RI.mem_add (RI.mem_mul hm (ewaldShellBox_mem s hs q
      (List.mem_map.mpr ⟨(q,m), hz (by simp), rfl⟩))) (ih (by
        intro z h
        exact hz (List.mem_cons_of_mem _ h)))

theorem finiteBox_mem (s : ℕ) (hs : 2 ≤ s) : (finiteBox s).Mem (ewaldFinite s) := by
  apply RI.mem_add _ (shellSum_mem s (by omega) ewaldShells (by exact fun _ h => h))
  have hd : 0 < (s-1).factorial * s * (s-1) :=
    mul_pos (mul_pos (s-1).factorial_pos (by omega)) (by omega)
  simpa only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ s by omega), Nat.cast_one] using
    RI.mem_divNat (RI.mem_pow cScaleBox_mem s) hd

def Z6Box : RI :=
  ⟨9318361328888721048511641235288884967401512556379, 9318361328888721048511641235288884967401645743938⟩

def Z12Box : RI :=
  ⟨8783352895776532108646755502548265525926044206680, 8783352895776532108646755502548265525926177513528⟩

def aStarBox : RI :=
  ⟨1447169620708610172216317159319323474093333688358, 1447169620708610172216317159319323474093340796431⟩

def withTail (s : ℕ) := (finiteBox s).add ⟨0, 132996649⟩

theorem Z6Box_val : Z6Box = withTail 3 := by decide +kernel

theorem Z12Box_val : Z12Box = withTail 6 := by decide +kernel

theorem tail_mem (s : ℕ) (hs : s = 3 ∨ s = 6) :
    (RI.mk 0 132996649).Mem (normalizedEwaldTail s) := by
  obtain ⟨hn, ht⟩ := normalizedEwaldTail_bounds s hs
  constructor
  · rw [Int.cast_zero]
    exact mul_nonneg scale_pos.le hn
  · exact (mul_le_mul_of_nonneg_left ht.le scale_pos.le).trans (by norm_num [scale])

theorem Z6Box_mem : Z6Box.Mem Z_A2_6 := by
  rw [Z6Box_val, Z_A2_6_ewald_finite]
  exact RI.mem_add (finiteBox_mem 3 (by decide)) (tail_mem 3 (.inl rfl))

theorem Z12Box_mem : Z12Box.Mem Z_A2_12 := by
  rw [Z12Box_val, Z_A2_12_ewald_finite]
  exact RI.mem_add (finiteBox_mem 6 (by decide)) (tail_mem 6 (.inr rfl))

theorem a_star_pos : 0 < a_star Z_A2_6 Z_A2_12 :=
  Real.rpow_pos_of_pos (div_pos Z_A2_12_pos Z_A2_6_pos) _

theorem ell_pos : 0 < Real.sqrt bGeom * a_star Z_A2_6 Z_A2_12 :=
  mul_pos (Real.sqrt_pos.mpr bGeom_pos) a_star_pos

theorem aStarBox_val :
    aStarBox = ⟨1447169620708610172216317159319323474093333688358, 1447169620708610172216317159319323474093340796431⟩ := by decide +kernel

/-- The endpoint check uses the worst denominator and numerator on each side. -/
theorem sixth_bounds :
    0 ≤ aStarBox.lo ∧ 0 ≤ aStarBox.hi ∧
    aStarBox.lo ^ 6 * Z6Box.hi ≤ scale ^ 6 * Z12Box.lo ∧
    scale ^ 6 * Z12Box.hi ≤ aStarBox.hi ^ 6 * Z6Box.lo := by decide +kernel

theorem aStarBox_mem : aStarBox.Mem (a_star Z_A2_6 Z_A2_12) := by
  have hpow : a_star Z_A2_6 Z_A2_12 ^ 6 = Z_A2_12 / Z_A2_6 := by
    simpa [a_star, one_div] using
      Real.rpow_inv_natCast_pow (div_pos Z_A2_12_pos Z_A2_6_pos).le (by decide : 6 ≠ 0)
  have hs := mul_pos scale_pos Z_A2_6_pos
  have he : ((scale:ℝ) * a_star Z_A2_6 Z_A2_12)^6 * ((scale:ℝ) * Z_A2_6) =
      (scale:ℝ)^6 * ((scale:ℝ) * Z_A2_12) := by
    rw [mul_pow, hpow]
    field_simp [Z_A2_6_pos.ne']
  obtain ⟨_, hh, hl, hu⟩ := sixth_bounds
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (mul_pos scale_pos a_star_pos).le
    apply (mul_le_mul_iff_left₀ hs).mp
    rw [he]
    exact (mul_le_mul_of_nonneg_left Z6Box_mem.2 (by positivity)).trans
      (le_trans (by exact_mod_cast hl : (aStarBox.lo:ℝ)^6 * Z6Box.hi ≤
        (scale:ℝ)^6 * Z12Box.lo) (mul_le_mul_of_nonneg_left Z12Box_mem.1 (by positivity)))
  · apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by exact_mod_cast hh)
    apply (mul_le_mul_iff_left₀ hs).mp
    rw [he]
    exact (mul_le_mul_of_nonneg_left Z12Box_mem.2 (by positivity)).trans
      (le_trans (by exact_mod_cast hu : (scale:ℝ)^6 * Z12Box.hi ≤
        (aStarBox.hi:ℝ)^6 * Z6Box.lo) (mul_le_mul_of_nonneg_left Z6Box_mem.1 (by positivity)))

theorem a_star_ge_98_100 : (98 / 100 : ℝ) ≤ a_star Z_A2_6 Z_A2_12 :=
  le_trans (by norm_num [aStarBox, scale]) (RI.lower_le aStarBox_mem)

noncomputable def ell2Val := bGeom * a_star Z_A2_6 Z_A2_12 ^ 2
noncomputable def CposVal := Real.pi ^ 6 / (120 * ell2Val ^ 6)
noncomputable def CnegVal := Real.pi ^ 3 / ell2Val ^ 3

def ell2Box : RI :=
  ⟨1240995480148812286031051520426553065601100299468, 1240995480148812286031051520426553065601112490283⟩

theorem ell2Box_val : ell2Box = bGeomBox.mul (aStarBox.pow 2) := by decide +kernel

theorem ell2Box_mem : ell2Box.Mem ell2Val := by
  rw [ell2Box_val]
  exact RI.mem_mul bGeomBox_mem (RI.mem_pow aStarBox_mem 2)

def eTriBox : RI :=
  ⟨-4942979001645362415451610359391193416703129034427, -4942979001645362415451610359391193416702912713452⟩

theorem eTriBox_val : eTriBox = (Z6Box.pow 2).neg.mul ((RI.point 2).mul Z12Box).invPos := by decide +kernel

theorem eTriBox_mem : eTriBox.Mem (e_tri Z_A2_6 Z_A2_12) := by
  rw [eTriBox_val, e_tri, div_eq_mul_inv]
  exact RI.mem_mul (RI.mem_neg (RI.mem_pow Z6Box_mem 2))
    (RI.mem_invPos (RI.mem_mul two_mem Z12Box_mem) (by decide +kernel))

def CposBox : RI :=
  ⟨31238626838861523805555102801251049438172526866967, 31238626838861523805555102801251049438174368144987⟩

theorem CposBox_val : CposBox = (piBox.pow 6).mul ((RI.point 120).mul (ell2Box.pow 6)).invPos := by decide +kernel

theorem CposBox_mem : CposBox.Mem CposVal := by
  have hn : (RI.point 120).Mem 120 := by simpa using RI.mem_point 120
  rw [CposBox_val, CposVal, div_eq_mul_inv]
  exact RI.mem_mul (RI.mem_pow mem_piBox 6)
    (RI.mem_invPos (RI.mem_mul hn (RI.mem_pow ell2Box_mem 6)) (by decide +kernel))

def CnegBox : RI :=
  ⟨74017812131647235042854436300796001844688047934309, 74017812131647235042854436300796001844690229325543⟩

theorem CnegBox_val : CnegBox = (piBox.pow 3).mul (ell2Box.pow 3).invPos := by decide +kernel

theorem CnegBox_mem : CnegBox.Mem CnegVal := by
  rw [CnegBox_val, CnegVal, div_eq_mul_inv]
  exact RI.mem_mul (RI.mem_pow mem_piBox 3)
    (RI.mem_invPos (RI.mem_pow ell2Box_mem 3) (by decide +kernel))

end LJEwaldConstants
