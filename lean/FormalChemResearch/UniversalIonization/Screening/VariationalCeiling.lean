module

public import FormalChemResearch.UniversalIonization.Screening.AngularMoments

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Universal

/-- A trial consists of uniform surface measures with integer masses on rational spheres.
    The off-diagonal angular average of the Coulomb factor is 1 / max r t. -/
def shellMassCounts : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 206023, 357166, 362635, 367122, 369124, 370299, 370028, 368176, 365358, 361571, 356605, 350669, 344053, 336752, 328697, 320013, 310881, 301341, 291378, 281079, 270559, 259846, 248945, 237945, 226935, 215909, 204861, 193886, 183061, 172350, 161752, 151367, 141226, 131268, 121543, 112143, 102996, 94086, 50354, 0, 0]

def shellTrial (counts : List ℕ) (q : ℚ) : List (ℚ × ℚ) :=
  counts.zipIdx.filterMap fun (w, i) => if w = 0 then none else some (q^i, w)

def shellQuotientS4 (shells : List (ℚ × ℚ)) : ℚ :=
  let mass := (shells.map Prod.snd).sum
  let moment := (shells.map fun (r,w) => w*r^3).sum
  let energy := (shells.map fun (r,w) =>
    (shells.map fun (t,v) => w*v*((r^4+t^4)/(2*max r t))).sum).sum
  energy/(mass*moment)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem radial_trial_upper_s40 :
    shellQuotientS4 (shellTrial shellMassCounts (41/40)) ≤ 9426559/10000000 := by
  decide +kernel

/-- Power coefficients in ascending order. -/
def horner (z : ℝ) : List ℚ → ℝ
  | [] => 0
  | c :: cs => (c:ℝ)+z*horner z cs

def addCoeffs : List ℚ → List ℚ → List ℚ
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a+b) :: addCoeffs as bs

def linearProduct (a b : ℚ) (p : List ℚ) :=
  addCoeffs (p.map (a*·)) (0 :: p.map (b*·))

private theorem horner_add (z : ℝ) (a b : List ℚ) :
    horner z (addCoeffs a b) = horner z a + horner z b := by
  induction a generalizing b with
  | nil => simp [addCoeffs,horner]
  | cons h a ih =>
    cases b <;> simp [addCoeffs,horner,ih]
    ring

private theorem horner_scale (z : ℝ) (p : List ℚ) (a : ℚ) :
    horner z (p.map (a*·)) = a*horner z p := by
  induction p with
  | nil => simp [horner]
  | cons h p ih => simp [horner,ih]; ring

private theorem horner_linear (z : ℝ) (a b : ℚ) (p : List ℚ) :
    horner z (linearProduct a b p) = (a+(b:ℝ)*z)*horner z p := by
  simp [linearProduct,horner_add,horner_scale,horner]
  ring

/-- For y ≥ 0, substitute z = (l+r*y)/(1+y) and clear each Horner denominator. -/
def mobius (l r : ℚ) : List ℚ → List ℚ × List ℚ
  | [] => ([],[1])
  | a :: as =>
    let (p,d) := mobius l r as
    let d' := linearProduct 1 1 d
    (addCoeffs (d'.map (a*·)) (linearProduct l r p), d')

private theorem mobius_eval (l r : ℚ) (y z : ℝ)
    (h : (1+y)*z = l+(r:ℝ)*y) (p : List ℚ) :
    horner y (mobius l r p).1 = (1+y)^p.length * horner z p ∧
    horner y (mobius l r p).2 = (1+y)^p.length := by
  induction p with
  | nil => simp [mobius,horner]
  | cons a as ih =>
    simp only [mobius,horner_add,horner_scale,horner_linear,Rat.cast_one,one_mul,ih.1,ih.2,
      List.length_cons, pow_succ,horner]
    constructor
    · rw [← h]
      ring
    · ring

def checkBernstein (l r : ℚ) (p : List ℚ) : Bool :=
  (mobius l r p).1.all (fun c => decide (0 ≤ c)) &&
    decide (0 ≤ p.foldr (fun c a => c+r*a) 0)

private theorem bernstein_sound (l r : ℚ) (p : List ℚ) (hc : checkBernstein l r p = true)
    (z : ℝ) (hz : (l:ℝ) ≤ z) (hr : z ≤ (r:ℝ)) : 0 ≤ horner z p := by
  simp only [checkBernstein,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  rcases hr.eq_or_lt with h | h
  · subst z
    have H (xs : List ℚ) : horner r xs = ((xs.foldr (fun c a => c+r*a) 0:ℚ):ℝ) := by
      induction xs with
      | nil => simp [horner]
      | cons c xs ih => simp [horner,ih]
    rw [H]
    exact_mod_cast hc.2
  let y := (z-l)/(r-z)
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h.le)
  have hsub : (1+y)*z = (l:ℝ)+(r:ℝ)*y := by
    dsimp [y]
    field_simp
    ring
  have hp (xs : List ℚ) (ha : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ horner y xs := by
    induction xs with
    | nil => rfl
    | cons c xs ih =>
      exact add_nonneg (by exact_mod_cast ha c (by simp) : (0:ℝ) ≤ c)
        (mul_nonneg hy (ih (fun v hv => ha v (List.mem_cons_of_mem _ hv))))
  have H := hp _ hc.1
  rw [(mobius_eval l r y z hsub p).1] at H
  exact nonneg_of_mul_nonneg_right H (by positivity)

/-- Angular moments of the normalized density proportional to (1±cos θ)^m. -/
def shellProfile (rows : List (List ℕ)) : List (ℚ × ℚ) :=
  let degrees : List ℤ := [0,2,-2,8,-8]
  let basis := (List.range 9).map fun l => degrees.map fun m => shellMoment m l
  let moments := rows.map fun row => basis.map fun v =>
    (row.zipWith (fun w f => (w:ℚ)*f) v).sum
  let weight : ℚ := (rows.map List.sum).sum
  let base : ℚ := 25/27
  (moments.zipIdx.map fun (row,i) =>
    let num := (moments.zipIdx.map fun (other,j) =>
      (List.range 9 |>.map fun l =>
        row[l]! * other[l]! * base^((j-i) + ((i-j)+(j-i))*l)).sum).sum
    (num,weight*row[0]!)).reverse

def shellDeficit (rows : List (List ℕ)) : List ℚ :=
  (shellProfile rows).map (fun p => (4769/5000)*p.2-p.1)

def trial4 : List (List ℕ) :=
  [[0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [8175726, 78, 0, 0, 0],
   [12536221, 0, 0, 0, 0],
   [12436705, 5032, 4798, 0, 0],
   [11922842, 0, 0, 0, 0],
   [11073175, 0, 173, 0, 0],
   [10009785, 0, 0, 0, 0],
   [8816216, 0, 0, 0, 0],
   [7565897, 0, 0, 0, 0],
   [6317931, 0, 0, 0, 0],
   [5117052, 0, 0, 0, 0],
   [3997685, 0, 0, 0, 0],
   [2020658, 0, 25, 0, 0],
   [0, 0, 0, 0, 0]]

def trial6 : List (List ℕ) :=
  [[0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [11243553, 1581, 1566, 0, 0],
   [13323839, 0, 0, 0, 0],
   [13026688, 0, 0, 0, 0],
   [12276183, 0, 0, 0, 0],
   [11205218, 0, 0, 0, 0],
   [9932526, 0, 0, 0, 0],
   [8557560, 625, 622, 0, 0],
   [7163064, 0, 0, 0, 0],
   [5806554, 0, 0, 0, 0],
   [4535727, 0, 0, 0, 0],
   [2924693, 0, 0, 0, 0],
   [0, 0, 0, 0, 0]]

def trial10 : List (List ℕ) :=
  [[0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [8478352, 0, 0, 0, 0],
   [14008838, 0, 0, 0, 0],
   [13763355, 0, 0, 0, 0],
   [12968427, 528, 0, 0, 0],
   [11794940, 0, 0, 0, 0],
   [10390154, 0, 0, 0, 0],
   [8872796, 0, 12, 0, 0],
   [7337694, 0, 0, 0, 0],
   [5857871, 0, 0, 0, 0],
   [4484977, 0, 6, 0, 0],
   [2041999, 0, 51, 0, 0],
   [0, 0, 0, 0, 0]]

def trial11 : List (List ℕ) :=
  [[0, 0, 0, 15519264, 0],
   [0, 0, 0, 15546315, 0],
   [0, 0, 0, 13527985, 0],
   [0, 0, 0, 11939761, 0],
   [0, 0, 0, 9626242, 0],
   [0, 0, 0, 7964222, 0],
   [0, 0, 0, 6239621, 0],
   [0, 0, 0, 2315056, 0],
   [0, 6626215, 0, 0, 0],
   [0, 5100728, 0, 0, 0],
   [0, 750298, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 206157, 0, 0],
   [0, 0, 903593, 0, 0],
   [0, 0, 903656, 0, 0],
   [0, 0, 0, 0, 238525],
   [0, 0, 0, 0, 479223],
   [0, 0, 0, 0, 461471],
   [0, 0, 0, 0, 427923],
   [0, 0, 0, 0, 384957],
   [0, 0, 0, 0, 335417],
   [0, 0, 0, 0, 282766],
   [0, 0, 0, 0, 220606]]

def trial13 : List (List ℕ) :=
  [[0, 0, 0, 15178423, 0],
   [0, 0, 0, 17542532, 0],
   [0, 0, 0, 15427675, 0],
   [0, 0, 0, 13167600, 0],
   [0, 0, 0, 10963084, 0],
   [0, 0, 0, 8649140, 0],
   [0, 0, 0, 6657409, 0],
   [0, 0, 0, 4515921, 0],
   [0, 2323356, 0, 0, 0],
   [0, 1905710, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 330917, 0, 0],
   [0, 0, 301153, 0, 0],
   [0, 0, 0, 0, 434409],
   [0, 0, 0, 0, 478722],
   [0, 0, 0, 0, 466827],
   [0, 0, 0, 0, 436970],
   [0, 0, 0, 0, 395230],
   [0, 0, 0, 0, 345252],
   [0, 0, 0, 0, 290759],
   [0, 0, 0, 0, 188911]]

def ceilingTrials : List (List (List ℕ)) := [trial4, trial6, trial10, trial11, trial13]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem bernstein_0 : checkBernstein (0) (1/2) (shellDeficit trial11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem bernstein_1 : checkBernstein (1/2) (5/8) (shellDeficit trial11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem bernstein_2 : checkBernstein (5/8) (11/16) (shellDeficit trial11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem bernstein_3 : checkBernstein (11/16) (23/32) (shellDeficit trial11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem bernstein_4 : checkBernstein (23/32) (47/64) (shellDeficit trial11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem bernstein_5 : checkBernstein (47/64) (95/128) (shellDeficit trial11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem bernstein_6 : checkBernstein (95/128) (381/512) (shellDeficit trial11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem bernstein_7 : checkBernstein (381/512) (763/1024) (shellDeficit trial13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem bernstein_8 : checkBernstein (763/1024) (1527/2048) (shellDeficit trial13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem bernstein_9 : checkBernstein (1527/2048) (191/256) (shellDeficit trial10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem bernstein_10 : checkBernstein (191/256) (3/4) (shellDeficit trial6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem bernstein_11 : checkBernstein (3/4) (1) (shellDeficit trial4) = true := by
  decide +kernel

theorem bernstein_deficit_cover (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    ∃ rows ∈ ceilingTrials, 0 ≤ horner z (shellDeficit rows) := by
  by_cases h0 : z ≤ 1/2
  · exact ⟨trial11, by simp [ceilingTrials], bernstein_sound _ _ _ bernstein_0 z (by norm_num at *; linarith) (by norm_num; exact h0)⟩
  by_cases h1 : z ≤ 5/8
  · exact ⟨trial11, by simp [ceilingTrials], bernstein_sound _ _ _ bernstein_1 z (by norm_num at *; linarith) (by norm_num; exact h1)⟩
  by_cases h2 : z ≤ 11/16
  · exact ⟨trial11, by simp [ceilingTrials], bernstein_sound _ _ _ bernstein_2 z (by norm_num at *; linarith) (by norm_num; exact h2)⟩
  by_cases h3 : z ≤ 23/32
  · exact ⟨trial11, by simp [ceilingTrials], bernstein_sound _ _ _ bernstein_3 z (by norm_num at *; linarith) (by norm_num; exact h3)⟩
  by_cases h4 : z ≤ 47/64
  · exact ⟨trial11, by simp [ceilingTrials], bernstein_sound _ _ _ bernstein_4 z (by norm_num at *; linarith) (by norm_num; exact h4)⟩
  by_cases h5 : z ≤ 95/128
  · exact ⟨trial11, by simp [ceilingTrials], bernstein_sound _ _ _ bernstein_5 z (by norm_num at *; linarith) (by norm_num; exact h5)⟩
  by_cases h6 : z ≤ 381/512
  · exact ⟨trial11, by simp [ceilingTrials], bernstein_sound _ _ _ bernstein_6 z (by norm_num at *; linarith) (by norm_num; exact h6)⟩
  by_cases h7 : z ≤ 763/1024
  · exact ⟨trial13, by simp [ceilingTrials], bernstein_sound _ _ _ bernstein_7 z (by norm_num at *; linarith) (by norm_num; exact h7)⟩
  by_cases h8 : z ≤ 1527/2048
  · exact ⟨trial13, by simp [ceilingTrials], bernstein_sound _ _ _ bernstein_8 z (by norm_num at *; linarith) (by norm_num; exact h8)⟩
  by_cases h9 : z ≤ 191/256
  · exact ⟨trial10, by simp [ceilingTrials], bernstein_sound _ _ _ bernstein_9 z (by norm_num at *; linarith) (by norm_num; exact h9)⟩
  by_cases h10 : z ≤ 3/4
  · exact ⟨trial6, by simp [ceilingTrials], bernstein_sound _ _ _ bernstein_10 z (by norm_num at *; linarith) (by norm_num; exact h10)⟩
  exact ⟨trial4, by simp [ceilingTrials], bernstein_sound _ _ _ bernstein_11 z (by norm_num at *; linarith) (by simpa using hz')⟩

private theorem horner_difference (p : List (ℚ × ℚ)) (z : ℝ) :
    horner z (p.map (fun v => (4769/5000)*v.2-v.1)) =
      (4769/5000:ℝ)*horner z (p.map Prod.snd) - horner z (p.map Prod.fst) := by
  induction p with
  | nil => simp [horner]
  | cons v vs ih => simp [horner,ih]; ring

private theorem horner_pos {z : ℝ} (hz : 0 < z) (p : List ℚ)
    (hp : p.all (fun a => decide (0 ≤ a)) = true)
    (hpos : p.any (fun a => decide (0 < a)) = true) : 0 < horner z p := by
  have hn (q : List ℚ) (hq : q.all (fun a => decide (0 ≤ a)) = true) : 0 ≤ horner z q := by
    induction q with
    | nil => rfl
    | cons a q ih =>
      simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hq
      exact add_nonneg (by exact_mod_cast hq.1) (mul_nonneg hz.le (ih hq.2))
  induction p with
  | nil => simp at hpos
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hp
    simp only [List.any_cons,Bool.or_eq_true,decide_eq_true_eq] at hpos
    rcases hpos with ha | hs
    · exact add_pos_of_pos_of_nonneg (by exact_mod_cast ha) (mul_nonneg hz.le (hn p hp.2))
    · exact add_pos_of_nonneg_of_pos (by exact_mod_cast hp.1) (mul_pos hz (ih hp.2 hs))

def populated (rows : List (List ℕ)) : Bool :=
  let d := (shellProfile rows).map Prod.snd
  d.all (fun a => decide (0 ≤ a)) && d.any (fun a => decide (0 < a))

set_option maxRecDepth 20000 in
private theorem trials_populated : ceilingTrials.all populated = true := by decide +kernel

noncomputable def angularShellQuotient (rows : List (List ℕ)) (z : ℝ) :=
  let p := shellProfile rows
  horner z (p.map Prod.fst) / horner z (p.map Prod.snd)

theorem angular_shell_ceiling (s : ℝ) (hs : 1 ≤ s) :
    ∃ rows ∈ ceilingTrials, angularShellQuotient rows ((27/25:ℝ)^(1-s)) ≤ 4769/5000 := by
  let z := (27/25:ℝ)^(1-s)
  have hz : 0 < z := Real.rpow_pos_of_pos (by norm_num) _
  have hz1 : z ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (sub_nonpos.mpr hs)
  obtain ⟨rows,hr,h⟩ := bernstein_deficit_cover z hz.le hz1
  have hp := List.all_eq_true.mp trials_populated rows hr
  change (_ && _) = true at hp
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hp
  refine ⟨rows,hr,(div_le_iff₀ (horner_pos hz _ ha hb)).mpr ?_⟩
  unfold shellDeficit at h
  rw [horner_difference] at h
  linarith only [h]

end AtomicIonization.Universal
