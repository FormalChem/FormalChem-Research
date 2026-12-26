module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Scalar

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Seven
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 16384

open Five (band)

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Geometry_height {q a b h : ℝ} (sq : band q) (sa : band a) (sb : band b)
    (e : 4*h^2 = 2*q*(a+b)-q^2-(a-b)^2) : 45/100 ≤ h^2 ∧ h^2 ≤ q*135/100 := by
  obtain ⟨l,r⟩ := sq
  obtain ⟨x,y⟩ := sa
  obtain ⟨z,w⟩ := sb
  have p : 0 ≤ q := by linarith
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r),
      mul_nonneg p (show 0 ≤ a+b-17/10 by linarith),
      sq_le_sq' (show -(1/2) ≤ a-b by linarith) (show a-b ≤ 1/2 by linarith)]
  · linarith [mul_nonneg p (sub_nonneg.mpr y),sq_nonneg (q+a-b)]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Geometry_reflection {q a b c d h k D R : ℝ}
    (sq : band q) (sa : band a) (sb : band b) (sc : band c) (sd : band d)
    (eh : 4*h^2 = 2*q*(a+b)-q^2-(a-b)^2)
    (ek : 4*k^2 = 2*q*(c+d)-q^2-(c-d)^2)
    (long : 268/100 ≤ D) (ed : 4*q*D = ((a-b)-(c-d))^2+4*(h-k)^2)
    (er : 4*q*R = ((a-b)+(c-d))^2+4*(h+k)^2) :
    R ≤ 8/5*((a-radiusSq)^2+(b-radiusSq)^2+(c-radiusSq)^2+(d-radiusSq)^2) := by
  obtain ⟨hl,hu⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Geometry_height sq sa sb eh
  obtain ⟨kl,ku⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Geometry_height sq sc sd ek
  obtain ⟨l,r⟩ := sq
  have p : 0 < q := by linarith
  let s := (a-b)+(c-d)
  let t := (a-b)-(c-d)
  let w := (a+b)-(c+d)
  have tt : t^2 ≤ 1 := by
    convert sq_le_sq' (show -(1:ℝ) ≤ t by unfold t; linarith [sa.1,sb.2,sc.2,sd.1])
      (show t ≤ 1 by unfold t; linarith [sa.2,sb.1,sc.1,sd.2]) using 1
    norm_num
  have gap : 18/10 ≤ (h-k)^2 := by
    unfold t at tt
    linarith [mul_le_mul_of_nonneg_left long p.le]
  have id : 4*((h+k)*(h-k)) = 2*q*w-s*t := by
    unfold w s t
    linarith only [eh,ek]
  have bnd : 18/10*(h+k)^2 ≤ q^2/2*w^2 + s^2/8 := by
    have m := congrArg (fun u : ℝ => u^2) id
    linarith only [m, mul_le_mul_of_nonneg_right gap (sq_nonneg (h+k)),
      mul_le_mul_of_nonneg_left tt (sq_nonneg s),sq_nonneg (2*q*w+s*t)]
  have z : 4*q*R ≤ 4*q*(2/5*(w^2+s^2)) := by
    change 4*q*R = s^2+_ at er
    linarith only [er,bnd,sq_nonneg s,mul_le_mul_of_nonneg_right l (sq_nonneg s),
      mul_le_mul_of_nonneg_right r (mul_nonneg p.le (sq_nonneg w)),
      mul_nonneg p.le (sq_nonneg w)]
  refine (le_of_mul_le_mul_left z (by positivity)).trans ?_
  unfold w s
  linarith [sq_nonneg (a+d-2*radiusSq),sq_nonneg (b+c-2*radiusSq)]

def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Geometry_det (X : Config 2 7) (i j : Fin 7) :=
  (X i 0-X 6 0)*(X j 1-X 6 1)-(X i 1-X 6 1)*(X j 0-X 6 0)

def raw (X : Config 2 7) (i j k : Fin 7) :=
  (X i 0+X k 0-X j 0-X 6 0)^2+(X i 1+X k 1-X j 1-X 6 1)^2

def flaw (X : Config 2 7) (i j k : Fin 7) :=
  unitDist X i 6+unitDist X i j+unitDist X k 6+unitDist X j k-unitDist X j 6-unitDist X i k

def opposite (X : Config 2 7) (i j : Fin 7) :=
  2*unitDist X i 6+2*unitDist X j 6-unitDist X i j

theorem flip (X : Config 2 7) (i j : Fin 7) : unitDist X j i = unitDist X i j := by
  unfold unitDist
  rw [sym X i j]

theorem reflect (X : Config 2 7) (i j k : Fin 7)
    (sq : band (sqDist X j 6)) (sa : band (sqDist X i 6)) (sb : band (sqDist X i j))
    (sc : band (sqDist X k 6)) (sd : band (sqDist X j k)) (l : 268/100 ≤ sqDist X i k) :
    0 ≤ flaw X i j k ∧
    flaw X i j k ≤ 8/5*((unitDist X i 6-1)^2+(unitDist X i j-1)^2+
      (unitDist X k 6-1)^2+(unitDist X j k-1)^2) := by
  have t : raw X i j k ≤ 8/5*((sqDist X i 6-radiusSq)^2+(sqDist X i j-radiusSq)^2+
      (sqDist X k 6-radiusSq)^2+(sqDist X j k-radiusSq)^2) := by
    apply _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Geometry_reflection (h := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Geometry_det X j i) (k := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Geometry_det X j k) sq sa sb sc sd _ _ l <;>
      simp only [_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Geometry_det,raw,sqDist,Fin.sum_univ_two] <;> ring
  have e : flaw X i j k = raw X i j k / radiusSq := by
    simp only [flaw,unitDist,raw,sqDist,Fin.sum_univ_two]
    ring
  rw [e]
  have hp := radius_pos
  have h : 0 ≤ raw X i j k := by unfold raw; positivity
  refine ⟨by positivity,?_⟩
  unfold unitDist
  field_simp
  linarith only [t,h,mul_le_mul_of_nonneg_right radius_spec.1.2 h]

theorem across (X : Config 2 7) (i j k l : Fin 7) :
    0 ≤ opposite X i l ∧ opposite X i l ≤ 2*(flaw X i j k+flaw X j k l) := by
  simp only [opposite,flaw,unitDist,sqDist,Fin.sum_univ_two]
  have hp := radius_pos
  constructor <;> field_simp
  · linarith only [sq_nonneg (X i 0+X l 0-2*X 6 0),sq_nonneg (X i 1+X l 1-2*X 6 1)]
  · linarith only [sq_nonneg (X i 0-X l 0+2*X k 0-2*X j 0),
      sq_nonneg (X i 1-X l 1+2*X k 1-2*X j 1)]

-- The first-order terms are controlled by the six planar _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Geometry_reflection errors.
theorem stress (X : Config 2 7) :
    0 ≤ grad1*(unitDist X 0 1-1) +
      grad1*(unitDist X 0 2-1) +
      grad3*(unitDist X 0 3-3) +
      grad3*(unitDist X 0 4-3) +
      grad4*(unitDist X 0 5-4) +
      grad1*(unitDist X 0 6-1) +
      grad3*(unitDist X 1 2-3) +
      grad1*(unitDist X 1 3-1) +
      grad4*(unitDist X 1 4-4) +
      grad3*(unitDist X 1 5-3) +
      grad1*(unitDist X 1 6-1) +
      grad4*(unitDist X 2 3-4) +
      grad1*(unitDist X 2 4-1) +
      grad3*(unitDist X 2 5-3) +
      grad1*(unitDist X 2 6-1) +
      grad3*(unitDist X 3 4-3) +
      grad1*(unitDist X 3 5-1) +
      grad1*(unitDist X 3 6-1) +
      grad1*(unitDist X 4 5-1) +
      grad1*(unitDist X 4 6-1) +
      grad1*(unitDist X 5 6-1) +
      1/5*(flaw X 2 0 1+flaw X 0 1 3+flaw X 1 3 5+flaw X 3 5 4+flaw X 5 4 2+flaw X 4 2 0) := by
  unfold grad1 grad3 grad4 flaw unitDist
  have positive := radius_pos
  field_simp
  simp only [sqDist,Fin.sum_univ_two]
  linarith only [sq_nonneg (264908568338067*(X 0 0)-190885756020578*(X 1 0)-190885756020578*(X 2 0)+90855096943729*(X 3 0)+90855096943729*(X 4 0)-16832284626240*(X 5 0)-48014965558129*(X 6 0)),
    sq_nonneg (33739177727376683656041842405*(X 1 0)-12369078193968094145811822241*(X 2 0)-33224328475114255583880687364*(X 3 0)+12883927446230522217972977282*(X 4 0)+20855250281146161438068865123*(X 5 0)-21884948785671017582391175205*(X 6 0)),
    sq_nonneg (21370099533408589510230020164*(X 2 0)+514849252262428072161155041*(X 3 0)-20855250281146161438068865123*(X 4 0)+20855250281146161438068865123*(X 5 0)-21884948785671017582391175205*(X 6 0)),
    sq_nonneg (1*(X 3 0)+1*(X 4 0)-1*(X 5 0)-1*(X 6 0)),
    sq_nonneg (264908568338067*(X 0 1)-190885756020578*(X 1 1)-190885756020578*(X 2 1)+90855096943729*(X 3 1)+90855096943729*(X 4 1)-16832284626240*(X 5 1)-48014965558129*(X 6 1)),
    sq_nonneg (33739177727376683656041842405*(X 1 1)-12369078193968094145811822241*(X 2 1)-33224328475114255583880687364*(X 3 1)+12883927446230522217972977282*(X 4 1)+20855250281146161438068865123*(X 5 1)-21884948785671017582391175205*(X 6 1)),
    sq_nonneg (21370099533408589510230020164*(X 2 1)+514849252262428072161155041*(X 3 1)-20855250281146161438068865123*(X 4 1)+20855250281146161438068865123*(X 5 1)-21884948785671017582391175205*(X 6 1)),
    sq_nonneg (1*(X 3 1)+1*(X 4 1)-1*(X 5 1)-1*(X 6 1))]

end
end MorseAnd2DLJ.Seven
