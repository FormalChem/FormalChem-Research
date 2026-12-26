module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Exclusions

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Five
noncomputable section
set_option maxHeartbeats 1500000

def loss (q : ℝ) := ljPair q + 1

theorem loss_nonneg (q : ℝ) : 0 ≤ loss q := by
  unfold loss
  linarith [ljPair_ge_neg_one q]

theorem affine {q : ℝ} (h : q ≤ 9/5) : q ≤ 1045/1000 + 115/100*loss q := by
  rcases le_or_gt q 1 with l|l
  · linarith [loss_nonneg q]
  rcases h.eq_or_lt with rfl|lt
  · norm_num [loss,ljPair]
  have p : 0 < q := by linarith
  unfold loss ljPair
  field_simp
  by_cases b : q ≤ 6/5
  · have a := sub_nonneg.mpr l.le
    have c := sub_nonneg.mpr b
    generalize hx : q-1 = x at a
    generalize hy : 6/5-q = y at c
    have e : q = (6*x+5*y) / (5*(x+y)) := by
      rw [← hx,← hy]
      field_simp
      ring
    rw [e]
    have t : 0 < x+y := by linarith
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity
  · have a : 0 < q-6/5 := by linarith
    have c := sub_pos.mpr lt
    generalize hx : q-6/5 = x at a
    generalize hy : 9/5-q = y at c
    have e : q = (9*x+6*y) / (5*(x+y)) := by
      rw [← hx,← hy]
      field_simp
      ring
    rw [e]
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity

def band (q : ℝ) := (85:ℝ)/100 ≤ q ∧ q ≤ 135/100

theorem short {q : ℝ} (hp : 0 < q) (h : loss q ≤ 34/100) :
    band q ∧ (q-1)^2 ≤ 36/100 * loss q := by
  have e : ljPair q ≤ -66/100 := by unfold loss at h; linarith
  have lo : 85/100 ≤ q := by
    by_contra! t
    have r := ljPair_strictAntiOn (show q ∈ Set.Ioc (0:ℝ) 1 from ⟨hp,by linarith⟩)
      (show (85/100:ℝ) ∈ Set.Ioc 0 1 by norm_num) t
    linarith [show (-66:ℝ)/100 < ljPair (85/100) by norm_num [ljPair]]
  have hi : q ≤ 135/100 := by
    by_contra! t
    have r := ljPair_strictMonoOn (show (1:ℝ) ≤ 135/100 by norm_num) (show 1 ≤ q by linarith) t
    linarith [show (-66:ℝ)/100 < ljPair (135/100) by norm_num [ljPair]]
  refine ⟨⟨lo,hi⟩,?_⟩
  have m : 5/3 ≤ (q^2+q+1)/q^3 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hi (sq_nonneg q),
      mul_le_mul_of_nonneg_right hi hp.le]
  have u : loss q = ((q^2+q+1)/q^3)^2*(q-1)^2 := by
    unfold loss ljPair
    field_simp
    ring
  rw [u]
  linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) m 2) (sq_nonneg (q-1))]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Reflection_height {q a b h : ℝ} (sq : band q) (sa : band a) (sb : band b)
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

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Reflection_reflection {q a b c d h k D R : ℝ}
    (sq : band q) (sa : band a) (sb : band b) (sc : band c) (sd : band d)
    (eh : 4*h^2 = 2*q*(a+b)-q^2-(a-b)^2)
    (ek : 4*k^2 = 2*q*(c+d)-q^2-(c-d)^2)
    (long : 268/100 ≤ D) (ed : 4*q*D = ((a-b)-(c-d))^2+4*(h-k)^2)
    (er : 4*q*R = ((a-b)+(c-d))^2+4*(h+k)^2) :
    R ≤ 8/5*((a-1)^2+(b-1)^2+(c-1)^2+(d-1)^2) := by
  obtain ⟨hl,hu⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Reflection_height sq sa sb eh
  obtain ⟨kl,ku⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Reflection_height sq sc sd ek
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
  linarith [sq_nonneg (a+d-2),sq_nonneg (b+c-2)]

def _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Reflection_det (X : Config 2 5) (i j : Fin 5) :=
  (X i 0-X 4 0)*(X j 1-X 4 1)-(X i 1-X 4 1)*(X j 0-X 4 0)

def defect (X : Config 2 5) (i j k : Fin 5) :=
  (X i 0+X k 0-X j 0-X 4 0)^2+(X i 1+X k 1-X j 1-X 4 1)^2

theorem reflect_bound (X : Config 2 5) (i j k : Fin 5)
    (sq : band (sqDist X j 4)) (sa : band (sqDist X i 4)) (sb : band (sqDist X i j))
    (sc : band (sqDist X k 4)) (sd : band (sqDist X j k)) (l : 268/100 ≤ sqDist X i k) :
    defect X i j k ≤ 8/5*((sqDist X i 4-1)^2+(sqDist X i j-1)^2+
      (sqDist X k 4-1)^2+(sqDist X j k-1)^2) := by
  apply _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Reflection_reflection (h := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Reflection_det X j i) (k := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Reflection_det X j k) sq sa sb sc sd _ _ l <;>
    simp only [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Reflection_det,defect,sqDist,Fin.sum_univ_two] <;> ring

end
end MorseAnd2DLJ.Five
