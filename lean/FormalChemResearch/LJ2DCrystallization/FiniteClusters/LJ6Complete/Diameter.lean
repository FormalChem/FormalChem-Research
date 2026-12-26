module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Separation

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_right (x : ℝ) (l : 283/100 ≤ x) (h : x ≤ 372/100) :
    -865/10000+53/1000*(x+(-283/100)) ≤ ljPair x := by
  rcases h.eq_or_lt with t|t
  · rw [t]; norm_num [ljPair]
  have a : 0 ≤ x-283/100 := by linarith
  have b : 0 < 372/100-x := by linarith
  generalize hu : x-283/100 = u at a
  generalize hv : 372/100-x = v at b
  have e : x = (372*u+283*v)/(100*(u+v)) := by
    rw [← hu,← hv]
    field_simp
    ring
  rw [e]
  unfold ljPair
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_left (x : ℝ) (l : 233/100 ≤ x) (h : x ≤ 283/100) :
    -865/10000+133/1000*(x-283/100) ≤ ljPair x := by
  rcases h.eq_or_lt with t|t
  · rw [t]; norm_num [ljPair]
  have a : 0 ≤ x-233/100 := by linarith
  have b : 0 < 283/100-x := by linarith
  generalize hu : x-233/100 = u at a
  generalize hv : 283/100-x = v at b
  have e : x = (283*u+233*v)/(100*(u+v)) := by
    rw [← hu,← hv]
    field_simp
    ring
  rw [e]
  unfold ljPair
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_nearA (x : ℝ) (l : 80/100 ≤ x) (h : x ≤ 101/100) :
    -1002/1000+188/1000*(x-1) ≤ ljPair x := by
  rcases h.eq_or_lt with t|t
  · rw [t]; norm_num [ljPair]
  have a : 0 ≤ x-80/100 := by linarith
  have b : 0 < 101/100-x := by linarith
  generalize hu : x-80/100 = u at a
  generalize hv : 101/100-x = v at b
  have e : x = (101*u+80*v)/(100*(u+v)) := by
    rw [← hu,← hv]
    field_simp
    ring
  rw [e]
  unfold ljPair
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_nearB (x : ℝ) (l : 101/100 ≤ x) (h : x ≤ 129/100) :
    -1002/1000+188/1000*(x-1) ≤ ljPair x := by
  rcases h.eq_or_lt with t|t
  · rw [t]; norm_num [ljPair]
  have a : 0 ≤ x-101/100 := by linarith
  have b : 0 < 129/100-x := by linarith
  generalize hu : x-101/100 = u at a
  generalize hv : 129/100-x = v at b
  have e : x = (129*u+101*v)/(100*(u+v)) := by
    rw [← hu,← hv]
    field_simp
    ring
  rw [e]
  unfold ljPair
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_near (x : ℝ) (l : 80/100 ≤ x) (h : x ≤ 129/100) :
    -1002/1000+188/1000*(x-1) ≤ ljPair x := by
  rcases le_total x (101/100) with t|t
  · exact _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_nearA x l t
  · exact _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_nearB x t h

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_flatA (x : ℝ) (l : 80/100 ≤ x) (h : x ≤ 100/100) :
    -1002/1000+53/1000*(x-1) ≤ ljPair x := by
  rcases h.eq_or_lt with t|t
  · rw [t]; norm_num [ljPair]
  have a : 0 ≤ x-80/100 := by linarith
  have b : 0 < 100/100-x := by linarith
  generalize hu : x-80/100 = u at a
  generalize hv : 100/100-x = v at b
  have e : x = (100*u+80*v)/(100*(u+v)) := by
    rw [← hu,← hv]
    field_simp
    ring
  rw [e]
  unfold ljPair
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_flatB (x : ℝ) (l : 100/100 ≤ x) (h : x ≤ 129/100) :
    -1002/1000+53/1000*(x-1) ≤ ljPair x := by
  rcases h.eq_or_lt with t|t
  · rw [t]; norm_num [ljPair]
  have a : 0 ≤ x-100/100 := by linarith
  have b : 0 < 129/100-x := by linarith
  generalize hu : x-100/100 = u at a
  generalize hv : 129/100-x = v at b
  have e : x = (129*u+100*v)/(100*(u+v)) := by
    rw [← hu,← hv]
    field_simp
    ring
  rw [e]
  unfold ljPair
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_flat (x : ℝ) (l : 80/100 ≤ x) (h : x ≤ 129/100) :
    -1002/1000+53/1000*(x-1) ≤ ljPair x := by
  rcases le_total x (100/100) with t|t
  · exact _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_flatA x l t
  · exact _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_flatB x t h

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_floorPair {q : ℝ} (hp : 0 < q) : 94/100 - (ljPair q+1)/2 ≤ q := by
  rcases le_total 1 q with h|h
  · linarith [ljPair_ge_neg_one q]
  have t : 3*(1-q) ≤ q⁻¹^3-1 := by
    field_simp
    linarith [mul_nonneg (sq_nonneg (1-q)) (show 0 ≤ 3*q^2+2*q+1 by positivity)]
  unfold ljPair
  linarith [sq_nonneg (q⁻¹^3-1-1/3)]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_edgePair {x y : ℝ} (h : 8/10 ≤ x) (k : 8/10 ≤ y)
    (s : 3595/1000 ≤ x+y) (u : 2827/1000 ≤ y+168/100*(x-1))
    (v : 2827/1000 ≤ x+168/100*(y-1)) :
    -1089/1000 + 53/1000*(min (x+y) (472/100)-383/100) ≤ ljPair x+ljPair y := by
  wlog l : x ≤ y generalizing x y
  · rw [add_comm x y,add_comm (ljPair x)]
    exact this k h (by linarith) v u (by linarith)
  have a := min_le_right (x+y) (472/100)
  have b := min_le_left (x+y) (472/100)
  by_cases t : 372/100 ≤ y
  · have p := ljPair_strictMonoOn.monotoneOn (by norm_num : (1:ℝ) ≤ 372/100)
      (show 1 ≤ y by linarith) t
    linarith only [a,p,ljPair_ge_neg_one x,show -(4:ℝ)/100 ≤ ljPair (372/100) by norm_num [ljPair]]
  by_cases m : 129/100 ≤ x
  · have p := ljPair_strictMonoOn.monotoneOn (by norm_num : (1:ℝ) ≤ 129/100)
      (show 1 ≤ x by linarith) m
    have q := ljPair_strictMonoOn.monotoneOn (by norm_num : (1:ℝ) ≤ 1797/1000)
      (show 1 ≤ y by linarith) (by linarith)
    linarith only [a,p,q,show -(104:ℝ)/100 ≤ ljPair (129/100)+ljPair (1797/1000) by norm_num [ljPair]]
  rcases le_total (283/100) y with z|z
  · linarith only [b,_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_flat x (by linarith) (by linarith),_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_right y z (by linarith)]
  · linarith only [b,u,z,_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_near x (by linarith) (by linarith),_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_left y (by linarith) z]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_clipSum (a b c d : ℝ)
    (ha : 3595/1000 ≤ a) (hb : 3595/1000 ≤ b) (hc : 3595/1000 ≤ c) (hd : 3595/1000 ≤ d)
    (hab : 798/100 ≤ a+b)
    (hac : 798/100 ≤ a+c)
    (had : 798/100 ≤ a+d)
    (hbc : 798/100 ≤ b+c)
    (hbd : 798/100 ≤ b+d)
    (hcd : 798/100 ≤ c+d)
    (habc : 1238/100 ≤ a+b+c)
    (habd : 1238/100 ≤ a+b+d)
    (hacd : 1238/100 ≤ a+c+d)
    (hbcd : 1238/100 ≤ b+c+d)
    (t : 169/10 ≤ a+b+c+d) :
    169/10 ≤ min a (472/100)+min b (472/100)+min c (472/100)+min d (472/100) := by
  simp only [min_def]
  split_ifs <;> linarith

theorem diameter (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X) :
    sqDist X 0 1 ≤ (1373/512:ℝ)^2 := by
  by_contra! l
  have v (i j : Fin 6) (ne : i ≠ j) : 8/10 ≤ sqDist X i j := by
    linarith only [(lj6_preliminary_bounds X h i j ne).1]
  let s (i : Fin 6) := sqDist X 0 i+sqDist X 1 i
  have a (i : Fin 6) : 3595/1000 ≤ s i := by
    simp only [s,sqDist,Fin.sum_univ_two] at l ⊢
    linarith [sq_nonneg (X 0 0+X 1 0-2*X i 0),sq_nonneg (X 0 1+X 1 1-2*X i 1)]
  have b (i j : Fin 6) (ne : i ≠ j) : 798/100 ≤ s i+s j := by
    have u := v i j ne
    simp only [s,sqDist,Fin.sum_univ_two] at l u ⊢
    linarith [sq_nonneg (X 0 0+X 1 0-X i 0-X j 0),sq_nonneg (X 0 1+X 1 1-X i 1-X j 1)]
  have c (i j k : Fin 6) (n : i ≠ j) (m : i ≠ k) (p : j ≠ k) : 1238/100 ≤ s i+s j+s k := by
    have u := v i j n
    have w := v i k m
    have y := v j k p
    simp only [s,sqDist,Fin.sum_univ_two] at l u w y ⊢
    linarith [sq_nonneg (3*(X 0 0+X 1 0)-2*(X i 0+X j 0+X k 0)),
      sq_nonneg (3*(X 0 1+X 1 1)-2*(X i 1+X j 1+X k 1))]
  have d (i : Fin 6) (n : 0 ≠ i) (m : 1 ≠ i) :
      -1089/1000+53/1000*(min (s i) (472/100)-383/100) ≤
        ljPair (sqDist X 0 i)+ljPair (sqDist X 1 i) := by
    apply _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_edgePair (v 0 i n) (v 1 i m) (a i)
    · simp only [sqDist,Fin.sum_univ_two] at l ⊢
      linarith [sq_nonneg (168*X 0 0+100*X 1 0-268*X i 0),sq_nonneg (168*X 0 1+100*X 1 1-268*X i 1)]
    · simp only [sqDist,Fin.sum_univ_two] at l ⊢
      linarith [sq_nonneg (100*X 0 0+168*X 1 0-268*X i 0),sq_nonneg (100*X 0 1+168*X 1 1-268*X i 1)]
  have u := ljPair_strictMonoOn (show (1:ℝ) ≤ (1373/512)^2 by norm_num)
    (show 1 ≤ sqDist X 0 1 by linarith) l
  have w : -(55:ℝ)/10000 ≤ ljPair ((1373/512)^2) := by norm_num [ljPair]
  have cost := lj6_minimum_upper X h
  norm_num [ljEnergy,U6,pairs6] at cost
  have d2 := d 2 (by decide) (by decide)
  have a2 : 3595/1000 ≤ min (s 2) (472/100) := le_min (a 2) (by norm_num)
  have d3 := d 3 (by decide) (by decide)
  have a3 : 3595/1000 ≤ min (s 3) (472/100) := le_min (a 3) (by norm_num)
  have d4 := d 4 (by decide) (by decide)
  have a4 : 3595/1000 ≤ min (s 4) (472/100) := le_min (a 4) (by norm_num)
  have d5 := d 5 (by decide) (by decide)
  have a5 : 3595/1000 ≤ min (s 5) (472/100) := le_min (a 5) (by norm_num)
  have e : 505/100 ≤ (sqDist X 2 3)+(sqDist X 2 4)+(sqDist X 2 5)+(sqDist X 3 4)+(sqDist X 3 5)+(sqDist X 4 5) := by
    linarith only [u,w,cost,d2,d3,d4,d5,a2,a3,a4,a5,
      _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_floorPair (h.1 2 3 (by decide)),_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_floorPair (h.1 2 4 (by decide)),_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_floorPair (h.1 2 5 (by decide)),_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_floorPair (h.1 3 4 (by decide)),_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_floorPair (h.1 3 5 (by decide)),_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_floorPair (h.1 4 5 (by decide))]
  have f : 169/10 ≤ s 2+s 3+s 4+s 5 := by
    simp only [s,sqDist,Fin.sum_univ_two] at l e ⊢
    linarith [sq_nonneg (2*(X 0 0+X 1 0)-X 2 0-X 3 0-X 4 0-X 5 0),
      sq_nonneg (2*(X 0 1+X 1 1)-X 2 1-X 3 1-X 4 1-X 5 1)]
  have t := _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Diameter_clipSum _ _ _ _ (a 2) (a 3) (a 4) (a 5)
    (b 2 3 (by decide)) (b 2 4 (by decide)) (b 2 5 (by decide)) (b 3 4 (by decide)) (b 3 5 (by decide)) (b 4 5 (by decide))
    (c 2 3 4 (by decide) (by decide) (by decide)) (c 2 3 5 (by decide) (by decide) (by decide)) (c 2 4 5 (by decide) (by decide) (by decide)) (c 3 4 5 (by decide) (by decide) (by decide)) f
  linarith only [t,u,w,cost,d2,d3,d4,d5,tail4 X h.1]

end
end MorseAnd2DLJ.Six

namespace MorseAnd2DLJ

theorem lj6_global_minimizer_bounds (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (i j : Fin 6) (hne : i ≠ j) :
    (2237/2500:ℝ)^2 ≤ sqDist X i j ∧ sqDist X i j ≤ (1373/512:ℝ)^2 := by
  obtain ⟨σ,ha,hb⟩ := Six.relabel i j hne
  have m : GlobalMinimizer (ljEnergy 2 6) (X ∘ σ) :=
    ⟨fun _ _ ne => h.1 _ _ (σ.injective.ne ne),fun Z hz =>
      (Six.invariant X σ ljPair (by norm_num [ljPair])).trans_le (h.2 Z hz)⟩
  have t := Six.diameter _ m
  change sqDist X (σ 0) (σ 1) ≤ _ at t
  rw [ha,hb] at t
  exact ⟨(lj6_preliminary_bounds X h i j hne).1,t⟩

end MorseAnd2DLJ
