module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Geometry
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Ranges

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Seven
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 16384

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_contact {x : ℝ} (p : 0 < x) (e : ljPair x ≤ -8765/10000) :
    Five.band x ∧ potential 1 + grad1*(x/radiusSq-1) +
      (9/2)*(x/radiusSq-1)^2 ≤ potential (x/radiusSq) := by
  obtain ⟨a,b⟩ := Replay.tight p e
  norm_num at a b
  exact ⟨⟨by linarith,by linarith⟩,support1 (div_pos p radius_pos)
    ((div_le_iff₀ radius_pos).mpr (by linarith [radius_spec.1.1]))⟩

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_distant (X : Config 2 7) (h : GlobalMinimizer (ljEnergy 2 7) X)
    (i j : Fin 7) (ne : i ≠ j) (he : edge X i j = true) :
    -1/10 ≤ ljPair (sqDist X i j) ∧ 268/100 ≤ sqDist X i j ∧ 268/100 ≤ unitDist X i j := by
  simp only [edge,decide_eq_true_eq] at he
  have b := Five.longEdge (lj7_global_minimizer_bounds X h i j ne).1 (by linarith)
  exact ⟨he,b,(le_div_iff₀ radius_pos).mpr (by linarith [radius_spec.1.2])⟩

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_cost (X : Config 2 7) (h : GlobalMinimizer (ljEnergy 2 7) X) :
    potential (unitDist X 0 1)+potential (unitDist X 0 2)+potential (unitDist X 0 3)+potential (unitDist X 0 4)+potential (unitDist X 0 5)+potential (unitDist X 0 6)+potential (unitDist X 1 2)+potential (unitDist X 1 3)+potential (unitDist X 1 4)+potential (unitDist X 1 5)+potential (unitDist X 1 6)+potential (unitDist X 2 3)+potential (unitDist X 2 4)+potential (unitDist X 2 5)+potential (unitDist X 2 6)+potential (unitDist X 3 4)+potential (unitDist X 3 5)+potential (unitDist X 3 6)+potential (unitDist X 4 5)+potential (unitDist X 4 6)+potential (unitDist X 5 6) ≤
    12*potential 1+6*potential 3+3*potential 4 := by
  have t := h.2 hexagon hexagon_free
  rw [hexagon_energy] at t
  norm_num [ljEnergy,pairs7] at t
  rw [at_multiple 1,at_multiple 3,at_multiple 4,one_mul]
  simp only [unitDist,potential_eq]
  linarith only [t]

/-- In the candidate graph the exact ground energy forces all twelve
contacts to have the equilibrium length. Reflection then fixes every chord. -/
theorem candidate_distances (X : Config 2 7) (h : GlobalMinimizer (ljEnergy 2 7) X)
    (hm : mask X = 43868) : distanceError X hexagon = 0 := by
  obtain ⟨_,_,e03,e04,e05,_,e12,_,e14,e15,_,e23,_,e25,_,e34,_,_,_,_,_⟩ := readMask X hm
  have w03 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_distant X h 0 3 (by decide) (e03.symm.trans (by decide))
  have w04 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_distant X h 0 4 (by decide) (e04.symm.trans (by decide))
  have w05 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_distant X h 0 5 (by decide) (e05.symm.trans (by decide))
  have w12 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_distant X h 1 2 (by decide) (e12.symm.trans (by decide))
  have w14 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_distant X h 1 4 (by decide) (e14.symm.trans (by decide))
  have w15 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_distant X h 1 5 (by decide) (e15.symm.trans (by decide))
  have w23 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_distant X h 2 3 (by decide) (e23.symm.trans (by decide))
  have w25 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_distant X h 2 5 (by decide) (e25.symm.trans (by decide))
  have w34 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_distant X h 3 4 (by decide) (e34.symm.trans (by decide))
  have b01 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_contact (h.1 0 1 (by decide))
    (by linarith only [star0 X h,ljPair_ge_neg_one (sqDist X 0 2),w03.1,w04.1,w05.1,ljPair_ge_neg_one (sqDist X 0 6)])
  have s01 : potential 1 + grad1*(unitDist X 0 1-1) +
      (9/2)*(unitDist X 0 1-1)^2 ≤ potential (unitDist X 0 1) := b01.2
  have b02 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_contact (h.1 0 2 (by decide))
    (by linarith only [star0 X h,ljPair_ge_neg_one (sqDist X 0 1),w03.1,w04.1,w05.1,ljPair_ge_neg_one (sqDist X 0 6)])
  have s02 : potential 1 + grad1*(unitDist X 0 2-1) +
      (9/2)*(unitDist X 0 2-1)^2 ≤ potential (unitDist X 0 2) := b02.2
  have b06 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_contact (h.1 0 6 (by decide))
    (by linarith only [star0 X h,ljPair_ge_neg_one (sqDist X 0 1),ljPair_ge_neg_one (sqDist X 0 2),w03.1,w04.1,w05.1])
  have s06 : potential 1 + grad1*(unitDist X 0 6-1) +
      (9/2)*(unitDist X 0 6-1)^2 ≤ potential (unitDist X 0 6) := b06.2
  have b13 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_contact (h.1 1 3 (by decide))
    (by linarith only [star1 X h,ljPair_ge_neg_one (sqDist X 0 1),w12.1,w14.1,w15.1,ljPair_ge_neg_one (sqDist X 1 6)])
  have s13 : potential 1 + grad1*(unitDist X 1 3-1) +
      (9/2)*(unitDist X 1 3-1)^2 ≤ potential (unitDist X 1 3) := b13.2
  have b16 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_contact (h.1 1 6 (by decide))
    (by linarith only [star1 X h,ljPair_ge_neg_one (sqDist X 0 1),w12.1,ljPair_ge_neg_one (sqDist X 1 3),w14.1,w15.1])
  have s16 : potential 1 + grad1*(unitDist X 1 6-1) +
      (9/2)*(unitDist X 1 6-1)^2 ≤ potential (unitDist X 1 6) := b16.2
  have b24 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_contact (h.1 2 4 (by decide))
    (by linarith only [star2 X h,ljPair_ge_neg_one (sqDist X 0 2),w12.1,w23.1,w25.1,ljPair_ge_neg_one (sqDist X 2 6)])
  have s24 : potential 1 + grad1*(unitDist X 2 4-1) +
      (9/2)*(unitDist X 2 4-1)^2 ≤ potential (unitDist X 2 4) := b24.2
  have b26 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_contact (h.1 2 6 (by decide))
    (by linarith only [star2 X h,ljPair_ge_neg_one (sqDist X 0 2),w12.1,w23.1,ljPair_ge_neg_one (sqDist X 2 4),w25.1])
  have s26 : potential 1 + grad1*(unitDist X 2 6-1) +
      (9/2)*(unitDist X 2 6-1)^2 ≤ potential (unitDist X 2 6) := b26.2
  have b35 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_contact (h.1 3 5 (by decide))
    (by linarith only [star3 X h,w03.1,ljPair_ge_neg_one (sqDist X 1 3),w23.1,w34.1,ljPair_ge_neg_one (sqDist X 3 6)])
  have s35 : potential 1 + grad1*(unitDist X 3 5-1) +
      (9/2)*(unitDist X 3 5-1)^2 ≤ potential (unitDist X 3 5) := b35.2
  have b36 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_contact (h.1 3 6 (by decide))
    (by linarith only [star3 X h,w03.1,ljPair_ge_neg_one (sqDist X 1 3),w23.1,w34.1,ljPair_ge_neg_one (sqDist X 3 5)])
  have s36 : potential 1 + grad1*(unitDist X 3 6-1) +
      (9/2)*(unitDist X 3 6-1)^2 ≤ potential (unitDist X 3 6) := b36.2
  have b45 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_contact (h.1 4 5 (by decide))
    (by linarith only [star4 X h,w04.1,w14.1,ljPair_ge_neg_one (sqDist X 2 4),w34.1,ljPair_ge_neg_one (sqDist X 4 6)])
  have s45 : potential 1 + grad1*(unitDist X 4 5-1) +
      (9/2)*(unitDist X 4 5-1)^2 ≤ potential (unitDist X 4 5) := b45.2
  have b46 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_contact (h.1 4 6 (by decide))
    (by linarith only [star4 X h,w04.1,w14.1,ljPair_ge_neg_one (sqDist X 2 4),w34.1,ljPair_ge_neg_one (sqDist X 4 5)])
  have s46 : potential 1 + grad1*(unitDist X 4 6-1) +
      (9/2)*(unitDist X 4 6-1)^2 ≤ potential (unitDist X 4 6) := b46.2
  have b56 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_contact (h.1 5 6 (by decide))
    (by linarith only [star5 X h,w05.1,w15.1,w25.1,ljPair_ge_neg_one (sqDist X 3 5),ljPair_ge_neg_one (sqDist X 4 5)])
  have s56 : potential 1 + grad1*(unitDist X 5 6-1) +
      (9/2)*(unitDist X 5 6-1)^2 ≤ potential (unitDist X 5 6) := b56.2
  have r0 := reflect X 2 0 1 b06.1 b26.1 (by rw [sym X 0 2]; exact b02.1) b16.1 b01.1 (by rw [sym X 1 2]; exact w12.2.1)
  rw [flip X 0 2] at r0
  have p0 := projected3 (a := unitDist X 2 6) (b := unitDist X 0 2)
    (c := unitDist X 1 6) (d := unitDist X 0 1) (e := unitDist X 0 6)
    w12.2.2 r0.1 (by unfold flaw; rw [flip X 0 2,flip X 1 2]; ring)
  have r1 := reflect X 0 1 3 b16.1 b06.1 b01.1 b36.1 b13.1 w03.2.1
  have p1 := projected3 (a := unitDist X 0 6) (b := unitDist X 0 1)
    (c := unitDist X 3 6) (d := unitDist X 1 3) (e := unitDist X 1 6)
    w03.2.2 r1.1 (by unfold flaw; ring)
  have r2 := reflect X 1 3 5 b36.1 b16.1 b13.1 b56.1 b35.1 w15.2.1
  have p2 := projected3 (a := unitDist X 1 6) (b := unitDist X 1 3)
    (c := unitDist X 5 6) (d := unitDist X 3 5) (e := unitDist X 3 6)
    w15.2.2 r2.1 (by unfold flaw; ring)
  have r3 := reflect X 3 5 4 b56.1 b36.1 b35.1 b46.1 (by rw [sym X 4 5]; exact b45.1) w34.2.1
  rw [flip X 4 5] at r3
  have p3 := projected3 (a := unitDist X 3 6) (b := unitDist X 3 5)
    (c := unitDist X 4 6) (d := unitDist X 4 5) (e := unitDist X 5 6)
    w34.2.2 r3.1 (by unfold flaw; rw [flip X 4 5]; ring)
  have r4 := reflect X 5 4 2 b46.1 b56.1 (by rw [sym X 4 5]; exact b45.1) b26.1 (by rw [sym X 2 4]; exact b24.1) (by rw [sym X 2 5]; exact w25.2.1)
  rw [flip X 2 4,flip X 4 5] at r4
  have p4 := projected3 (a := unitDist X 5 6) (b := unitDist X 4 5)
    (c := unitDist X 2 6) (d := unitDist X 2 4) (e := unitDist X 4 6)
    w25.2.2 r4.1 (by unfold flaw; rw [flip X 2 4,flip X 2 5,flip X 4 5]; ring)
  have r5 := reflect X 4 2 0 b26.1 b46.1 (by rw [sym X 2 4]; exact b24.1) b06.1 (by rw [sym X 0 2]; exact b02.1) (by rw [sym X 0 4]; exact w04.2.1)
  rw [flip X 0 2,flip X 2 4] at r5
  have p5 := projected3 (a := unitDist X 4 6) (b := unitDist X 2 4)
    (c := unitDist X 0 6) (d := unitDist X 0 2) (e := unitDist X 2 6)
    w04.2.2 r5.1 (by unfold flaw; rw [flip X 0 2,flip X 0 4,flip X 2 4]; ring)
  have o0 := across X 0 1 3 5
  have q0 := projected4 (a := unitDist X 0 6) (b := unitDist X 5 6)
    w05.2.2 o0.1 (by unfold opposite; ring)
  have o2 := across X 3 5 4 2
  have q2 := projected4 (a := unitDist X 3 6) (b := unitDist X 2 6)
    w23.2.2 o2.1 (by unfold opposite; rw [flip X 2 3]; ring)
  have o4 := across X 4 2 0 1
  have q4 := projected4 (a := unitDist X 4 6) (b := unitDist X 1 6)
    w14.2.2 o4.1 (by unfold opposite; rw [flip X 1 4]; ring)
  have gap : 361/250*((unitDist X 0 6-1)^2+(unitDist X 1 6-1)^2+(unitDist X 2 6-1)^2+(unitDist X 3 6-1)^2+(unitDist X 4 6-1)^2+(unitDist X 5 6-1)^2) +
      541/250*((unitDist X 0 1-1)^2+(unitDist X 0 2-1)^2+(unitDist X 1 3-1)^2+(unitDist X 2 4-1)^2+(unitDist X 3 5-1)^2+(unitDist X 4 5-1)^2) ≤ 0 := by
    linear_combination
      _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Candidate_cost X h + stress X + s01+s02+s06+s13+s16+s24+s26+s35+s36+s45+s46+s56 +
      p0+p1+p2+p3+p4+p5 + q0 + q2 + q4 +
      11/100*(o0.2 + o2.2 + o4.2) +
      48/100*(r0.2+r1.2+r2.2+r3.2+r4.2+r5.2)
  have a01 : unitDist X 0 1 = 1 := by
    have z : (unitDist X 0 1-1)^2 ≤ 0 := by
      linarith only [gap,sq_nonneg (unitDist X 0 2-1),sq_nonneg (unitDist X 0 6-1),sq_nonneg (unitDist X 1 3-1),sq_nonneg (unitDist X 1 6-1),sq_nonneg (unitDist X 2 4-1),sq_nonneg (unitDist X 2 6-1),sq_nonneg (unitDist X 3 5-1),sq_nonneg (unitDist X 3 6-1),sq_nonneg (unitDist X 4 5-1),sq_nonneg (unitDist X 4 6-1),sq_nonneg (unitDist X 5 6-1)]
    nlinarith only [z]
  have a02 : unitDist X 0 2 = 1 := by
    have z : (unitDist X 0 2-1)^2 ≤ 0 := by
      linarith only [gap,sq_nonneg (unitDist X 0 1-1),sq_nonneg (unitDist X 0 6-1),sq_nonneg (unitDist X 1 3-1),sq_nonneg (unitDist X 1 6-1),sq_nonneg (unitDist X 2 4-1),sq_nonneg (unitDist X 2 6-1),sq_nonneg (unitDist X 3 5-1),sq_nonneg (unitDist X 3 6-1),sq_nonneg (unitDist X 4 5-1),sq_nonneg (unitDist X 4 6-1),sq_nonneg (unitDist X 5 6-1)]
    nlinarith only [z]
  have a06 : unitDist X 0 6 = 1 := by
    have z : (unitDist X 0 6-1)^2 ≤ 0 := by
      linarith only [gap,sq_nonneg (unitDist X 0 1-1),sq_nonneg (unitDist X 0 2-1),sq_nonneg (unitDist X 1 3-1),sq_nonneg (unitDist X 1 6-1),sq_nonneg (unitDist X 2 4-1),sq_nonneg (unitDist X 2 6-1),sq_nonneg (unitDist X 3 5-1),sq_nonneg (unitDist X 3 6-1),sq_nonneg (unitDist X 4 5-1),sq_nonneg (unitDist X 4 6-1),sq_nonneg (unitDist X 5 6-1)]
    nlinarith only [z]
  have a13 : unitDist X 1 3 = 1 := by
    have z : (unitDist X 1 3-1)^2 ≤ 0 := by
      linarith only [gap,sq_nonneg (unitDist X 0 1-1),sq_nonneg (unitDist X 0 2-1),sq_nonneg (unitDist X 0 6-1),sq_nonneg (unitDist X 1 6-1),sq_nonneg (unitDist X 2 4-1),sq_nonneg (unitDist X 2 6-1),sq_nonneg (unitDist X 3 5-1),sq_nonneg (unitDist X 3 6-1),sq_nonneg (unitDist X 4 5-1),sq_nonneg (unitDist X 4 6-1),sq_nonneg (unitDist X 5 6-1)]
    nlinarith only [z]
  have a16 : unitDist X 1 6 = 1 := by
    have z : (unitDist X 1 6-1)^2 ≤ 0 := by
      linarith only [gap,sq_nonneg (unitDist X 0 1-1),sq_nonneg (unitDist X 0 2-1),sq_nonneg (unitDist X 0 6-1),sq_nonneg (unitDist X 1 3-1),sq_nonneg (unitDist X 2 4-1),sq_nonneg (unitDist X 2 6-1),sq_nonneg (unitDist X 3 5-1),sq_nonneg (unitDist X 3 6-1),sq_nonneg (unitDist X 4 5-1),sq_nonneg (unitDist X 4 6-1),sq_nonneg (unitDist X 5 6-1)]
    nlinarith only [z]
  have a24 : unitDist X 2 4 = 1 := by
    have z : (unitDist X 2 4-1)^2 ≤ 0 := by
      linarith only [gap,sq_nonneg (unitDist X 0 1-1),sq_nonneg (unitDist X 0 2-1),sq_nonneg (unitDist X 0 6-1),sq_nonneg (unitDist X 1 3-1),sq_nonneg (unitDist X 1 6-1),sq_nonneg (unitDist X 2 6-1),sq_nonneg (unitDist X 3 5-1),sq_nonneg (unitDist X 3 6-1),sq_nonneg (unitDist X 4 5-1),sq_nonneg (unitDist X 4 6-1),sq_nonneg (unitDist X 5 6-1)]
    nlinarith only [z]
  have a26 : unitDist X 2 6 = 1 := by
    have z : (unitDist X 2 6-1)^2 ≤ 0 := by
      linarith only [gap,sq_nonneg (unitDist X 0 1-1),sq_nonneg (unitDist X 0 2-1),sq_nonneg (unitDist X 0 6-1),sq_nonneg (unitDist X 1 3-1),sq_nonneg (unitDist X 1 6-1),sq_nonneg (unitDist X 2 4-1),sq_nonneg (unitDist X 3 5-1),sq_nonneg (unitDist X 3 6-1),sq_nonneg (unitDist X 4 5-1),sq_nonneg (unitDist X 4 6-1),sq_nonneg (unitDist X 5 6-1)]
    nlinarith only [z]
  have a35 : unitDist X 3 5 = 1 := by
    have z : (unitDist X 3 5-1)^2 ≤ 0 := by
      linarith only [gap,sq_nonneg (unitDist X 0 1-1),sq_nonneg (unitDist X 0 2-1),sq_nonneg (unitDist X 0 6-1),sq_nonneg (unitDist X 1 3-1),sq_nonneg (unitDist X 1 6-1),sq_nonneg (unitDist X 2 4-1),sq_nonneg (unitDist X 2 6-1),sq_nonneg (unitDist X 3 6-1),sq_nonneg (unitDist X 4 5-1),sq_nonneg (unitDist X 4 6-1),sq_nonneg (unitDist X 5 6-1)]
    nlinarith only [z]
  have a36 : unitDist X 3 6 = 1 := by
    have z : (unitDist X 3 6-1)^2 ≤ 0 := by
      linarith only [gap,sq_nonneg (unitDist X 0 1-1),sq_nonneg (unitDist X 0 2-1),sq_nonneg (unitDist X 0 6-1),sq_nonneg (unitDist X 1 3-1),sq_nonneg (unitDist X 1 6-1),sq_nonneg (unitDist X 2 4-1),sq_nonneg (unitDist X 2 6-1),sq_nonneg (unitDist X 3 5-1),sq_nonneg (unitDist X 4 5-1),sq_nonneg (unitDist X 4 6-1),sq_nonneg (unitDist X 5 6-1)]
    nlinarith only [z]
  have a45 : unitDist X 4 5 = 1 := by
    have z : (unitDist X 4 5-1)^2 ≤ 0 := by
      linarith only [gap,sq_nonneg (unitDist X 0 1-1),sq_nonneg (unitDist X 0 2-1),sq_nonneg (unitDist X 0 6-1),sq_nonneg (unitDist X 1 3-1),sq_nonneg (unitDist X 1 6-1),sq_nonneg (unitDist X 2 4-1),sq_nonneg (unitDist X 2 6-1),sq_nonneg (unitDist X 3 5-1),sq_nonneg (unitDist X 3 6-1),sq_nonneg (unitDist X 4 6-1),sq_nonneg (unitDist X 5 6-1)]
    nlinarith only [z]
  have a46 : unitDist X 4 6 = 1 := by
    have z : (unitDist X 4 6-1)^2 ≤ 0 := by
      linarith only [gap,sq_nonneg (unitDist X 0 1-1),sq_nonneg (unitDist X 0 2-1),sq_nonneg (unitDist X 0 6-1),sq_nonneg (unitDist X 1 3-1),sq_nonneg (unitDist X 1 6-1),sq_nonneg (unitDist X 2 4-1),sq_nonneg (unitDist X 2 6-1),sq_nonneg (unitDist X 3 5-1),sq_nonneg (unitDist X 3 6-1),sq_nonneg (unitDist X 4 5-1),sq_nonneg (unitDist X 5 6-1)]
    nlinarith only [z]
  have a56 : unitDist X 5 6 = 1 := by
    have z : (unitDist X 5 6-1)^2 ≤ 0 := by
      linarith only [gap,sq_nonneg (unitDist X 0 1-1),sq_nonneg (unitDist X 0 2-1),sq_nonneg (unitDist X 0 6-1),sq_nonneg (unitDist X 1 3-1),sq_nonneg (unitDist X 1 6-1),sq_nonneg (unitDist X 2 4-1),sq_nonneg (unitDist X 2 6-1),sq_nonneg (unitDist X 3 5-1),sq_nonneg (unitDist X 3 6-1),sq_nonneg (unitDist X 4 5-1),sq_nonneg (unitDist X 4 6-1)]
    nlinarith only [z]
  have f0 : flaw X 2 0 1 = 0 := by
    apply le_antisymm _ r0.1
    simpa only [a26,a02,a16,a01,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,mul_zero] using r0.2
  have f1 : flaw X 0 1 3 = 0 := by
    apply le_antisymm _ r1.1
    simpa only [a06,a01,a36,a13,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,mul_zero] using r1.2
  have f2 : flaw X 1 3 5 = 0 := by
    apply le_antisymm _ r2.1
    simpa only [a16,a13,a56,a35,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,mul_zero] using r2.2
  have f3 : flaw X 3 5 4 = 0 := by
    apply le_antisymm _ r3.1
    simpa only [a36,a35,a46,a45,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,mul_zero] using r3.2
  have f4 : flaw X 5 4 2 = 0 := by
    apply le_antisymm _ r4.1
    simpa only [a56,a45,a26,a24,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,mul_zero] using r4.2
  have f5 : flaw X 4 2 0 = 0 := by
    apply le_antisymm _ r5.1
    simpa only [a46,a24,a06,a02,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,mul_zero] using r5.2
  have e0 : opposite X 0 5 = 0 := by
    linarith only [o0.1,o0.2,f1,f2]
  have e2 : opposite X 3 2 = 0 := by
    linarith only [o2.1,o2.2,f3,f4]
  have e4 : opposite X 4 1 = 0 := by
    linarith only [o4.1,o4.2,f5,f0]
  have a12 : unitDist X 1 2 = 3 := by
    unfold flaw at f0
    rw [flip X 0 2,flip X 1 2] at f0
    linarith only [f0,a26,a02,a16,a01,a06]
  have a03 : unitDist X 0 3 = 3 := by
    unfold flaw at f1
    linarith only [f1,a06,a01,a36,a13,a16]
  have a15 : unitDist X 1 5 = 3 := by
    unfold flaw at f2
    linarith only [f2,a16,a13,a56,a35,a36]
  have a34 : unitDist X 3 4 = 3 := by
    unfold flaw at f3
    rw [flip X 4 5] at f3
    linarith only [f3,a36,a35,a46,a45,a56]
  have a25 : unitDist X 2 5 = 3 := by
    unfold flaw at f4
    rw [flip X 2 4,flip X 2 5,flip X 4 5] at f4
    linarith only [f4,a56,a45,a26,a24,a46]
  have a04 : unitDist X 0 4 = 3 := by
    unfold flaw at f5
    rw [flip X 0 2,flip X 0 4,flip X 2 4] at f5
    linarith only [f5,a46,a24,a06,a02,a26]
  have a05 : unitDist X 0 5 = 4 := by
    unfold opposite at e0
    linarith only [e0,a06,a56]
  have a23 : unitDist X 2 3 = 4 := by
    unfold opposite at e2
    rw [flip X 2 3] at e2
    linarith only [e2,a36,a26]
  have a14 : unitDist X 1 4 = 4 := by
    unfold opposite at e4
    rw [flip X 1 4] at e4
    linarith only [e4,a46,a16]
  obtain ⟨d01,d02,d03,d04,d05,d06,d12,d13,d14,d15,d16,d23,d24,d25,d26,d34,d35,d36,d45,d46,d56⟩ := distances
  have eq (i j : Fin 7) (a : ℝ) (e : unitDist X i j = a) : sqDist X i j = a*radiusSq := (div_eq_iff radius_pos.ne').mp e
  norm_num [distanceError,pairs7,
    d01,eq 0 1 1 a01,
    d02,eq 0 2 1 a02,
    d03,eq 0 3 3 a03,
    d04,eq 0 4 3 a04,
    d05,eq 0 5 4 a05,
    d06,eq 0 6 1 a06,
    d12,eq 1 2 3 a12,
    d13,eq 1 3 1 a13,
    d14,eq 1 4 4 a14,
    d15,eq 1 5 3 a15,
    d16,eq 1 6 1 a16,
    d23,eq 2 3 4 a23,
    d24,eq 2 4 1 a24,
    d25,eq 2 5 3 a25,
    d26,eq 2 6 1 a26,
    d34,eq 3 4 3 a34,
    d35,eq 3 5 1 a35,
    d36,eq 3 6 1 a36,
    d45,eq 4 5 1 a45,
    d46,eq 4 6 1 a46,
    d56,eq 5 6 1 a56]

end
end MorseAnd2DLJ.Seven
