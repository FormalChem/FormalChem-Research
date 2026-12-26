module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Symmetry

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters
namespace Pure3DLJ7
noncomputable section

theorem orthogonal_zero {p n u z : Fin 3 → ℝ} (pp : p ⬝ᵥ p ≠ 0)
    (nn : n ⬝ᵥ n ≠ 0) (uu : u ⬝ᵥ u ≠ 0)
    (np : n ⬝ᵥ p = 0) (up : u ⬝ᵥ p = 0) (un : u ⬝ᵥ n = 0)
    (zp : z ⬝ᵥ p = 0) (zn : z ⬝ᵥ n = 0) (zu : z ⬝ᵥ u = 0) : z = 0 := by
  let f : Fin 4 → Fin 3 → ℝ := ![p,n,u,z]
  have dep : ¬LinearIndependent ℝ f := by
    intro hl
    have hc := hl.fintype_card_le_finrank
    norm_num at hc
  obtain ⟨a,ha,i,hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  have he : a 0 • p + a 1 • n + a 2 • u + a 3 • z = 0 := by
    simpa [f,Fin.sum_univ_succ,add_assoc] using ha
  have h0 : a 0 = 0 := by
    have e := congrArg (fun v => v ⬝ᵥ p) he
    simpa [add_dotProduct,smul_dotProduct,np,up,zp,pp] using e
  have h1 : a 1 = 0 := by
    have e := congrArg (fun v => v ⬝ᵥ n) he
    simpa [h0,add_dotProduct,smul_dotProduct,un,zn,nn] using e
  have h2 : a 2 = 0 := by
    have e := congrArg (fun v => v ⬝ᵥ u) he
    simpa [h0,h1,add_dotProduct,smul_dotProduct,zu,uu] using e
  have h3 : a 3 ≠ 0 := by
    intro hz
    apply hi
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact hz
  simpa [h0,h1,h2,h3] using he

def diagonal (b : ℝ) := (3 + Real.sqrt 5) / 2 * b
def polar (b c : ℝ) := 4*c - 4*(b + diagonal b)/5

/-- Exact squared-distance description of the regular pentagonal bipyramid. -/
def Shape (X : Config 7) : Prop :=
  ∃ b c, Short b ∧ Short c ∧ Long (diagonal b) ∧ Short (polar b c) ∧
    Table X b c (diagonal b) (polar b c)

theorem larger_root {b d : ℝ} (hb : Short b) (hd : Long d)
    (h : d*b = (d-b)^2) : d = diagonal b := by
  have hz : (2*d-3*b)^2 = (Real.sqrt 5*b)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    linarith only [h]
  have hp : 0 ≤ 2*d-3*b := by linarith [hb.2,hd.1]
  have hb' : 0 < b := by linarith [hb.1]
  have he := (sq_eq_sq₀ hp (by positivity : 0 ≤ Real.sqrt 5*b)).mp hz
  unfold diagonal
  linarith

/- The polar axis, a radial direction and an equatorial chord are orthogonal.
A second chord parallel to the first gives the golden ratio. The equatorial
centroid coincides with the polar midpoint. -/
set_option maxHeartbeats 18000000 in
theorem Table.geometry {X : Config 7} {b c d a : ℝ} (h : Table X b c d a)
    (hb : Short b) (hd : Long d) (ha : Short a) :
    d = diagonal b ∧ a = polar b c ∧
    (2:ℝ) • (X 0 + X 1 + X 2 + X 3 + X 4) = (5:ℝ) • (X 5 + X 6) := by
  let p := X 5 - X 6
  let n := (2:ℝ) • X 0 - X 1 - X 2
  let u := X 1 - X 2
  let v := X 3 - X 4
  let w := (2:ℝ) • (X 0 + X 1 + X 2 + X 3 + X 4) - (5:ℝ) • (X 5 + X 6)
  obtain ⟨q01,q02,q03,q04,q05,q06,q12,q13,q14,q15,q16,q23,q24,q25,q26,q34,q35,q36,q45,q46,q56⟩ := h
  simp only [sqDist,Fin.sum_univ_three] at q01 q02 q03 q04 q05 q06 q12 q13 q14 q15 q16 q23 q24 q25 q26 q34 q35 q36 q45 q46 q56
  have pp : p ⬝ᵥ p = a := by
    simp only [p,dotProduct,Pi.sub_apply,Fin.sum_univ_three]
    linarith only [q56]
  have nn : n ⬝ᵥ n = 4*b-d := by
    simp only [n,dotProduct,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Fin.sum_univ_three]
    linarith only [q01,q02,q12]
  have uu : u ⬝ᵥ u = d := by
    simp only [u,dotProduct,Pi.sub_apply,Fin.sum_univ_three]
    linarith only [q12]
  have np : n ⬝ᵥ p = 0 := by
    simp only [n,p,dotProduct,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Fin.sum_univ_three]
    linarith only [q05,q06,q15,q16,q25,q26]
  have up : u ⬝ᵥ p = 0 := by
    simp only [u,p,dotProduct,Pi.sub_apply,Fin.sum_univ_three]
    linarith only [q15,q16,q25,q26]
  have un : u ⬝ᵥ n = 0 := by
    simp only [u,n,dotProduct,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Fin.sum_univ_three]
    linarith only [q01,q02]
  have vv : v ⬝ᵥ v = b := by
    simp only [v,dotProduct,Pi.sub_apply,Fin.sum_univ_three]
    linarith only [q34]
  have vu : v ⬝ᵥ u = d-b := by
    simp only [v,u,dotProduct,Pi.sub_apply,Fin.sum_univ_three]
    linarith only [q13,q14,q23,q24]
  have vp : v ⬝ᵥ p = 0 := by
    simp only [v,p,dotProduct,Pi.sub_apply,Fin.sum_univ_three]
    linarith only [q35,q36,q45,q46]
  have vn : v ⬝ᵥ n = 0 := by
    simp only [v,n,dotProduct,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Fin.sum_univ_three]
    linarith only [q03,q04,q13,q14,q23,q24]
  have wp : w ⬝ᵥ p = 0 := by
    simp only [w,p,dotProduct,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,Fin.sum_univ_three]
    linarith only [q05,q06,q15,q16,q25,q26,q35,q36,q45,q46]
  have wn : w ⬝ᵥ n = 0 := by
    simp only [w,n,dotProduct,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,Fin.sum_univ_three]
    linarith only [q01,q02,q03,q04,q05,q06,q12,q13,q14,q15,q16,q23,q24,q25,q26]
  have wu : w ⬝ᵥ u = 0 := by
    simp only [w,u,dotProduct,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,Fin.sum_univ_three]
    linarith only [q01,q02,q13,q14,q15,q16,q23,q24,q25,q26]
  have ww : w ⬝ᵥ w = 100*c - 20*(b+d) - 25*a := by
    simp only [w,dotProduct,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,Fin.sum_univ_three]
    linarith only [q01,q02,q03,q04,q05,q06,q12,q13,q14,q15,q16,q23,q24,q25,q26,q34,q35,q36,q45,q46,q56]

  have hp : p ⬝ᵥ p ≠ 0 := by linarith [ha.1]
  have hn : n ⬝ᵥ n ≠ 0 := by linarith [hb.1,hd.2]
  have hu : u ⬝ᵥ u ≠ 0 := by linarith [hd.1]
  have hw : w = 0 := orthogonal_zero hp hn hu np up un wp wn wu
  have hz : d • v - (d-b) • u = 0 := by
    apply orthogonal_zero hp hn hu np up un
    · simp [sub_dotProduct,smul_dotProduct,vp,up]
    · simp [sub_dotProduct,smul_dotProduct,vn,un]
    · simp [sub_dotProduct,smul_dotProduct,vu,uu,mul_comm]
  have rel : d*b = (d-b)^2 := by
    have he := congrArg (fun r => r ⬝ᵥ v) hz
    simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul,zero_dotProduct,vv,dotProduct_comm u v,vu] at he
    linarith only [he]
  have he := larger_root hb hd rel
  refine ⟨he,?_,sub_eq_zero.mp hw⟩
  rw [hw,zero_dotProduct] at ww
  unfold polar
  rw [← he]
  linarith only [ww]

theorem shape_of_region {X : Config 7} (h : Minimizer X) (r : Region X) : Shape X := by
  obtain ⟨Z,_,e,_,hn⟩ := align h r
  have band (p : Fin 7 × Fin 7) (hp : p ∈ unorderedPairs 7) := near_bands hn p hp
  have hb : Short (sqDist X 0 1) := by
    rw [← e]
    simpa [diagonals] using band (0,1) (by decide)
  have hc : Short (sqDist X 0 5) := by
    rw [← e]
    simpa [diagonals] using band (0,5) (by decide)
  have hd : Long (sqDist X 0 3) := by
    rw [← e]
    simpa [diagonals] using band (0,3) (by decide)
  have ha : Short (sqDist X 5 6) := by
    rw [← e]
    simpa [diagonals] using band (5,6) (by decide)
  have t := table_of_region h r
  obtain ⟨ed,ea,_⟩ := t.geometry hb hd ha
  refine ⟨_,_,hb,hc,?_,?_,?_⟩
  · rwa [← ed]
  · rwa [← ea]
  · rwa [← ed,← ea]

end
end Pure3DLJ7
