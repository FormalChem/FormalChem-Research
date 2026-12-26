module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Rigidity.Support
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Rigidity.InnerFrame

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel LJ8RigidityUniqueness Finset
namespace Pure3DLJ8.Rigidity
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000


def work (X D : Point) :=
  ∑ p ∈ unorderedPairs 8, 2*Pure3DSubclusters.slope (sqDist X p.1 p.2)*projD X D p.1 p.2

def grad (X : Point) : Point := fun i k =>
  ∑ j, 2*Pure3DSubclusters.slope (sqDist X i j)*(X i k-X j k)

def reduced (X : Point) : Point := fun i k => if k.val < i.val then grad X i k else 0

def innerD (X Y : Point) := ∑ i, ∑ k, X i k * Y i k

theorem gauge_iff (D : Point) : Gauge D ↔ ∀ (i : Fin 8) (k : Fin 3), i.val ≤ k.val → D i k = 0 := by
  constructor
  · rintro ⟨a,b,c,d,e,f⟩ i k
    fin_cases i <;> fin_cases k <;> simp [a,b,c,d,e,f]
  · intro h
    exact ⟨h 0 0 (by decide),h 0 1 (by decide),h 0 2 (by decide),
      h 1 1 (by decide),h 1 2 (by decide),h 2 2 (by decide)⟩

theorem Gauge.sub {X Y : Point} (hx : Gauge X) (hy : Gauge Y) : Gauge (X-Y) := by
  rw [gauge_iff] at *
  intro i k h
  simp [hx i k h,hy i k h]

theorem work_eq (X D : Point) : work X D = innerD (grad X) D := by
  simp only [work,pairs,innerD,grad,projD,Fin.sum_univ_succ]
  norm_num [Pure3DSubclusters.sq_symm X 1 0,
    Pure3DSubclusters.sq_symm X 2 0,
    Pure3DSubclusters.sq_symm X 3 0,
    Pure3DSubclusters.sq_symm X 4 0,
    Pure3DSubclusters.sq_symm X 5 0,
    Pure3DSubclusters.sq_symm X 6 0,
    Pure3DSubclusters.sq_symm X 7 0,
    Pure3DSubclusters.sq_symm X 2 1,
    Pure3DSubclusters.sq_symm X 3 1,
    Pure3DSubclusters.sq_symm X 4 1,
    Pure3DSubclusters.sq_symm X 5 1,
    Pure3DSubclusters.sq_symm X 6 1,
    Pure3DSubclusters.sq_symm X 7 1,
    Pure3DSubclusters.sq_symm X 3 2,
    Pure3DSubclusters.sq_symm X 4 2,
    Pure3DSubclusters.sq_symm X 5 2,
    Pure3DSubclusters.sq_symm X 6 2,
    Pure3DSubclusters.sq_symm X 7 2,
    Pure3DSubclusters.sq_symm X 4 3,
    Pure3DSubclusters.sq_symm X 5 3,
    Pure3DSubclusters.sq_symm X 6 3,
    Pure3DSubclusters.sq_symm X 7 3,
    Pure3DSubclusters.sq_symm X 5 4,
    Pure3DSubclusters.sq_symm X 6 4,
    Pure3DSubclusters.sq_symm X 7 4,
    Pure3DSubclusters.sq_symm X 6 5,
    Pure3DSubclusters.sq_symm X 7 5,
    Pure3DSubclusters.sq_symm X 7 6]
  ring

theorem reduced_work {D : Point} (hD : Gauge D) (X : Point) :
    work X D = innerD (reduced X) D := by
  rw [work_eq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  unfold reduced
  split_ifs with h
  · rfl
  · simp [(gauge_iff D).mp hD i k (le_of_not_gt h)]

theorem derivative {X : Point} (hf : CollisionFree X) (D : Point) :
    HasDerivAt (fun t : ℝ => ljEnergy (X + t • D)) (work X D) 0 := by
  unfold ljEnergy work
  apply HasDerivAt.fun_sum
  intro p hp
  let x := sqDist X p.1 p.2
  let a := 2 * projD X D p.1 p.2
  let v := sqDist D p.1 p.2
  have e (t : ℝ) : sqDist (X + t • D) p.1 p.2 = x + a*t + v*t^2 := by
    simp only [x,a,v,sqDist,projD,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]
    ring
  have hpoly : HasDerivAt (fun t => x + a*t + v*t^2) a 0 := by
    convert (((hasDerivAt_id (0:ℝ)).const_mul a).const_add x).add
      (((hasDerivAt_id (0:ℝ)).pow 2).const_mul v) using 1 <;> first | rfl | simp
  have hx : x ≠ 0 := (hf p.1 p.2 (mem_filter.mp hp).2.ne).ne'
  have hi := hpoly.inv (show x + a*0 + v*(0:ℝ)^2 ≠ 0 by simpa using hx)
  simp_rw [e]
  convert (hi.pow 6).sub ((hi.pow 3).const_mul 2) using 1
  · rfl
  · change 2 * Pure3DSubclusters.slope x * projD X D p.1 p.2 = _
    norm_num [Pure3DSubclusters.slope,a]
    field_simp
    ring

/-- Subtract an infinitesimal Euclidean motion to put a direction in the
triangular coordinate chart. Its first distance derivatives do not change. -/
theorem chart_direction {X : Point} (hx : Gauge X) (h1 : X 1 0 ≠ 0) (h2 : X 2 1 ≠ 0)
    (D : Point) : ∃ V : Point, Gauge V ∧ work X V = work X D := by
  let a := (D 1 1-D 0 1)/X 1 0
  let b := (D 1 2-D 0 2)/X 1 0
  let c := (D 2 2-D 0 2-b*X 2 0)/X 2 1
  let V : Point := fun i => ![D i 0-D 0 0+a*X i 1+b*X i 2,
    D i 1-D 0 1-a*X i 0+c*X i 2,D i 2-D 0 2-b*X i 0-c*X i 1]
  refine ⟨V,?_,?_⟩
  · obtain ⟨u,v,w,s,t,r⟩ := hx
    simp [Gauge,V,a,b,c,u,v,w,s,t,div_mul_cancel₀ _ h1,div_mul_cancel₀ _ h2]
  · refine sum_congr rfl fun p _ => ?_
    congr 1
    simp [projD,V,Fin.sum_univ_three]
    ring

theorem strong {X Y : Point} (hx : Near X) (hg : Gauge X) (hy : Gauge Y)
    (hd : 2*frobSq (Y-X : Point) ≤ budget true) :
    ljEnergy X + innerD (reduced X) (Y-X) + frobSq (Y-X : Point)/4 ≤ ljEnergy Y := by
  have h := sum_le_sum (s := unorderedPairs 8) (fun p hp => support hx true hd p hp)
  rw [sum_add_distrib,sum_add_distrib,add_sub_cancel] at h
  rw [← reduced_work (hy.sub hg)]
  exact (add_le_add le_rfl (inner_frame _ (hy.sub hg))).trans h

end
end Pure3DLJ8.Rigidity
