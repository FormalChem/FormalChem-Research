module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Attainment

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Seven
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192


def projection (X D : Config 2 7) (i j : Fin 7) :=
  (X i 0-X j 0)*(D i 0-D j 0)+(X i 1-X j 1)*(D i 1-D j 1)

-- Coordinates scaled by the two positive half-axis factors. The three
-- equations remove the two translations and the infinitesimal rotation.
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Stiffness_frame (u0 v0 u1 v1 u2 v2 u3 v3 u4 v4 u5 v5 u6 v6 : ℝ)
    (x : u0+u1+u2+u3+u4+u5+u6 = 0)
    (y : v0+v1+v2+v3+v4+v5+v6 = 0)
    (r : -3*u1+3*u2-3*u3+3*u4+2*v0+v1+v2-v3-v4-2*v5 = 0) :
    1/2*(u0^2+u1^2+u2^2+u3^2+u4^2+u5^2+u6^2+v0^2/3+v1^2/3+v2^2/3+v3^2/3+v4^2/3+v5^2/3+v6^2/3) ≤
    (u0/2-u1/2-v0/2+v1/2)^2 +
    (u0/2-u2/2+v0/2-v2/2)^2 +
    (u0-u6)^2 +
    (u1-u3)^2 +
    (u1/2-u6/2+v1/2-v6/2)^2 +
    (u2-u4)^2 +
    (u2/2-u6/2-v2/2+v6/2)^2 +
    (u3/2-u5/2+v3/2-v5/2)^2 +
    (-u3/2+u6/2+v3/2-v6/2)^2 +
    (u4/2-u5/2-v4/2+v5/2)^2 +
    (-u4/2+u6/2-v4/2+v6/2)^2 +
    (-u5+u6)^2 := by
  have a := congrArg (fun t : ℝ => t^2) x
  have b := congrArg (fun t : ℝ => t^2) y
  have c := congrArg (fun t : ℝ => t^2) r
  linarith only [a,b,c,
    sq_nonneg (8*(u0)+3*(u1)+1*(v1)+3*(u2)-1*(v2)+4*(u3)+4*(u4)+4*(u5)),
    sq_nonneg (64*(v0)-69*(u1)+33*(v1)+69*(u2)+33*(v2)-72*(u3)-12*(v3)+72*(u4)-12*(v4)-36*(v5)+12*(v6)),
    sq_nonneg (1157*(u1)-33*(v1)-533*(u2)+15*(v2)+552*(u3)+492*(v3)-488*(u4)+492*(v4)+160*(u5)+708*(v5)+192*(u6)+212*(v6)),
    sq_nonneg (6112*(v1)-819*(u2)+4269*(v2)+210*(u3)+3960*(v3)-1896*(u4)+3960*(v4)-744*(u5)+4344*(v5)-1587*(u6)+1791*(v6)),
    sq_nonneg (43329*(u2)+2913*(v2)-11110*(u3)-11736*(v3)+15176*(u4)-11736*(v4)+10984*(u5)-17208*(v5)+13017*(u6)-5037*(v6)),
    sq_nonneg (37940*(v2)+19998*(u3)+13590*(v3)+14148*(u4)+13590*(v4)+11382*(u5)+14610*(v5)+28455*(u6)+6165*(v6)),
    sq_nonneg (269246*(u3)+69390*(v3)-68164*(u4)+69390*(v4)+13279*(u5)+66495*(v5)+56910*(u6)+94230*(v6)),
    sq_nonneg (784558*(v3)-735534*(u4)+246066*(v4)-452442*(u5)+22254*(v5)+195699*(u6)+109431*(v6)),
    sq_nonneg (2804124*(u4)-490356*(v4)-182589*(u5)-664355*(v5)+1161387*(u6)-870525*(v6)),
    sq_nonneg (20276*(v4)+15207*(u5)-3417*(v5)-15207*(u6)-2673*(v6)),
    sq_nonneg (35*(u5)-9*(u6)),
    sq_nonneg (107*(v5)+57*(v6)),
    sq_nonneg (1*(u6)),
    sq_nonneg (1*(v6))]

theorem stiffness (D : Points 2 7) (hs : rigidSlice hexagon D) :
    2/5*frobSq D ≤
    (projection hexagon D 0 1)^2+
    (projection hexagon D 0 2)^2+
    (projection hexagon D 0 6)^2+
    (projection hexagon D 1 3)^2+
    (projection hexagon D 1 6)^2+
    (projection hexagon D 2 4)^2+
    (projection hexagon D 2 6)^2+
    (projection hexagon D 3 5)^2+
    (projection hexagon D 3 6)^2+
    (projection hexagon D 4 5)^2+
    (projection hexagon D 4 6)^2+
    (projection hexagon D 5 6)^2 := by
  let a := Real.sqrt radiusSq
  let b := Real.sqrt (3*radiusSq)
  have ea : a^2 = radiusSq := Real.sq_sqrt radius_pos.le
  have eb : b^2 = 3*radiusSq := Real.sq_sqrt (by linarith [radius_pos])
  have pa : a ≠ 0 := (Real.sqrt_pos.mpr radius_pos).ne'
  have rot := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hs.2
  change (∑ i, D i 1 * hexagon i 0) = ∑ i, D i 0 * hexagon i 1 at rot
  have x := hs.1 0
  have y := hs.1 1
  norm_num [hexagon,Fin.sum_univ_succ,-Real.sqrt_mul] at rot x y
  have t := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Stiffness_frame
    (a*D 0 0) (b*D 0 1)
    (a*D 1 0) (b*D 1 1)
    (a*D 2 0) (b*D 2 1)
    (a*D 3 0) (b*D 3 1)
    (a*D 4 0) (b*D 4 1)
    (a*D 5 0) (b*D 5 1)
    (a*D 6 0) (b*D 6 1)
    (by linarith only [congrArg (fun z : ℝ => a*z) x])
    (by linarith only [congrArg (fun z : ℝ => b*z) y])
    (by
      apply mul_left_cancel₀ pa
      have z := congrArg (fun u : ℝ => b*u) rot
      have w := congrArg (fun u : ℝ => u*(D 1 0-D 2 0+D 3 0-D 4 0))
        (show b^2 = 3*a^2 by rw [ea,eb])
      unfold a b at z w ⊢
      linarith only [z,w])
  have f : 0 ≤ frobSq D := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have l := mul_le_mul_of_nonneg_right radius_spec.1.1 f
  have e := congrArg (fun z : ℝ => z*((D 0 0)^2+(D 1 0)^2+(D 2 0)^2+(D 3 0)^2+(D 4 0)^2+(D 5 0)^2+(D 6 0)^2)) ea
  have g := congrArg (fun z : ℝ => z*((D 0 1)^2+(D 1 1)^2+(D 2 1)^2+(D 3 1)^2+(D 4 1)^2+(D 5 1)^2+(D 6 1)^2)) eb
  norm_num [frobSq,Fin.sum_univ_succ,projection,hexagon,-Real.sqrt_mul] at f l ⊢
  unfold a b at t
  unfold a at e
  unfold b at g
  linarith only [t,e,g,l,f]

end
end MorseAnd2DLJ.Seven
