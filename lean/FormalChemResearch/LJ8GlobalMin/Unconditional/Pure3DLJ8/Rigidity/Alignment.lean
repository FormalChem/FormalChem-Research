module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Rigidity.Contraction

@[expose] public section
set_option warningAsError false

open Matrix
open LJ8SoundnessKernel LJ8RigidityUniqueness Finset
namespace Pure3DLJ8.Rigidity
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000


def center (X : Point) : Points 8 :=
  LJ8RigidityUniqueness.translate (centerShift X) X

theorem center_eq (X : Point) (i : Fin 8) (k : Fin 3) :
    center X i k = X i k - (∑ j, X j k)/8 := by
  simp [center,LJ8RigidityUniqueness.translate,centerShift]
  ring

theorem center_centered (X : Point) : centered (center X) := by
  intro k
  simp only [center_eq, sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  ring

theorem center_dist (X : Point) (i j : Fin 8) : sqDist (center X) i j = sqDist X i j := by
  simp [sqDist,center_eq]

theorem center_proj (X D : Point) (i j : Fin 8) : projD (center X) D i j = projD X D i j := by
  simp [projD,center_eq]

theorem center_add (X D : Point) (i j : Fin 8) :
    sqDist ((show Point from center X) + D) i j = sqDist (X+D) i j := by
  rw [delta,delta,center_proj,center_dist]

theorem center_energy (X : Point) : ljEnergy (center X) = ljEnergy X := by
  simp only [ljEnergy,center_dist]

theorem center_error (X : Point) : referenceError (center X) V2.ref = referenceError X V2.ref := by
  simp only [referenceError,distVector,center_dist]

theorem gram_sq (A : Points 8) (v : Fin 3 → ℝ) :
    quadratic (Aᵀ * A) v = ∑ i, (A i ⬝ᵥ v)^2 := by
  rw [quadratic,← Matrix.mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  simp [mulVec,dotProduct,sq]

set_option maxHeartbeats 30000000 in
theorem seed_gram :
    gramLower (V2.lambda + 1/10^9) ((center seed)ᵀ * center seed) := by
  intro w
  rw [gram_sq]
  apply sub_nonneg.mp
  have h : (0:ℝ) ≤
    ((2407565464108715613354742946163563100002495058570891288507690394178260109568103873631236628102365632322652067162742066961811474052291859217839421357873488656201)*w 0)^2 / 6018913660271789033386857365408907750006237646427228221269225985445650273920259684078091570255914080806630167906855167404528685130729648044598553394683721640502500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 +
    ((137836219224799065861199893126246526197260210571244637488202417237442753781412915311011875682286670339260607014213960064706741683945137417147200152388816444339807)*w 1 + (-54210970176195522672542235309304807569192198224303865407747857518200459886172559620824788797896526498526089865538087683157966585953498367056068596888626054889272)*w 2)^2 / 11026897537983925268895991450099722095780816845699570999056193378995420302513033224880950054582933627140848561137116805176539334715610993371776012191105315547184560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 +
    ((8826625051804419561173619888316087775548350360063093112430745578846289765787957746548857391244223573263917249311326003286058066188985304676269426826826096588757055487011446306420236109653612852600665348398202956038183314962605690627607544001862481516637245630855244845291885469742767362800881651534820722766327833)*w 2)^2 / 6083143128278086930772547997238241016292072706785240125248857998978112472695200182068464128331617137059620785024419759171200346624192563452745039151105505765153579437840385330488340198727789233797224444637176321208512254017896068202736899736131383568468076147410281108372768889983818583071151123427232022664215021774439523918181542609909230921919231306974714487524562964656998310226904234340893397988452128816004332331861573044039276389584992033380027330184361531717069741155000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by positivity
  convert h using 1
  norm_num [dotProduct,center_eq,V2.lambda,seed,Fin.sum_univ_succ]
  ring

theorem center_norm (X : Point) :
    frobSq (center X - center seed) ≤ frobSq (X-seed : Point) := by
  unfold frobSq
  rw [sum_comm,sum_comm (f := fun (i : Fin 8) (k : Fin 3) => ((X-seed) i k)^2)]
  refine sum_le_sum fun k _ => ?_
  have hn := sq_nonneg (∑ i, (X i k - seed i k))
  simp only [Matrix.sub_apply,Pi.sub_apply,center_eq,Fin.sum_univ_succ,Fin.sum_univ_zero] at hn ⊢
  linarith only [hn]

theorem gram_bound {X : Point} (hx : Tiny X) :
    gramLower V2.lambda ((center X)ᵀ * center X) := by
  intro w
  have hw : 0 ≤ w ⬝ᵥ w := sum_nonneg fun _ _ => mul_self_nonneg _
  let D := center X - center seed
  have hd : ∑ i, (D i ⬝ᵥ w)^2 ≤ (1/10^102) * (w ⬝ᵥ w) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right ((center_norm X).trans hx.2) hw)
    unfold frobSq
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ (D i) w
  have h (i : Fin 8) :
      (1-1/10^10) * (center seed i ⬝ᵥ w)^2 - 10^10 * (D i ⬝ᵥ w)^2 ≤ (center X i ⬝ᵥ w)^2 := by
    have e : D i ⬝ᵥ w = center X i ⬝ᵥ w - center seed i ⬝ᵥ w :=
      sub_dotProduct _ _ _
    rw [e]
    linarith only [sq_nonneg (center seed i ⬝ᵥ w + 10^10*(center X i ⬝ᵥ w-center seed i ⬝ᵥ w)),
      sq_nonneg (center X i ⬝ᵥ w-center seed i ⬝ᵥ w)]
  have hs := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at hs
  have ht := seed_gram w
  rw [gram_sq] at ht ⊢
  unfold V2.lambda at *
  linarith only [ht,hs,hw,hd]

set_option maxHeartbeats 40000000 in
theorem seed_margin : referenceError seed V2.ref + 1/10^36 ≤ V2.errorSq := by
  norm_num [referenceError,V2.edges8,V2.ref,distVector,seed,sqDist,V2.reference,V2.errorSq,
    Fin.sum_univ_three]

theorem ref_bound {X : Point} (hx : Tiny X) : referenceError X V2.ref ≤ V2.errorSq := by
  have ht : frobNorm (X-seed : Point) ≤ 1/10^51 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num,hx.2.trans (by norm_num)⟩
  have hu (Y : Point) (hy : Near Y) (e : Edge 8) : sqDist Y e.val.1 e.val.2 ≤ 4 := by
    have hh (i : Fin 6) : (limits i).2 ≤ 4 := by fin_cases i <;> norm_num [limits]
    exact (near_bounds hy e.val (mem_filter.mpr ⟨mem_univ _,e.property⟩)).2.trans (hh _)
  have one (e : Edge 8) :
      (distVector X e - V2.ref e)^2 ≤ (distVector seed e - V2.ref e)^2 + 1/10^40 := by
    have h := dist_lip _ _ (hu X hx.wide.near e) (hu seed seed_near e)
    have b : (distVector seed e - V2.ref e)^2 ≤ 1 := by
      refine (single_le_sum (f := fun p => (distVector seed p - V2.ref p)^2)
        (fun _ _ => sq_nonneg _) (mem_univ e)).trans ?_
      change referenceError seed V2.ref ≤ 1
      have hs := seed_margin
      unfold V2.errorSq at hs
      linarith only [hs]
    have bd : |distVector seed e - V2.ref e| ≤ 1 :=
      le_of_sq_le_sq (by simpa using b) (by norm_num)
    let z := distVector X e - distVector seed e
    have hz : |z| ≤ 24*(1/10^51) := h.trans (mul_le_mul_of_nonneg_left ht (by norm_num))
    have hm := mul_le_mul bd hz (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hm
    have hz2 := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at hz2
    unfold z at hm hz2
    linarith only [(abs_le.mp hm).2,hz2]
  have s := sum_le_sum (s := univ) fun e _ => one e
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,show (univ : Finset (Edge 8)).card = 28
    by decide +kernel] at s
  change referenceError X V2.ref ≤ referenceError seed V2.ref + _ at s
  norm_num at s
  linarith only [s,seed_margin]

end
end Pure3DLJ8.Rigidity
