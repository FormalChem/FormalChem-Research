module

public import FormalChemResearch.PhaseEqNRTL.Planes

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

open Chemlib.Thermodynamics
variable {p : RegParams} {a z : Triple}

theorem raise_plane (a : Triple) (p : RegParams) :
    ∃ z ∈ closedComposition 3, ∃ b : Triple, Below p b ∧
      plane b z = regularExtension p z ∧
      ∑ i, b i = (∑ i, a i) + 3 * (regularExtension p z - plane a z) := by
  obtain ⟨u,hu,hm⟩ := (closedCompact 3).exists_isMinOn ⟨_,toClosed center_mem⟩
    ((extension_cont p).sub (plane a).continuous).continuousOn
  let d := regularExtension p u - plane a u
  let b : Triple := fun i => a i+d
  have eq (y : Triple) (hy : y ∈ closedComposition 3) : plane b y = plane a y + d := by
    simp [plane,b,add_mul,Finset.sum_add_distrib,← Finset.mul_sum,show ∑ i, y i = 1 from hy.2]
  refine ⟨u,hu,b,?_,?_,?_⟩
  · intro y hy
    have h : d ≤ regularExtension p y - plane a y := hm hy
    rw [eq y hy]; linarith
  · rw [eq u hu]; unfold d; ring
  · simp [b,Finset.sum_add_distrib,d]; ring

theorem corner_contact (ha : Below p a)
    (opt : ∀ b, Below p b → ∑ i, b i ≤ ∑ i, a i) (k : Fin 3) :
    ∃ z ∈ closedComposition 3, 1/3 ≤ z k ∧ plane a z = regularExtension p z := by
  let D := closedComposition 3 ∩ {u : Triple | 1/3 ≤ u k}
  have compact : IsCompact D :=
    (closedCompact 3).inter_right (isClosed_le continuous_const (continuous_apply k))
  obtain ⟨u,hu,minU⟩ := compact.exists_isMinOn ⟨nrtlCenter,toClosed center_mem,by change (1:ℝ)/3 ≤ 1/3; exact le_rfl⟩
    ((extension_cont p).sub (plane a).continuous).continuousOn
  refine ⟨u,hu.1,hu.2,?_⟩
  apply le_antisymm (ha _ hu.1)
  by_contra! h
  let d := regularExtension p u - plane a u
  have hd : 0 < d := sub_pos.mpr h
  let b : Triple := fun i => a i + d * ((Pi.single k 1 : Triple) i - 1/3)
  have eq (y : Triple) (hy : y ∈ closedComposition 3) : plane b y = plane a y+d*(y k-1/3) := by
    simp [b,plane,add_mul,mul_assoc,sub_mul,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_sub_distrib,Pi.single_apply,ite_mul,show ∑ i, y i = 1 from hy.2]
  obtain ⟨z,hz,c,hc,_,sum⟩ := raise_plane b p
  have same : ∑ i, b i = ∑ i, a i := by
    simp [b,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
  rw [same,eq _ hz] at sum
  have le := opt c hc
  rcases lt_or_ge (z k) (1/3) with lt|ge
  · linarith [ha z hz,mul_neg_of_pos_of_neg hd (sub_neg.mpr lt)]
  · have hmin : d ≤ regularExtension p z-plane a z := minU (show z ∈ D from ⟨hz,ge⟩)
    have bound : z k ≤ 1 :=
      (Finset.single_le_sum (s := Finset.univ) (fun i _ => hz.1 i) (Finset.mem_univ k)).trans_eq hz.2
    linarith [mul_le_mul_of_nonneg_left bound hd.le]

theorem regEntropy_lower (hz : z ∈ closedComposition 3) :
    -Real.log 3 ≤ ∑ i, z i*Real.log (z i) := by
  have each (i : Fin 3) : z i-1/3 ≤ z i*Real.log (z i) + z i*Real.log 3 := by
    rcases (hz.1 i).eq_or_lt with h|h
    · rw [← h]; norm_num
    have le := mul_le_mul_of_nonneg_left
      (Real.one_sub_inv_le_log_of_pos (mul_pos h (by norm_num : (0:ℝ)<3))) h.le
    rw [Real.log_mul h.ne' (by norm_num),mul_add] at le
    convert le using 1; field_simp
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
    show ∑ i, z i = 1 from hz.2] at h
  norm_num at h
  linarith

def LargePairs (p : RegParams) :=
  9/2*Real.log 3 < min p.ab (min p.bc p.ca)

theorem regCentralRegion_positive (hp : LargePairs p) (hz : z ∈ closedComposition 3)
    (small : ∀ i, z i ≤ 2/3) : 0 < regularExtension p z := by
  let r := min p.ab (min p.bc p.ca)
  have bound : 9/2*Real.log 3 < r := hp
  have pos : 0 < r := by linarith [Real.log_pos (by norm_num : (1:ℝ)<3)]
  have norm : ∑ i, z i = 1 := hz.2
  rw [Fin.sum_univ_three] at norm
  have lower (i j k : Fin 3) (hi : 1/3 ≤ z i) (e : z i+z j+z k=1) :
      2/9 ≤ z i*z j + z j*z k + z k*z i := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (small i)),
      mul_nonneg (hz.1 j) (hz.1 k),congrArg (z i*·) e]
  have pair : 2/9 ≤ z 0*z 1+z 1*z 2+z 2*z 0 := by
    by_cases h : 1/3 ≤ z 0
    · exact lower _ _ _ h norm
    by_cases g : 1/3 ≤ z 1
    · linarith [lower 1 2 0 g (by linarith)]
    linarith [lower 2 0 1 (by linarith) (by linarith)]
  have le (i j : Fin 3) {u : ℝ} (hu : r ≤ u) :=
    mul_le_mul_of_nonneg_right hu (mul_nonneg (hz.1 i) (hz.1 j))
  unfold regularExtension interaction
  linarith [regEntropy_lower hz,mul_le_mul_of_nonneg_left pair pos.le,
    le 0 1 (min_le_left .. : r ≤ p.ab),
    le 1 2 ((min_le_right ..).trans (min_le_left ..) : r ≤ p.bc),
    le 2 0 ((min_le_right ..).trans (min_le_right ..) : r ≤ p.ca)]

theorem regThreePhase_of_large_pairs (hp : LargePairs p) :
    ∃ x y z, IsThreePhaseEquilibrium (regSolChemPot p) x y z := by
  obtain ⟨b,hb,opt⟩ := optimal_plane p
  choose y hy near touch using corner_contact hb opt
  have interior k := plane_interior hb (hy k) (touch k)
  have pot k := plane_contact hb (interior k) (touch k)
  have rich (k : Fin 3) : 2/3 < y k k := by
    by_contra! small
    have upper (i : Fin 3) : y k i ≤ 2/3 := by
      by_cases e : i=k
      · rwa [e]
      have sum : y k k + y k i ≤ 1 := by
        have h := Finset.sum_le_sum_of_subset_of_nonneg (s := {k,i}) (t := Finset.univ)
          (Finset.subset_univ _) (f := y k) (fun j _ _ => (hy k).1 j)
        simpa [Finset.sum_pair (Ne.symm e),show ∑ j, y k j = 1 from (hy k).2] using h
      linarith [near k]
    have nonpos : plane b (y k) ≤ 0 := by
      rw [plane,potentialDifferential_apply]
      exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg
        (plane_nonpos hb i) ((hy k).1 i)
    exact (regCentralRegion_positive hp (hy k) upper).not_ge ((touch k).symm.trans_le nonpos)
  have inj : Function.Injective y := by
    intro i j e
    by_contra h
    have hi := rich i
    rw [e] at hi
    have le := Finset.sum_le_sum_of_subset_of_nonneg (s := {i,j}) (t := Finset.univ)
      (Finset.subset_univ _) (f := y j) (fun k _ _ => (hy j).1 k)
    rw [Finset.sum_pair h,show ∑ k, y j k = 1 from (hy j).2] at le
    linarith [rich j]
  have pair (i j : Fin 3) (ne : i ≠ j) :
      IsCommonTangentEquilibrium (regSolChemPot p) (y i) (y j) := by
    refine ⟨interior _,interior _,inj.ne ne,fun k => by rw [pot,pot],?_⟩
    intro w hw
    simp only [tpdFromChemPot,pot,mul_sub,Finset.sum_sub_distrib,regSol_euler p hw.1,
      regSolGmix_simplex p hw.2]
    apply sub_nonneg.mpr
    simpa [plane,regularExtension,mul_comm] using hb w (toClosed hw)
  exact ⟨_,_,_,pair 0 1 (by decide),pair 0 2 (by decide),inj.ne (by decide)⟩

theorem regTilted_support_below_center :
    ∃ (a z : Triple), z ∈ OpenSimplex 3 ∧ a 0 ≠ a 1 ∧ Below (.sym (11/4)) a ∧
      plane a z = regSolGmix (.sym (11/4)) z ∧
      plane a nrtlCenter < regSolGmix (.sym (11/4)) nrtlCenter := by
  let r := RegParams.sym (11/4)
  have hd : ∃ (a z : Triple), z ∈ OpenSimplex 3 ∧ a 0 ≠ a 1 ∧ Below r a ∧
      plane a z = regSolGmix r z ∧ plane a nrtlCenter < regSolGmix r nrtlCenter := by
    obtain ⟨w,hw,hm⟩ := (closedCompact 3).exists_isMinOn ⟨_,vertex_in 0⟩
      (f := fun y => regularExtension r y - 4*y 0)
      ((extension_cont r).sub (continuous_const.mul (continuous_apply 0))).continuousOn
    let d := regularExtension r w - 4*w 0
    let c : Triple := ![4+d,d,d]
    have eval (y : Triple) (hy : y ∈ closedComposition 3) : plane c y = 4*y 0+d := by
      have h : ∑ i, y i = 1 := hy.2
      rw [Fin.sum_univ_three] at h
      simp [plane,c,Fin.sum_univ_three]
      linear_combination d*h
    have hc : Below r c := by
      intro y hy
      rw [eval y hy]
      have h : d ≤ regularExtension r y - 4*y 0 := hm hy
      linarith
    have e : plane c w = regularExtension r w := by rw [eval w hw]; unfold d; ring
    have bound : c 0 ≤ 0 := plane_nonpos hc 0
    change 4+d ≤ 0 at bound
    refine ⟨c,w,plane_interior hc hw e,by simp [c],hc,?_,?_⟩
    · rw [regSolGmix_simplex _ hw.2]; exact e
    · rw [eval _ (toClosed center_mem),regSolGmix_simplex _ center_mem.2]
      norm_num [r,nrtlCenter,Fin.sum_univ_three,interaction,RegParams.sym,Real.log_div]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  exact hd
