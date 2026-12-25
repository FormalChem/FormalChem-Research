module

public import FormalChemResearch.Morse8GlobalMin.Full.ProjectedMatrix

@[expose] public section


namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition
set_option maxHeartbeats 2200000

variable {N : ℕ}

theorem axes_sum (f : Axis N → ℝ) : (∑ i ∈ axes N, f i) =
    f none + ((∑ e ∈ unorderedPairs N, f (some (false,e))) +
              ∑ e ∈ unorderedPairs N, f (some (true,e))) := by
  rw [axes,Finset.sum_insert (by simp),Finset.sum_image (by
    intro x _ y _ h; exact Option.some.inj h), Finset.sum_product,Fintype.sum_bool,add_comm
      (∑ x ∈ unorderedPairs N, f (some (true,x)))]

noncomputable def coords (q g : EdgePair N → ℝ) : Axis N → ℝ
  | none => 1
  | some (false,e) => q e
  | some (true,e) => g e

noncomputable def MarginalCoeffs.eval (c : MarginalCoeffs) (q g : ℝ) :=
  2*c.q*q + c.qq*q^2 + 2*c.g*g + c.gg*g^2 + 2*c.gq*g*q

private theorem form_eq (d : ProjectedMatrix N) (q g : EdgePair N → ℝ) :
    (∑ i ∈ axes N, ∑ j ∈ axes N, (d.entry i j:ℝ)*coords q g i*coords q g j) =
    d.constant + (∑ e ∈ unorderedPairs N, (d.marginal e).eval (q e) (g e)) +
      2 * ∑ e ∈ unorderedPairs N, ∑ f ∈ unorderedPairs N,
        (forceEntry d.projection e f:ℝ)*g e*q f := by
  have hf : (∑ f ∈ unorderedPairs N, ∑ e ∈ unorderedPairs N,
      (forceEntry d.projection e f:ℝ)*q f*g e) =
      ∑ e ∈ unorderedPairs N, ∑ f ∈ unorderedPairs N,
        (forceEntry d.projection e f:ℝ)*g e*q f := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [axes_sum,ProjectedMatrix.entry,coords,mul_one,Int.cast_add,apply_ite Int.cast,
    Int.cast_zero,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.sum_ite_eq',MarginalCoeffs.eval,pow_two]
  have hi (f : EdgePair N → ℝ) : (∑ e ∈ unorderedPairs N, if e ∈ unorderedPairs N then f e else 0) =
      ∑ e ∈ unorderedPairs N, f e := Finset.sum_congr rfl fun _ he => by simp [he]
  have hm (e : EdgePair N) : ((d.marginal e).gq:ℝ)*q e*g e = ((d.marginal e).gq:ℝ)*g e*q e := by ring
  simp only [hi,hm]
  rw [hf]
  simp only [mul_assoc,← Finset.mul_sum]
  ring

theorem projected_form (d : ProjectedMatrix N) (ok : d.ok = true)
    (X : Config 3 N) (hf : CollisionFree X) (hs : Stationary (morseEnergy 3 3 N) X)
    (hb : ∀ e ∈ unorderedPairs N, |sqDist X e.1 e.2| ≤ 8 ∧ |gamma X e.1 e.2| ≤ 8) :
    -110000000 ≤ (d.constant:ℝ) + ∑ e ∈ unorderedPairs N,
      (d.marginal e).eval (sqDist X e.1 e.2) (gamma X e.1 e.2) := by
  obtain ⟨ha,hb'⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ha,ht⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨hc,hp⟩ := of_decide_eq_true ha
  let q := fun e : EdgePair N => sqDist X e.1 e.2
  let g := fun e : EdgePair N => gamma X e.1 e.2
  have hx (i : Axis N) (hi : i ∈ axes N) : |coords q g i| ≤ 8 := by
    rcases i with _|⟨b,e⟩
    · norm_num [coords]
    · have he : e ∈ unorderedPairs N := by simpa [axes] using hi
      cases b
      · exact (hb e he).1
      · exact (hb e he).2
  have hh := gram_approx_bound (fast_gram hb' hc) hc _ hx
  have hq : 0 ≤ ∑ i ∈ axes N, ∑ j ∈ axes N,
      (d.tensor.block i j:ℝ)*coords q g i*coords q g j := by
    simp only [axes_sum,TensorPack.block,coords,Int.cast_zero,zero_mul,
      Finset.sum_const_zero,zero_add,add_zero]
    exact tensor_nonneg _ ht X
  simp only [ProjectedMatrix.reduced,Int.cast_sub,sub_mul,Finset.sum_sub_distrib] at hh
  have hh := hh.trans (sub_le_self _ hq)
  rw [form_eq] at hh
  unfold q g at hh
  rwa [force_matrix_zero _ hp X hf hs, mul_zero,add_zero] at hh

end Morse8
