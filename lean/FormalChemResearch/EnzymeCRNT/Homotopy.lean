module

public import FormalChemResearch.EnzymeCRNT.Spectrum

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Set Matrix Polynomial
open scoped Matrix.Norms.Operator

theorem eigenvalue_iff (A : RealMatrix) (s : ℂ) :
    Module.End.HasEigenvalue (complexify A).mulVecLin s ↔ characteristic A s = 0 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_mulVecLin,
    Polynomial.IsRoot,Matrix.eval_charpoly]
  rfl

theorem stable_lower_bound {A : RealMatrix} (h : Hurwitz A) {s : ℂ} (hs : 0 < s.re) :
    s.re^6 ≤ ‖characteristic A s‖ := by
  let p := (complexify A).charpoly
  have hm : p.Monic := Matrix.charpoly_monic _
  have split : p.Splits := IsAlgClosed.splits _
  have hc : p.roots.card = 6 := by
    rw [← split.natDegree_eq_card_roots]
    simp [p]
  have he : characteristic A s = p.eval s := (Matrix.eval_charpoly _ _).symm
  have prodNorm (l : Multiset ℂ) : ‖l.prod‖ = (l.map (fun x => ‖x‖)).prod := by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons a l ih => simp [ih]
  rw [he,split.eval_eq_prod_roots_of_monic hm, prodNorm, Multiset.map_map]
  have hh := Multiset.prod_map_le_prod_map₀ (s := p.roots) (fun _ => s.re)
    (fun z => ‖s-z‖) (fun _ _ => hs.le) (by
      intro z hz
      have he' := (mem_roots hm.ne_zero).mp hz
      have hr := h z ((eigenvalue_iff A z).mp
        ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr (by
          rw [Matrix.charpoly_mulVecLin]; exact he')))
      exact le_trans (by rw [Complex.sub_re]; linarith : s.re ≤ (s-z).re)
        (Complex.re_le_norm _))
  simpa [hc,Function.comp_def,pow_succ,mul_assoc] using hh

theorem characteristic_continuous {X : Type} [TopologicalSpace X] {A : X → RealMatrix}
    {s : X → ℂ} (ha : Continuous A) (hs : Continuous s) :
    Continuous (fun x => characteristic (A x) (s x)) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [Matrix.sub_apply,Matrix.scalar_apply,Matrix.diagonal_apply,complexify,Matrix.map_apply]
  split <;> fun_prop

theorem hurwitz_path {X : Type} [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]
    {A : X → RealMatrix} (ha : Continuous A) (h : ∃ x, Hurwitz (A x))
    (hn : ∀ x s, (s : ℂ).re = 0 → characteristic (A x) s ≠ 0) : ∀ x, Hurwitz (A x) := by
  let U := {x | Hurwitz (A x)}
  have closed : IsClosed U := by
    have eq : U = ⋂ s : ℂ, ⋂ (_ : 0 < s.re), {x | s.re^6 ≤ ‖characteristic (A x) s‖} := by
      ext x
      simp only [mem_iInter,mem_ofPred_eq,U]
      constructor
      · exact fun hx _ hs => stable_lower_bound hx hs
      intro hx s he
      by_contra! hs
      rcases hs.eq_or_lt with e | e
      · exact hn x s e.symm he
      · have hh := hx s e
        rw [he,norm_zero] at hh
        exact (pow_pos e 6).not_ge hh
    rw [eq]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (characteristic_continuous ha continuous_const).norm
  have cA : Continuous (fun x => complexify (A x)) := by
    apply continuous_matrix
    intro i j
    simp only [complexify,Matrix.map_apply]
    fun_prop
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image cA.norm.continuousOn
  let K := Metric.closedBall (0 : ℂ) M ∩ {s : ℂ | 0 ≤ s.re}
  have ck : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  have op : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    let V := {p : X × ℂ | characteristic (A p.1) p.2 ≠ 0}
    have ov : IsOpen V := isOpen_ne_fun
      (characteristic_continuous (ha.comp continuous_fst) continuous_snd) continuous_const
    have sub : {x} ×ˢ K ⊆ V := by
      rintro ⟨y,s⟩ ⟨e,_,hs⟩
      change y = x at e
      subst y
      exact fun he => (show Hurwitz (A x) from hx) s he |>.not_ge hs
    obtain ⟨W,Z,ow,_,hw,hz,hsub⟩ := generalized_tube_lemma isCompact_singleton ck ov sub
    apply Filter.mem_of_superset (ow.mem_nhds (hw (mem_singleton x)))
    intro y hy s he
    by_contra! hs
    have hm : s ∈ spectrum ℂ (complexify (A y)) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly,Polynomial.IsRoot,Matrix.eval_charpoly]
      exact he
    have hk : s ∈ K := by
      refine ⟨Metric.mem_closedBall.mpr ?_,hs⟩
      rw [dist_zero_right]
      exact (spectrum.norm_le_norm_of_mem hm).trans (hM (mem_image_of_mem _ (mem_univ y)))
    exact hsub (show (y,s) ∈ W ×ˢ Z from ⟨hy,hz hk⟩) he
  exact fun x => show x ∈ U by rw [IsClopen.eq_univ ⟨closed,op⟩ h]; trivial

theorem hurwitz_of_no_imaginary
    (hn : ∀ p : Params, p.Positive → 0 < (G_red p).det →
      ∀ s : ℂ, s.re = 0 → s ≠ 0 → characteristic (G_red p) s ≠ 0)
    {p : Params} (hp : p.Positive) (hd : 0 < (G_red p).det) : Hurwitz (G_red p) := by
  let A := fun t : Icc (0 : ℝ) 1 => G_red (scaleV6 p t.val)
  have ca : Continuous A := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A,G_red,scaleV6] <;> fun_prop
  have h₀ : Hurwitz (A ⟨0,left_mem_Icc.mpr zero_le_one⟩) := by
    simpa [A,scaleV6] using vassena_v6_zero_hurwitz_stable hp
  have hpath (t : Icc (0 : ℝ) 1) (s : ℂ) (hs : s.re = 0) :
      characteristic (A t) s ≠ 0 := by
    rcases t.2.1.eq_or_lt with e | h
    · have ht : t = ⟨0,left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext e.symm
      subst t
      exact fun he => (h₀ s he).ne hs
    have ht := homotopy_det_pos hp hd t.2
    have hp' : (scaleV6 p t).Positive := by
      obtain ⟨a,b,d,c,e,g,f,l,u,w,v,z,r,x,y,q⟩ := hp
      exact ⟨a,b,d,c,e,g,f,l,u,w,v,mul_pos h z,r,x,y,q⟩
    by_cases e : s = 0
    · subst s
      have hh : (complexify (A t)).det ≠ 0 := by
        change ((algebraMap ℝ ℂ).mapMatrix (A t)).det ≠ 0
        rw [← RingHom.map_det]
        exact (_root_.map_ne_zero (algebraMap ℝ ℂ)).mpr ht.ne'
      simpa [characteristic,Matrix.det_neg] using hh
    · exact hn _ hp' ht s hs e
  simpa [A,scaleV6] using hurwitz_path ca ⟨_,h₀⟩ hpath ⟨1,right_mem_Icc.mpr zero_le_one⟩
