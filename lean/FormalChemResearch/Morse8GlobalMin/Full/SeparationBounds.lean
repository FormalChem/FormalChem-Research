module

public import FormalChemResearch.Morse8GlobalMin.Full.SeparationChecks

@[expose] public section


namespace Morse8
open MorseSeparationAndTransition
set_option maxHeartbeats 1800000

private theorem one_has : oneZ.has 1 := by norm_num [Fixed.has,fp,oneZ,fixed,unitZ]
private theorem two_has : twoZ.has 2 := by norm_num [Fixed.has,fp,twoZ,fixed,unitZ]
private theorem sigma_has : sigmaZ.has (3/10) := by norm_num [Fixed.has,fp,sigmaZ,fixed,unitZ]
private theorem kappa_has : kappaZ.has (23/24) := by norm_num [Fixed.has,fp,kappaZ,unitZ]

variable {s : Fixed} {r : ℝ}

theorem Fixed.has.square (h : s.has r) : s.square.has (r*r) := by
  refine ⟨?_,(h.mul h).2⟩
  change fp (max 0 (s*s).lo) ≤ r*r
  rcases le_total 0 (s*s).lo with e|e
  · rw [max_eq_right e]; exact (h.mul h).1
  · rw [max_eq_left e,show fp 0 = 0 by simp [fp]]
    exact mul_self_nonneg r

theorem Fixed.has.v (h : s.has r) (hg : s.good = true) : s.v.has (morsePair 3 r) := by
  have hu := (h.u hg).sub one_has
  rw [morsePair,pow_two]
  exact hu.square.sub one_has

theorem Fixed.has.f (h : s.has r) (hg : s.good = true) : s.f.has (forceAt r) :=
  (h.u hg).mul ((h.u hg).sub one_has)

theorem Fixed.has.w (h : s.has r) (hg : s.good = true) : s.w.has (virialAt r) :=
  (h.v hg).add ((sigma_has.mul h).mul (h.f hg))

theorem radial_sound (cover : radialBox.covered radialCheck)
    (hr : 1367/2000 ≤ r) (ht : r ≤ 5) :
    51/50*morsePair 3 (23/24*r)-1/500 ≤ virialAt r := by
  obtain ⟨b,ok,h,_,_⟩ := cover r 0 0 (by
    norm_num [radialBox,Region.has,Fixed.has,fp,unitZ]; exact ⟨hr,ht⟩)
  simp only [radialCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨ha,hb⟩,hl⟩ := ok
  have h₁ : (fixed 1020000000000).has (51/50) := by norm_num [Fixed.has,fixed,fp,unitZ]
  have h₂ : (fixed 2000000000).has (1/500) := by norm_num [Fixed.has,fixed,fp,unitZ]
  have H := (fp_mono hl).trans
    (((h.w ha).sub (h₁.mul ((kappa_has.mul h).v hb))).add h₂).1
  rw [show fp 0 = 0 by simp [fp]] at H
  linarith only [H]

private theorem side_has {b : Region} {x t θ : ℝ} {y : Fixed}
    (hr : b.r.has r) (hx : b.x.has x) (ht : b.t.has t) (hy : y.has θ)
    (hp : 0 ≤ (sqSide b y).lo) :
    (kappaZ*b.r*(sqSide b y).root).has (modelSide r x t θ) := by
  have h : (fixed 210000000000).has (21/100) := by norm_num [Fixed.has,fixed,fp,unitZ]
  exact (kappa_has.mul hr).mul ((((hx.mul hx).sub h).add
    (hy.mul (ht.mul ((two_has.mul hx).add ht)))).root hp)

theorem triangle_sound (cover : triBox.covered triCheck)
    (hr : 1367/2000 ≤ r) (ht : r ≤ 3987/5000)
    {x t : ℝ} (hx : 1 ≤ x) (hm : x ≤ 18/5) (ht₁ : 0 ≤ t) (ht₂ : t ≤ 1) :
    (target:ℝ) < background + bond r + 6*triangleAt r x t := by
  obtain ⟨b,ok,hr',hx',ht'⟩ := cover r x t (by
    norm_num [triBox,Region.has,Fixed.has,fp,unitZ]
    exact ⟨⟨hr,ht⟩,⟨hx,by linarith only [hm]⟩,ht₁,ht₂⟩)
  simp only [triCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨h₀,ha⟩,hd⟩,hl⟩,hh⟩,px,pz,pu,pv,low⟩ := ok
  have hb : (fixed (-17934020224080)).has background :=
    by norm_num [Fixed.has,fixed,fp,unitZ,background]
  have hs : (fixed 6000000000000).has 6 := by norm_num [Fixed.has,fixed,fp,unitZ]
  have hc : (fixed 510000000000).has (51/100) := by norm_num [Fixed.has,fixed,fp,unitZ]
  have hw : (fixed 700000000000).has (7/10) := by norm_num [Fixed.has,fixed,fp,unitZ]
  have hf : (fixed 500000000000).has (1/2) := by norm_num [Fixed.has,fixed,fp,unitZ]
  have h := (one_has.sub (ht'.mul ((two_has.mul hx').add ht'))).mul hf
  have hz := hx'.add ht'
  have he := ((side_has hr' hx' ht' sigma_has pu).v hl).add ((side_has hr' hx' ht' hw pv).v hh)
  have ha' := hr'.mul hx'
  have hd' := hr'.mul hz
  have hg := ((((ha'.w ha).add (hd'.w hd)).add ((h.mul (hx'.inv px)).mul (ha'.f ha))).add
    (((one_has.sub h).mul (hz.inv pz)).mul (hd'.f hd))).sub (hc.mul he)
  have H := ((hb.add ((hr'.w h₀).add (two_has.mul (hr'.f h₀)))).add (hs.mul hg)).1
  have H' : (target:ℝ) < fp _ := lt_of_lt_of_le (show (target:ℝ) <
    fp (-22042900790000 + 1) by norm_num [fp,unitZ,target]) (fp_mono (Int.add_one_le_of_lt low))
  simpa only [bond,triangleAt,div_eq_mul_inv,one_mul] using H'.trans_le H

end Morse8
