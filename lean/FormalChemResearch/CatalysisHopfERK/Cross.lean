module

public import FormalChemResearch.CatalysisHopfERK.Signs

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

namespace Slope
open Filter Topology

structure Path (k : Rates (Fin 18)) (s f : ℝ) (x : ℝ → State) : Prop where
  cont : ∀ u, 0 < u → ContinuousAt x u
  spec : ∀ u, 0 < u → IsPos (x u) ∧ Balance k (x u) ∧ (totals (x u)).1 = s ∧
    (totals (x u)).2.2 = f ∧ x u 1 = u*x u 2

variable {k : Rates (Fin 18)} {s f c u : ℝ} {x : ℝ → State}

theorem Path.unique (p : Path k s f x) (hk : Active k) (hu : 0 < u)
    {y : State} (hy : IsPos y) (hb : Balance k y) (hs : (totals y).1 = s)
    (hf : (totals y).2.2 = f) (hr : y 1 / y 2 = u) : y = x u := by
  obtain ⟨px,bx,sx,fx,rx⟩ := p.spec u hu
  have eq := secant hy px hb bx (hs.trans sx.symm) (hf.trans fx.symm)
    ((div_eq_iff (hy 2).ne').mp hr) rx
  rw [sub_self,zero_mul,zero_mul] at eq
  have e := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (orientation_ne hk (mid_pos hy px)))
  exact ratio_injective hk hy px hb bx
    (Prod.ext (hs.trans sx.symm) (Prod.ext e.symm (hf.trans fx.symm)))
    (hr.trans ((div_eq_iff (px 2).ne').mpr rx).symm)

def level (k : Rates (Fin 18)) (x : ℝ → State) (c t : ℝ) :=
  orientation k (x t)*((totals (x t)).2.1-c)

theorem Path.cross (p : Path k s f x) (hk : Active k) (hu : 0 < u)
    (hc : (totals (x u)).2.1 = c) (hd : (entries k (x u)).det < 0) :
    ∀ᶠ t in 𝓝 u, (u < t → level k x c t < 0) ∧ (t < u → 0 < level k x c t) := by
  obtain ⟨px,bx,sx,fx,rx⟩ := p.spec u hu
  let m := fun t => mid (x u) (x t)
  have hm : m u = x u := by funext i; simp [m,mid]
  have cx := p.cont u hu
  have cm : ContinuousAt m u := by
    apply continuousAt_pi.mpr
    intro i
    unfold m mid
    exact (continuousAt_const.add (continuousAt_pi.mp cx i)).div_const 2
  have co := (orientation_cont k px).comp' cx
  have co' := (orientation_cont k (mid_pos px px)).comp' (f := m) cm
  have cd := (entries_cont k).matrix_det.continuousAt.comp' cm
  have ne := orientation_ne hk px
  have same : ∀ᶠ t in 𝓝 u, 0 < orientation k (x t)*orientation k (m t) :=
    (co.mul co').eventually (lt_mem_nhds (by
      change 0 < orientation k (x u)*orientation k (m u)
      rw [hm]
      exact mul_self_pos.mpr ne))
  have dn : ∀ᶠ t in 𝓝 u, (entries k (m t)).det < 0 :=
    cd.eventually (gt_mem_nhds (by change (entries k (m u)).det < 0; rwa [hm]))
  filter_upwards [same,dn,lt_mem_nhds hu] with t hsign hdet ht
  obtain ⟨py,by',sy,fy,ry⟩ := p.spec t ht
  have e := secant px py bx by' (sx.trans sy.symm) (fx.trans fy.symm) rx ry
  rw [hc] at e
  have eq : orientation k (m t)^2 * level k x c t =
      (orientation k (x t)*orientation k (m t))*((t-u)*(2*x u 2*x t 2/(x u 2+x t 2))*
        (entries k (m t)).det) := by
    unfold m level
    rw [← e]
    ring
  have hp := sq_pos_of_ne_zero (orientation_ne hk (mid_pos px py))
  have a := px 2
  have b := py 2
  have hq : 0 < 2*x u 2*x t 2/(x u 2+x t 2) := by positivity
  constructor
  · intro h
    exact neg_of_mul_neg_right (eq.trans_lt (mul_neg_of_pos_of_neg hsign
      (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr h) hq) hdet))) hp.le
  · intro h
    exact pos_of_mul_pos_right (eq.symm ▸ (mul_pos hsign
      (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (sub_neg.mpr h) hq) hdet))) hp.le


theorem Path.gap (p : Path k s f x) (hk : Active k) {v : ℝ} (hu : 0 < u) (huv : u < v)
    (ha : (totals (x u)).2.1 = c) (da : (entries k (x u)).det < 0)
    (hb : (totals (x v)).2.1 = c) (db : (entries k (x v)).det < 0) :
    ∃ t ∈ Set.Ioo u v, (totals (x t)).2.1 = c := by
  have hv := hu.trans huv
  obtain ⟨a,⟨au,av⟩,ca⟩ := Filter.nonempty_of_mem
    (inter_mem (Ioo_mem_nhdsGT huv) (mem_nhdsWithin_of_mem_nhds (p.cross hk hu ha da)))
  obtain ⟨b,⟨ba,bv⟩,cb⟩ := Filter.nonempty_of_mem
    (inter_mem (Ioo_mem_nhdsLT av) (mem_nhdsWithin_of_mem_nhds (p.cross hk hv hb db)))
  have ct : ContinuousOn (level k x c) (Set.Icc a b) := by
    intro t ht
    have h := (hu.trans au).trans_le ht.1
    have cx := p.cont t h
    have ce : ContinuousAt (fun z : State => (totals z).2.1) (x t) := by
      simp only [totals]
      fun_prop
    exact (((orientation_cont k (p.spec t h).1).comp' cx).mul
      ((ce.comp' cx).sub continuousAt_const)).continuousWithinAt
  obtain ⟨t,⟨ta,tb⟩,ht⟩ := intermediate_value_Ioo ba.le ct ⟨ca.1 au, cb.2 bv⟩
  exact ⟨t,⟨au.trans ta,tb.trans bv⟩,sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left
    (orientation_ne hk (p.spec t ((hu.trans au).trans ta)).1))⟩

end Slope

end CatalysisHopfERK.ERK
