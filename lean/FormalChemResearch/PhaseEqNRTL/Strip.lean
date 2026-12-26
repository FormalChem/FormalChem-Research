module

public import FormalChemResearch.PhaseEqNRTL.Profile

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

namespace Transverse
open Chemlib.Thermodynamics

private theorem between {f g : ℝ → ℝ} (hd : ∀ t ∈ unit, HasDerivAt f (g t) t)
    {a b : ℝ} (ha : a ∈ unit) (hb : b ∈ unit) (lt : a < b) (eq : f a = f b) :
    ∃ t ∈ unit, a < t ∧ t < b ∧ g t = 0 := by
  have sub : Icc a b ⊆ unit := fun _ h => ⟨ha.1.trans_le h.1,h.2.trans_lt hb.2⟩
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_zero lt
    (fun _ hx => (hd _ (sub hx)).continuousAt.continuousWithinAt) eq
    (fun _ hx => hd _ (sub (Ioo_subset_Icc_self hx)))
  exact ⟨t,sub (Ioo_subset_Icc_self ht),ht.1,ht.2,h⟩

theorem exclude (f : Field) (g b d : ℝ) (hn : ∀ t ∈ unit, 0 ≤ profile f g b d t)
    {x y z : ℝ} (hx : x ∈ unit) (hy : y ∈ unit) (hz : z ∈ unit)
    (xy : x < y) (yz : y < z)
    (ex : profile f g b d x = 0) (ey : profile f g b d y = 0) (ez : profile f g b d z = 0) :
    False := by
  have h := fun t ht => derivatives f g b d (s := t) ht
  have stat (t : ℝ) (ht : t ∈ unit) (eq : profile f g b d t = 0) : first f g b t = 0 := by
    have hm : IsLocalMin (profile f g b d) t := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using eq.trans_le (hn _ hs)
    exact hm.hasDerivAt_eq_zero (h t ht).1
  obtain ⟨t,ht,xt,ty,et⟩ := between (fun u hu => (h u hu).1) hx hy xy (ex.trans ey.symm)
  have step := @between (first f g b) (second f g) (fun u hu => (h u hu).2.1)
  obtain ⟨l,hl,_,lt,el⟩ := step hx ht xt ((stat _ hx ex).trans et.symm)
  obtain ⟨m,hm,tm,my,em⟩ := step ht hy ty (et.trans (stat _ hy ey).symm)
  obtain ⟨r,hr,yr,_,er⟩ := step hy hz yz ((stat _ hy ey).trans (stat _ hz ez).symm)
  obtain ⟨u,hu,_,um,eu⟩ := between (fun s hs => (h s hs).2.2.1) hl hm (lt.trans tm)
    (el.trans em.symm)
  obtain ⟨v,hv,mv,_,ev⟩ := between (fun s hs => (h s hs).2.2.1) hm hr (my.trans yr)
    (em.trans er.symm)
  obtain ⟨w,hw,_,_,ew⟩ := between (fun s hs => (h s hs).2.2.2) hu hv (um.trans mv)
    (eu.trans ev.symm)
  exact (fourth_pos f hw).ne' ew

def point (s q : ℝ) : Triple := ![1-s,s*q,s-s*q]
def mass (w : Triple) := w 1 + w 2

theorem point_mem {s q : ℝ} (hs : s ∈ unit) (hq : q ∈ unit) : point s q ∈ OpenSimplex 3 := by
  constructor
  · intro i; fin_cases i
    · exact sub_pos.mpr hs.2
    · exact mul_pos hs.1 hq.1
    · exact sub_pos.mpr (mul_lt_of_lt_one_right hs.1 hq.2)
  · change ∑ i, point s q i = 1
    simp [point,Fin.sum_univ_three]

def Narrow (p : RegParams) := |p.bc| + |p.ab-p.ca| ≤ 1/4

variable {p : RegParams} (a : Triple) (h : Narrow p)

def fieldOf (a : Triple) (h : Narrow p) : Field :=
  ⟨p.bc,p.ab-p.ca,a 1-a 2-(p.ab-p.ca),h⟩

def gap (p : RegParams) (a w : Triple) := regSolGmix p w - plane a w

theorem section_eq {s q : ℝ} (hs : s ∈ unit) (hq : q ∈ unit) :
    sectionG (fieldOf a h) p.ca (p.ca+a 0-a 2) (-a 0) s q = gap p a (point s q) := by
  rw [gap,regSolGmix_simplex _ (point_mem hs hq).2]
  simp [sectionG,energyQ,binaryRegular,(margules_logCoefficients _ _).1,penalty,
    fieldOf,plane,potentialDifferential_apply,Fin.sum_univ_three,point,interaction
    ]
  rw [show s-s*q = s*(1-q) by ring,Real.log_mul hs.1.ne' hq.1.ne',
    Real.log_mul hs.1.ne' (sub_pos.mpr hq.2).ne']
  ring

theorem on_profile (hn : ∀ w ∈ OpenSimplex 3, 0 ≤ gap p a w) {w : Triple}
    (hw : w ∈ OpenSimplex 3) (eq : gap p a w = 0) :
    mass w ∈ unit ∧ w = point (mass w) (root (fieldOf a h) (mass w)) ∧
    profile (fieldOf a h) p.ca (p.ca+a 0-a 2) (-a 0) (mass w) = 0 := by
  let s := mass w
  let q := w 1 / s
  let f := fieldOf a h
  have norm : ∑ i, w i = 1 := hw.2
  rw [Fin.sum_univ_three] at norm
  have hs : s ∈ unit := ⟨add_pos (hw.1 1) (hw.1 2),by unfold s mass; linarith [hw.1 0]⟩
  have hq : q ∈ unit := ⟨div_pos (hw.1 1) hs.1,(div_lt_one hs.1).mpr
    (lt_add_of_pos_right _ (hw.1 2))⟩
  have repr : w = point s q := by
    have e : s*q = w 1 := mul_div_cancel₀ _ hs.1.ne'
    ext i; fin_cases i
    · change w 0 = 1-s; unfold s mass; linarith
    · exact e.symm
    · change w 2 = s-s*q; rw [e]; unfold s mass; ring
  let F := sectionG f p.ca (p.ca+a 0-a 2) (-a 0) s
  have h0 : F q = 0 := (section_eq a h hs hq).trans (by rw [← repr,eq])
  have hm : IsLocalMin F q := by
    filter_upwards [isOpen_Ioo.mem_nhds hq] with t ht
    exact h0.trans_le ((hn _ (point_mem hs ht)).trans_eq (section_eq a h hs ht).symm)
  have hd : HasDerivAt F (s*(binarySlope 0 q-f.bias)+s^2*(-drive f q)) q := by
    exact (((((dEnergy f hq).const_mul s).const_add (binaryRegular 0 s)).add
      ((dPenalty f p.ca q).const_mul (s^2))).add_const ((p.ca+a 0-a 2)*s)).add_const (-a 0)
  have st := hm.hasDerivAt_eq_zero hd
  unfold binarySlope at st
  have log : Real.log q - Real.log (1-q) = f.bias + s*drive f q := by
    apply mul_left_cancel₀ hs.1.ne'
    linarith
  have er : q = root f s := by
    apply unique f hs
    rw [equation,response,← log,inverse hq,sub_self]
  refine ⟨hs,repr.trans (congrArg (point s) er),?_⟩
  change F (root f s) = 0
  rwa [← er]

structure Contacts (p : RegParams) (a x y z : Triple) : Prop where
  support : ∀ w ∈ OpenSimplex 3, 0 ≤ gap p a w
  left : x ∈ OpenSimplex 3 ∧ gap p a x = 0
  middle : y ∈ OpenSimplex 3 ∧ gap p a y = 0
  right : z ∈ OpenSimplex 3 ∧ gap p a z = 0
  xy : x ≠ y
  yz : y ≠ z
  zx : z ≠ x

theorem no_contacts {x y z : Triple} (c : Contacts p a x y z) (small : Narrow p) : False := by
  let f := fieldOf a small
  have nonneg (s : ℝ) (hs : s ∈ unit) :
      0 ≤ profile f p.ca (p.ca+a 0-a 2) (-a 0) s := by
    unfold profile f
    rw [section_eq a small hs (root_mem _ _)]
    exact c.support _ (point_mem hs (root_mem _ _))
  obtain ⟨hx,px,ex⟩ := on_profile a small c.support c.left.1 c.left.2
  obtain ⟨hy,py,ey⟩ := on_profile a small c.support c.middle.1 c.middle.2
  obtain ⟨hz,pz,ez⟩ := on_profile a small c.support c.right.1 c.right.2
  have xy : mass x ≠ mass y := by intro e; rw [e] at px; exact c.xy (px.trans py.symm)
  have yz : mass y ≠ mass z := by intro e; rw [e] at py; exact c.yz (py.trans pz.symm)
  have zx : mass z ≠ mass x := by intro e; rw [e] at pz; exact c.zx (pz.trans px.symm)
  have elim := @exclude f p.ca (p.ca+a 0-a 2) (-a 0) nonneg
  rcases lt_or_gt_of_ne xy with l|l <;> rcases lt_or_gt_of_ne yz with m|m <;>
    rcases lt_or_gt_of_ne zx with r|r <;> first
    | exact elim hx hy hz l m ex ey ez
    | exact elim hz hx hy r l ez ex ey
    | exact elim hy hz hx m r ey ez ex
    | exact elim hz hy hx m l ez ey ex
    | exact elim hy hx hz l r ey ex ez
    | exact elim hx hz hy r m ex ez ey

end Transverse
