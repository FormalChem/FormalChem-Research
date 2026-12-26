module

public import FormalChemResearch.LowerEndotacticPersistence.Model

/-! The affine certificate of Result 149, via induction on the number of coordinates.
At each level the constant slope is cheap. Joining two overlapping levels adds a
power penalty to the lower family. Its exponent lies strictly inside the overlap. -/
@[expose] public section
noncomputable section
namespace LowerEndotacticPersistence.Affine
open Filter Set Topology
open scoped Classical
abbrev Vec (n : ℕ) := Fin n → ℝ
structure Plane (n : ℕ) where
  r : Vec n
  c : ℝ → ℝ

variable {n : ℕ}
def Plane.eval (L : Plane n) (h : ℝ) (p : Vec n) :=
  (∑ i, L.r i * h ^ p i) + L.c h

def Active (A : Finset (Plane n)) (h : ℝ) (p : Vec n) (L : Plane n) :=
  ∀ K ∈ A, L.eval h p ≤ K.eval h p

def Good (E : Vec n → ℝ) (A : Finset (Plane n)) (h : ℝ) (p : Vec n) :=
  ∀ L ∈ A, Active A h p L → ∀ i, |p i - L.r i| < E L.r

def Low (p : Vec n) (t : ℝ) := (∀ i, t ≤ p i) ∧ ∃ i, p i = t

/-- The last level is at b. Its constant plane allows extension to a higher level. -/
structure Patch (E : Vec n → ℝ) (a b : ℝ) where
  A : Finset (Plane n)
  left : ℝ
  right : ℝ
  lt : left < a
  gt : b < right
  bounds : ∀ L ∈ A, (∀ i, L.r i ∈ Icc a 1) ∧ ∃ i, L.r i ≤ b
  zero : ∃ L ∈ A, ∀ h, L.c h = 0
  valid : ∀ᶠ h : ℝ in 𝓝[>] 0,
    (∀ L ∈ A, 0 ≤ L.c h) ∧
    (∃ L ∈ A, L.r = (fun _ => a) ∧ L.c h ≤ h ^ (a + (right - b))) ∧
    (∃ L ∈ A, L.r = (fun _ => b) ∧ L.c h ≤ h ^ right) ∧
    ∀ p t, Low p t → (∀ i, p i ≤ 1) → t ∈ Ioo left right → Good E A h p

theorem smallPower {x y c : ℝ} (hxy : x < y) (hc : 0 < c) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, h ^ y < c * h ^ x := by
  have lim : Tendsto (fun h : ℝ => h ^ (y-x)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (sub_pos.mpr hxy).ne'] using
      (Real.continuousAt_rpow_const (x := (0 : ℝ)) (q := y-x)
        (Or.inr (sub_nonneg.mpr hxy.le))).continuousWithinAt (s := Ioi 0) |>.tendsto
  filter_upwards [lim.eventually_lt_const hc, self_mem_nhdsWithin] with h hh hp
  have hpos : 0 < h := hp
  rwa [Real.rpow_sub hpos, div_lt_iff₀ (Real.rpow_pos_of_pos hpos _)] at hh

variable {E : Vec n → ℝ} {a b u : ℝ}

def raise (s : ℝ) (L : Plane n) : Plane n := ⟨L.r, fun h => L.c h + h ^ s⟩

theorem join (P : Patch E a b) (Q : Patch E u u) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbu : b < u)
    (hov : Q.left < P.right) : Nonempty (Patch E a u) := by
  obtain ⟨s, hs, hs'⟩ := exists_between (show max b Q.left < min u P.right from
    max_lt (lt_min hbu P.gt) (lt_min Q.lt hov))
  obtain ⟨bs, ls⟩ := max_lt_iff.mp hs
  obtain ⟨su, sr⟩ := lt_min_iff.mp hs'
  obtain ⟨v, lv, vs⟩ := exists_between ls
  obtain ⟨w, sw, wr⟩ := exists_between sr
  obtain ⟨δ, d0, hd⟩ := exists_between (lt_min (sub_pos.mpr Q.gt)
    (lt_min (sub_pos.mpr bs) (sub_pos.mpr P.gt)))
  simp only [lt_min_iff] at hd
  let A := P.A.image (raise s) ∪ Q.A
  have mem (L) (hL : L ∈ P.A) : raise s L ∈ A :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hL)
  have sub : Q.A ⊆ A := Finset.subset_union_right
  obtain ⟨Z,hZ,hz⟩ := Q.zero
  refine ⟨⟨A,P.left,u+δ,P.lt,by linarith,?_,⟨Z,sub hZ,hz⟩,?_⟩⟩
  · intro L hL
    rcases Finset.mem_union.mp hL with h | h
    · obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨i,hi⟩ := (P.bounds K hK).2
      exact ⟨(P.bounds K hK).1,i,hi.trans hbu.le⟩
    · exact ⟨fun i => ⟨(hab.trans hbu.le).trans ((Q.bounds L h).1 i).1,
        ((Q.bounds L h).1 i).2⟩,(Q.bounds L h).2⟩
  filter_upwards [P.valid,Q.valid,self_mem_nhdsWithin,
    (show ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1 from nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)),
    smallPower (show a + (u+δ-u) < a + (P.right-b) by linarith) (by norm_num : (0:ℝ)<1/2),
    smallPower (show a + (u+δ-u) < s by linarith) (by norm_num : (0:ℝ)<1/2),
    smallPower vs (show 0 < (u-b)/2 by linarith),
    smallPower sw (show 0 < 1 / ((n:ℝ)+1) by positivity)] with h hp hq hh h1 hA hB hC hD
  have h0 : 0 < h := hh
  obtain ⟨pn,⟨X,hX,xr,xc⟩,⟨Y,hY,yr,yc⟩,pg⟩ := hp
  obtain ⟨qn,_,⟨U,hU,ur,uc⟩,qg⟩ := hq
  refine ⟨?_, ⟨raise s X,mem X hX,xr,?_⟩, ⟨U,sub hU,ur,uc.trans
    (Real.rpow_le_rpow_of_exponent_ge h0 h1.le (by linarith))⟩, ?_⟩
  · intro L hL
    rcases Finset.mem_union.mp hL with hL | hL
    · obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hL
      exact add_nonneg (pn K hK) (Real.rpow_pos_of_pos h0 _).le
    exact qn L hL
  · change X.c h + h ^ s ≤ _
    linarith
  intro p t ht htop ht' L hL act
  obtain ⟨i,hi⟩ := ht.2
  have pos (j) : 0 < h ^ p j := Real.rpow_pos_of_pos h0 _
  rcases Finset.mem_union.mp hL with hL | hL
  · obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hL
    have tr : t < P.right := by
      by_contra! bad
      have ub : (∑ j, Z.r j * h ^ p j) ≤ ∑ _ : Fin n, h ^ w := by
        apply Finset.sum_le_sum
        intro j _
        exact (mul_le_of_le_one_left (pos j).le ((Q.bounds Z hZ).1 j).2).trans
          (Real.rpow_le_rpow_of_exponent_ge h0 h1.le (wr.le.trans (bad.trans (ht.1 j))))
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ub
      have lb := Finset.sum_nonneg (s := Finset.univ) fun j _ =>
        mul_nonneg (ha0.trans ((P.bounds K hK).1 j).1) (pos j).le
      have ha := act Z (sub hZ)
      simp only [Plane.eval,raise,hz] at ha
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at hD
      nlinarith [pn K hK, Real.rpow_pos_of_pos h0 w]
    apply pg p t ht htop ⟨ht'.1,tr⟩ K hK
    intro J hJ
    have ha := act _ (mem J hJ)
    simp only [Plane.eval,raise] at ha ⊢
    linarith
  · have tl : Q.left < t := by
      by_contra! bad
      have lb : (u-b) * h ^ v ≤ ∑ j, (L.r j - b) * h ^ p j := by
        refine le_trans ?_ (Finset.single_le_sum (f := fun j => (L.r j - b) * h ^ p j)
          (fun j _ => mul_nonneg (sub_nonneg.mpr (hbu.le.trans ((Q.bounds L hL).1 j).1))
            (pos j).le) (Finset.mem_univ i))
        rw [hi]
        exact mul_le_mul (sub_le_sub ((Q.bounds L hL).1 i).1 le_rfl)
          (Real.rpow_le_rpow_of_exponent_ge h0 h1.le (bad.trans lv.le))
          (Real.rpow_pos_of_pos h0 _).le (sub_nonneg.mpr (hbu.le.trans ((Q.bounds L hL).1 i).1))
      simp only [sub_mul,Finset.sum_sub_distrib] at lb
      have ha := act _ (mem Y hY)
      simp only [Plane.eval,raise,yr] at ha
      linarith [qn L hL,Real.rpow_le_rpow_of_exponent_ge h0 h1.le sr.le]
    exact qg p t ht htop ⟨tl,by linarith [ht'.2]⟩ L hL fun J hJ => act J (sub hJ)


theorem chain (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (step : ∀ t ∈ Icc a 1, Nonempty (Patch E t t)) : Nonempty (Patch E a 1) := by
  let S := {t ∈ Icc a 1 | Nonempty (Patch E a t)}
  have haS : a ∈ S := ⟨⟨le_rfl,ha1⟩,step a ⟨le_rfl,ha1⟩⟩
  have bd : ∀ x ∈ S, x ≤ 1 := fun _ h => h.1.2
  let s := sSup S
  have as' : a ≤ s := le_csSup ⟨1,bd⟩ haS
  have s1 : s ≤ 1 := csSup_le ⟨a,haS⟩ bd
  have mem : s ∈ S := by
    obtain ⟨Q⟩ := step s ⟨as',s1⟩
    obtain ⟨b,hb,lt⟩ := exists_lt_of_lt_csSup (s := S) ⟨a,haS⟩ Q.lt
    rcases (le_csSup (show BddAbove S from ⟨1,bd⟩) hb).eq_or_lt with he | h
    · change b = s at he; exact he ▸ hb
    obtain ⟨P⟩ := hb.2
    exact ⟨⟨as',s1⟩,join P Q ha hb.1.1 h (lt.trans P.gt)⟩
  rcases s1.eq_or_lt with he | h
  · exact he ▸ mem.2
  obtain ⟨P⟩ := mem.2
  obtain ⟨u,hu,h'⟩ := exists_between (lt_min h P.gt)
  obtain ⟨u1,ur⟩ := lt_min_iff.mp h'
  have hi : u ∈ Icc a 1 := ⟨as'.trans hu.le,u1.le⟩
  obtain ⟨Q⟩ := step u hi
  exact (hu.not_ge (le_csSup (show BddAbove S from ⟨1,bd⟩)
    (show u ∈ S from ⟨hi,join P Q ha as' hu (Q.lt.trans ur)⟩))).elim

end LowerEndotacticPersistence.Affine
