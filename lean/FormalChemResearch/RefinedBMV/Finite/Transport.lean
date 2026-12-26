module

public import FormalChemResearch.RefinedBMV.Finite.Checker

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Finite
open Radix Clearing
noncomputable section

def edges (q : Fin 4) (a b c s v z : ℝ) :=
  match q with
  | 0 => stair (a*(s+v)) (b*v) (c*z)
  | 1 => stair (a*v) (b*(s+v)) (c*z)
  | 2 => (b*v+c*z,a*s+b*v+c*z,c*z)
  | 3 => (c*z,a*s+b*v+c*z,b*v+c*z)

def factors (q : Fin 4) (N b c y : ℝ) :=
  let l := b-1
  let m := b*(c-1)
  match q with
  | 0 => (l*N*y,m*N*y,b*c)
  | 1 => (l*N*y,m*N*y,b*c)
  | 2 => (l*m*y,m*(b*c-1)*y,(b*c-1)^2)
  | 3 => (m,l,l)

def target (q : Fin 4) (i : Fin 6) (w : Weight) (a b c s v z : ℝ) :=
  let t := edges q a b c s v z
  row (scale w t.1 t.2.1 t.2.2) i

def Identity (g : Sheet) (q : Fin 4) (i : Fin 6) :=
  ∀ (w : Weight) (a b c s v z : ℝ),
    target q i w a b c (s*(v+z)) v z = interpret g w a b c s v z

open Filter Topology in
theorem unlift (q : Fin 4) (i : Fin 6) (w : Weight) (a b c s v z : ℝ)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (h : ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → 0 ≤ target q i w a b c (t*(u+z)) u z) :
    0 ≤ target q i w a b c s v z := by
  have hc : Continuous (fun u => target q i w a b c s u z) := by
    fin_cases q <;> fin_cases i <;> simp only [target,edges,stair,row,scale] <;> fun_prop
  apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi v)))
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hp : 0 < u := hv.trans_lt hu
  simpa only [div_mul_cancel₀ _ (show u+z ≠ 0 by positivity)] using
    h (s/(u+z)) u (by positivity) hp.le

theorem transport (g : Gaps) (q : Fin 4) (s v z : ℝ) (hs : 0 ≤ s) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    ∃ t u r : ℝ, 0 ≤ t ∧ 0 ≤ u ∧ 0 ≤ r ∧ chart g (q.castLE (by decide)) s v z =
      let e := factors q g.n g.b g.c g.y
      edges q e.1 e.2.1 e.2.2 t u r := by
  fin_cases q
  · exact ⟨s,v,z,hs,hv,hz,rfl⟩
  · exact ⟨s,v,z,hs,hv,hz,rfl⟩
  · have ha := sub_pos.mpr g.hb
    have hb := sub_pos.mpr g.hc
    have hc : 0 < g.b := by linarith
    have he : 0 < g.b*g.c-1 := by nlinarith
    refine ⟨s/(g.b-1),v/(g.b*g.c-1),z/(g.b*g.c-1),by positivity,by positivity,by positivity,?_⟩
    simp [chart,coordinates,edges,factors]
    field_simp
    simp
  · exact ⟨s,v,z,hs,hv,hz,rfl⟩

def args (f : Format) (n : ℕ) (q : Fin 4) :=
  let r := plus (atom f 1 0 0) (atom f 1 1 0)
  let z := plus (atom f 1 0 0) (atom f 1 0 1)
  let b := power f r 5
  let c := power f z 5
  let y := power f z n
  let l := plus b (atom f (-1) 0 0)
  let m := times b (plus c (atom f (-1) 0 0))
  let e := plus (times b c) (atom f (-1) 0 0)
  let base := (times (times l (atom f n 0 0)) y,times (times m (atom f n 0 0)) y,times b c)
  match q with
  | 0 => base
  | 1 => base
  | 2 => (times (times l m) y,times (times m e) y,power f e 2)
  | 3 => (m,l,l)

theorem args_rep (f : Format) (n : ℕ) (q : Fin 4) (r z : ℝ) :
    let P := args f n q
    let a := factors q n (r^5) (z^5) (z^n)
    Represents f P.1 (r-1) (z-1) a.1 ∧ Represents f P.2.1 (r-1) (z-1) a.2.1 ∧
      Represents f P.2.2 (r-1) (z-1) a.2.2 := by
  have k (c : ℤ) : Represents f (atom f c 0 0) (r-1) (z-1) c := by
    simpa using atom_rep f (r-1) (z-1) c 0 0
  have hr : Represents f (plus (atom f 1 0 0) (atom f 1 1 0)) (r-1) (z-1) r := by
    simpa using (k 1).add (atom_rep f (r-1) (z-1) 1 1 0)
  have hz : Represents f (plus (atom f 1 0 0) (atom f 1 0 1)) (r-1) (z-1) z := by
    simpa using (k 1).add (atom_rep f (r-1) (z-1) 1 0 1)
  have l := (hr.pow 5).add (k (-1))
  have m := (hr.pow 5).mul ((hz.pow 5).add (k (-1)))
  have u := ((hr.pow 5).mul (hz.pow 5)).add (k (-1))
  have p := (l.mul (k n)).mul (hz.pow n)
  have t := (m.mul (k n)).mul (hz.pow n)
  simp only [Int.cast_neg,Int.cast_one,Int.cast_natCast,← sub_eq_add_neg] at l m u p t
  fin_cases q
  · exact ⟨p,t,(hr.pow 5).mul (hz.pow 5)⟩
  · exact ⟨p,t,(hr.pow 5).mul (hz.pow 5)⟩
  · exact ⟨(l.mul m).mul (hz.pow n),(m.mul u).mul (hz.pow n),u.pow 2⟩
  · exact ⟨m,l,l⟩

def certify (g : Sheet) (q : Fin 4) (n : ℕ) (f : Format) (d e : ℕ) :=
  let p := args f n q
  check f (orderCode f n) p.1 p.2.1 p.2.2 g d e

theorem certify_sound {q : Fin 4} {i : Fin 6} {g : Sheet} (h : Identity g q i)
    {n d e : ℕ} {f : Format} (hc : certify g q n f d e = true) :
    ClearedBound n (q.castLE (by decide)) i := by
  intro hn r z hr hz s v w hs hv hw
  dsimp only
  rw [row_unscaled]
  apply mul_nonneg (by positivity)
  obtain ⟨t,v₁,w₁,ht,hv₁,hw₁,et⟩ := transport (gaps hn hr hz) q s v w hs hv hw
  rw [et]
  apply unlift q i _ _ _ _ _ _ _ ht hv₁ hw₁
  intro j u hj hu
  rw [h]
  obtain ⟨ha,hb,he⟩ := args_rep f n q r z
  have hp := check_sound (order_rep f (r-1) (z-1) n) (by linarith) (by linarith)
    ha hb he hc hj hu hw₁
  rw [add_sub_cancel,add_sub_cancel] at hp
  exact hp

end
end FormalChemResearch.RefinedBMV.Finite
