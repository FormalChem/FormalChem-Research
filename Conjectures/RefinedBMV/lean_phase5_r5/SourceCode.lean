import PolynomialCode
import DirectProof

namespace RefinedBMV.Phase5R5.Kronecker
noncomputable section
set_option maxHeartbeats 1600000

def evalSeg (s : Seg) : ℤ := s.v * (B:ℤ)^s.k

theorem eval_combine (x y : Seg) : evalSeg (combine x y) = evalSeg x + evalSeg y := by
  have h1 : x.k - min x.k y.k + min x.k y.k = x.k := Nat.sub_add_cancel (min_le_left _ _)
  have h2 : y.k - min x.k y.k + min x.k y.k = y.k := Nat.sub_add_cancel (min_le_right _ _)
  unfold evalSeg combine
  simp only [Nat.pow_eq, Nat.cast_pow, add_mul, mul_assoc, ← pow_add, h1, h2]

theorem eval_unite (l : List Seg) : ((unite l).map evalSeg).sum = (l.map evalSeg).sum := by
  induction l using unite.induct with
  | case1 a b l ih =>
    rw [unite,List.map_cons,List.sum_cons,ih,eval_combine]; simp [add_assoc]
  | case2 l h =>
    rcases l with _ | ⟨x, _ | ⟨y,ys⟩⟩
    · rfl
    · rfl
    · exact (h x y ys rfl).elim

theorem finish_eval (n : ℕ) (l : List Seg) : finish n l = (l.map evalSeg).sum := by
  induction n generalizing l with
  | zero => simp [finish,Nat.pow_eq]; rfl
  | succ n ih => rw [finish,ih,eval_unite]

theorem Sound.add_cap {r : Point} {h j : ℕ} {x y : ℤ} {v u : ℝ}
    (a : Sound B r cap h x v) (b : Sound B r cap j y u) :
    Sound B r cap (h+j) (x+y) (v+u) := .add a b

theorem zero_cap (r : Point) : Sound B r cap 0 0 0 := by
  have hz := sound_const r 0
  simp only [Int.cast_zero,Int.natAbs_zero] at hz
  exact .weaken hz (by simp [Within,origin,cap]) le_rfl

theorem sound_block (r : Point) (p a q b : ℕ) (hp : p ≤ 18) (ha : a ≤ 18)
    (hq : q ≤ 18) (hb : b ≤ 18) (cs : List ℤ) (i : ℕ) (hl : i+cs.length ≤ 13) :
    Sound B r cap (mass cs)
      (horner B cs * (B:ℤ)^(Exponents.mk i p a q b).key)
      (polyVal r.m cs * mon r ⟨i,p,a,q,b⟩) := by
  induction cs generalizing i with
  | nil => simpa [horner,mass,polyVal] using zero_cap r
  | cons c cs ih =>
    rw [List.length_cons] at hl
    have h := (Sound.mono (B:=B) (r:=r) ⟨i,p,a,q,b⟩ c)
    have hw : Within ⟨i,p,a,q,b⟩ cap := by simp only [Within,cap]; omega
    have he := (h.weaken hw le_rfl).add_cap (ih (i+1) (by omega))
    have hk : (Exponents.mk (i+1) p a q b).key = (Exponents.mk i p a q b).key + 1 :=
      by simp only [Exponents.key]; omega
    have hm : mon r ⟨i+1,p,a,q,b⟩ = r.m * mon r ⟨i,p,a,q,b⟩ := by
      unfold mon; rw [pow_succ]; ring
    rw [hk,pow_succ,hm] at he
    rw [mass,horner,show polyVal r.m (c::cs) = (c:ℝ)+r.m*polyVal r.m cs from rfl]
    convert he using 1 <;> ring

theorem sound_list {α : Type} (r : Point) (xs : List α) (h : ℕ)
    (code : α → ℤ) (value : α → ℝ)
    (hc : ∀ x ∈ xs, Sound B r cap h (code x) (value x)) :
    Sound B r cap (xs.length*h) (xs.map code).sum (xs.map value).sum := by
  induction xs with
  | nil => simpa using zero_cap r
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm (_ * _), List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons]
    exact .add (hc x (by simp)) (ih (fun a ha => hc _ (by simp [ha])))

def spectralPoint (M t u : ℝ) : Point :=
  ⟨M,Real.exp t ^ 4,Real.exp ((M+1)*t),Real.exp u ^ 4,Real.exp ((M+1)*u)⟩

theorem axis_eval (M t : ℝ) {a b : ℤ} {k : ℕ} (hx : axisOK k a b = true) :
    (Real.exp t ^ 4)^((b+k).toNat/4) * Real.exp ((M+1)*t)^a.toNat =
      Real.exp t ^ k * Real.exp (((a:ℝ)*(M+1)+b)*t) := by
  simp only [axisOK,Bool.and_eq_true,decide_eq_true_eq, beq_iff_eq] at hx
  have he : 4*((b+k).toNat/4) = (b+k).toNat := by omega
  rw [← pow_mul, he, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ← Real.exp_add, ← Real.exp_add]
  have ea : (a.toNat:ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx.1.1
  have eb : ((b+k).toNat:ℝ) = ((b+k:ℤ):ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx.2.1.1
  rw [ea, eb]; push_cast; congr 1; ring

def xseg (w : ℕ) (y : Strip) (v : Knot × ℕ) : Seg :=
  let A := Nat.pow 2 (w*13)
  let z := y.payload / Nat.pow A v.2 % A
  ⟨13*((v.1.b+12).toNat/4 + 19*v.1.a.toNat),
    (extract w B z : ℤ) - offset w B 13⟩

def yseg (s : AffineSource) (y : Strip) : Seg :=
  ⟨13*19*19*((y.b+4).toNat/4+19*y.a.toNat),
    finish 8 (s.xs.zipIdx.map (xseg s.width y))⟩

def scale (t u : ℝ) := Real.exp t ^ 12 * Real.exp u ^ 4

theorem cell_code (M t u : ℝ) (w : ℕ) (x : Knot) (y : Strip) (i : ℕ)
    (hx : axisOK 12 x.a x.b = true) (hy : axisOK 4 y.a y.b = true) :
    Sound B (spectralPoint M t u) cap (13*2^w)
      (evalSeg (xseg w y (x,i)) * (B:ℤ)^(13*19*19*((y.b+4).toNat/4+19*y.a.toNat)))
      (scale t u * (polyVal M (y.cell w i) * Real.exp (((x.a:ℝ)*(M+1)+x.b)*t)) *
        Real.exp (((y.a:ℝ)*(M+1)+y.b)*u)) := by
  have ex := axis_eval M t (k:=12) hx
  have ey := axis_eval M u (k:=4) hy
  simp only [axisOK, Bool.and_eq_true, decide_eq_true_eq] at hx hy
  have hl (n v : ℕ) : (unpack w n v).length = n := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih => simp only [unpack,List.length_cons,ih]
  have h := sound_block (spectralPoint M t u) ((x.b+12).toNat/4) x.a.toNat
    ((y.b+4).toNat/4) y.a.toNat (by omega) (by omega) (by omega) (by omega)
    (y.cell w i) 0 (by simp [Strip.cell, hl])
  have hm : mass (y.cell w i) ≤ 13*2^w := by unfold Strip.cell; apply unpack_mass
  have h' := h.weaken (e:=cap) (by simp [Within]) hm
  have e1 : evalSeg (xseg w y (x,i)) =
      horner B (y.cell w i) * (B:ℤ)^(13*((x.b+12).toNat/4+19*x.a.toNat)) := by
    simp only [xseg,evalSeg,Strip.cell,spread_correct,extract_eq,Nat.pow_eq,pow_mul]
  have hk : 13*((x.b+12).toNat/4+19*x.a.toNat) + 13*19*19*((y.b+4).toNat/4+19*y.a.toNat) =
      (Exponents.mk 0 ((x.b+12).toNat/4) x.a.toNat ((y.b+4).toNat/4) y.a.toNat).key := by
    simp only [Exponents.key]; omega
  rw [e1,mul_assoc,← pow_add,hk]
  have hev : mon (spectralPoint M t u) ⟨0, (x.b+12).toNat/4,x.a.toNat,(y.b+4).toNat/4,y.a.toNat⟩ =
      (Real.exp t ^ 12 * Real.exp (((x.a:ℝ)*(M+1)+x.b)*t)) *
      (Real.exp u ^ 4 * Real.exp (((y.a:ℝ)*(M+1)+y.b)*u)) := by
    simp only [spectralPoint,mon,pow_zero,one_mul]
    rw [← ex,← ey]; ring
  rw [hev] at h'
  rw [show scale t u * (polyVal M (y.cell w i) * Real.exp (((x.a:ℝ)*(M+1)+x.b)*t)) *
        Real.exp (((y.a:ℝ)*(M+1)+y.b)*u) =
      polyVal M (y.cell w i) * ((Real.exp t ^ 12 * Real.exp (((x.a:ℝ)*(M+1)+x.b)*t)) *
        (Real.exp u ^ 4 * Real.exp (((y.a:ℝ)*(M+1)+y.b)*u))) by unfold scale; ring]
  exact h'

private theorem sum_product {α : Type} (f : α → ℤ) (l : List α) (k : ℤ) :
    (l.map f).sum * k = (l.map (fun x => f x * k)).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [add_mul,ih]

private theorem sum_scale {α : Type} (f : α → ℝ) (l : List α) (a b : ℝ) :
    a * (l.map f).sum * b = (l.map (fun x => a * f x * b)).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [add_mul,mul_add,ih]

theorem packed_sound (s : AffineSource) (M t u : ℝ) (h : axesOK s = true) :
    Sound B (spectralPoint M t u) cap (sourceBound s) (packed s)
      (scale t u * s.value M t u) := by
  simp only [axesOK, Bool.and_eq_true,List.all_eq_true] at h
  let value := fun y : Strip => expSum M (asColumn s.xs (y.cell s.width)) t *
    Real.exp (((y.a:ℝ)*(M+1)+y.b)*u)
  have inner (y : Strip) (hy : y ∈ s.ys) :
      Sound B (spectralPoint M t u) cap (s.xs.length*(13*2^s.width)) (evalSeg (yseg s y))
        (scale t u * value y * 1) := by
    rw [mul_one]
    dsimp only [value, yseg, evalSeg]
    rw [finish_eval, sum_product, ← mul_assoc (scale t u),expSum,sum_scale,asColumn,
      List.map_map,List.map_map]
    have hs := sound_list (spectralPoint M t u) s.xs.zipIdx (13*2^s.width)
      (fun p => evalSeg (xseg s.width y p) *
        (B:ℤ)^(13*19*19*((y.b+4).toNat/4+19*y.a.toNat)))
      (fun p => scale t u * (polyVal M (y.cell s.width p.2) *
        Real.exp (((p.1.a:ℝ)*(M+1)+p.1.b)*t)) * Real.exp (((y.a:ℝ)*(M+1)+y.b)*u))
      (by
        intro ⟨x,i⟩ hi
        exact cell_code M t u _ _ _ _ (h.1 x (by
          simpa using List.mem_map_of_mem (f:=Prod.fst) hi)) (h.2 _ hy))
    rw [List.length_zipIdx] at hs
    exact hs
  have ho := sound_list (spectralPoint M t u) s.ys (s.xs.length*(13*2^s.width))
    (fun y => evalSeg (yseg s y)) (fun y => scale t u * value y * 1) inner
  have e : packed s = finish 8 (s.ys.map (yseg s)) := rfl
  have ev : s.value M t u = (s.ys.map value).sum := by
    rw [AffineSource.value,surface,AffineSource.slices,List.map_map]; rfl
  rw [e,finish_eval,List.map_map,ev,← mul_one (scale t u * _),sum_scale]
  exact ho

theorem identity_eval {s : AffineSource} {p : Formula} (h : identityOK s p = true)
    (M t u : ℝ) : scale t u * s.value M t u = p.eval (spectralPoint M t u) := by
  simp only [identityOK,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq] at h
  exact (packed_sound s M t u h.1.1.1).same p h.1.1.2 h.1.2 h.2

end
end RefinedBMV.Phase5R5.Kronecker
