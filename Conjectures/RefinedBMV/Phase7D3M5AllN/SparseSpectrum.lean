import AllSupport

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 1800000

variable {B n h : ℕ} {f : ℕ → ℝ} {z : ℤ} {v : ℝ}

private theorem extend (e : Expansion B f n h z v) {m : ℕ} (hm : n ≤ m) :
    Expansion B f m h z v := by
  induction e with
  | zero => exact .zero
  | mono a i hi => exact .mono a i (hi.trans_le hm)
  | add _ _ ih jh => exact .add ih jh
  | bound _ hh ih => exact .bound ih hh

private theorem raw_bound (e : Expansion B f n h z v) (hb : 2*h < B) :
    2*z.natAbs < B^n := by
  induction n generalizing f z v with
  | zero =>
    have hz : z = 0 := by
      clear hb
      induction e with
      | zero => rfl
      | mono _ _ hk => omega
      | add _ _ ih jh => rw [ih,jh,add_zero]
      | bound _ _ ih => exact ih
    simp [hz]
  | succ n ih =>
    obtain ⟨c,q,t,hc,he,_,ht⟩ := e.pop
    have hu := ih ht
    subst z
    have hl := Int.natAbs_add_le c (B*q)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hl
    have hm := Nat.mul_le_mul_left B hu
    rw [pow_succ']
    rw [Nat.mul_succ,Nat.mul_left_comm B 2] at hm
    omega

private theorem divide (e : Expansion B f (n+n) h z v) :
    ∃ a b l r, z = a + (B^n:ℕ)*b ∧ v = l+r ∧
      Expansion B f n h a l ∧ Expansion B (fun i => f (i+n)) n h b r := by
  induction e with
  | zero => exact ⟨0,0,0,0,by simp,by simp,.zero,.zero⟩
  | mono c i hi =>
    by_cases hl : i < n
    · exact ⟨c*(B:ℤ)^i,0,c*f i,0,by simp,by simp,.mono c i hl,.bound .zero (Nat.zero_le _)⟩
    let j := i-n
    have he : i = j+n := by unfold j; omega
    have hu : j < n := by omega
    rw [he, pow_add]
    exact ⟨0,c*(B:ℤ)^j,0,c*f (j+n),by push_cast; ring,by simp,.bound .zero (Nat.zero_le _),.mono c j hu⟩
  | add _ _ ih jh =>
    obtain ⟨a,b,l,r,rfl,rfl,ha,hb⟩ := ih
    obtain ⟨c,d,s,t,rfl,rfl,hc,hd⟩ := jh
    exact ⟨a+c,b+d,l+s,r+t,by ring,by ring,.add ha hc,.add hb hd⟩
  | bound _ hh ih =>
    obtain ⟨a,b,l,r,e,g,ha,hb⟩ := ih
    exact ⟨a,b,l,r,e,g,.bound ha hh,.bound hb hh⟩

private theorem split_half (e : Expansion B f (n+n) h z v) (hb : 2*h < B) :
    ∃ l r, v = l+r ∧ Expansion B f n h (z.bmod (B^n)) l ∧
      Expansion B (fun i => f (i+n)) n h (z.bdiv (B^n)) r := by
  obtain ⟨a,b,l,r,he,hv,hl,hr⟩ := divide e
  have hp : 0 < B^n := pow_pos (by omega) _
  have ha : z.bmod (B^n) = a := by
    have hh := raw_bound hl hb
    rw [Int.bmod_eq_iff hp]
    refine ⟨by omega, by omega, -b, ?_⟩
    rw [he]; ring
  have hq : z.bdiv (B^n) = b := by
    have he' := Int.bmod_add_bdiv z (B^n)
    rw [ha] at he'
    have ht := he'.trans he
    exact mul_left_cancel₀ (by exact_mod_cast hp.ne' : (↑(B^n:ℕ):ℤ) ≠ 0)
      (add_left_cancel ht)
  exact ⟨l,r,hv,ha.symm ▸ hl,hq.symm ▸ hr⟩

/-- Split balanced digits in halves. A zero subword accounts for the
entire interval of missing coefficients without visiting its leaves. -/
def unpack (B : ℕ) : ℕ → ℕ → ℤ → List (ℕ × ℤ)
  | 0, i, z => if z == 0 then [] else [(i,z)]
  | k+1, i, z =>
    if z == 0 then [] else
      let m := 2^k
      let b := B^m
      unpack B k i (z.bmod b) ++ unpack B k (i+m) (z.bdiv b)

theorem unpack_eq {k i : ℕ}
    (e : Expansion B (fun a => f (i+a)) (2^k) h z v) (hb : 2*h < B) :
    ((unpack B k i z).map fun a => (a.2:ℝ)*f a.1).sum = v := by
  induction k generalizing i v z with
  | zero =>
    have he : v = (z:ℝ)*f i := by
      clear hb
      change Expansion B _ 1 _ _ _ at e
      induction e with
      | zero => simp
      | mono c j hj =>
        have : j = 0 := by omega
        subst j
        simp
      | add _ _ ih jh => rw [ih,jh,Int.cast_add,add_mul]
      | bound _ _ ih => exact ih
    rw [he,unpack]
    split <;> simp_all
  | succ k ih =>
    rw [unpack]
    split
    next hz =>
      rw [e.unique (by omega) (beq_iff_eq.mp hz)]
      rfl
    rw [pow_succ, mul_two] at e
    obtain ⟨l,r,hv,hl,hr⟩ := split_half e hb
    have h' : (fun x : ℕ => f (i+(x+2^k))) = (fun x => f (i+2^k+x)) := by
      funext x
      congr 1
      omega
    rw [h'] at hr
    rw [List.map_append, List.sum_append, ih hl, ih hr, hv]

def spectrumList (q : Chart) (k : BoundaryIndex) : List (ℕ × ℤ) :=
  unpack radix 23 0 ((Symbolic.row q (number k)).run radix).raw

theorem spectrumList_eq (q : Chart) (k : BoundaryIndex) (r : Values) (g : ℝ × ℝ → ℝ) :
    ((spectrumList q k).map fun a => (a.2:ℝ)*probe r g a.1).sum =
      observe g (source q k r.n r.s r.v r.w) := by
  have h := support q k
  simp only [Axes.check, Bool.and_eq_true, decide_eq_true_eq] at h
  have he := ((Symbolic.row q (number k)).valid radix r h.1.1.1.1).expand h.1.1.1.2 g
  have hh := extend he (by decide : size ≤ 2^23)
  rw [← Symbolic.eval_row]
  apply unpack_eq (f:=probe r g)
  · simpa only [zero_add] using hh
  · have hl := h.1.1.2
    have : 4*bias ≤ radix := by decide
    omega

end RefinedBMV.Phase7H.Newton.Code
