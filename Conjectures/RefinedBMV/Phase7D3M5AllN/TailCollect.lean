import TailPlan
import ResidualCheck

namespace RefinedBMV.Phase7H.Newton.Sweep
open Code Tile
set_option maxHeartbeats 2000000

def binAt (i : ℕ) (z : ℤ) (m : ℕ) : ℤ := if i == m then z else 0

def aggregate (l : Stream) (m : ℕ) := (l.map fun p => binAt p.1 p.2 m).sum

def Represents (B : ℕ) (M a b c : ℝ) (d h : ℕ) (l : Stream) (u : ℝ) :=
  ∃ v, (∀ m, Bound B M d h (aggregate l m) (v m)) ∧ form v a b c = u

variable {B d h j : ℕ} {M a b c u w : ℝ} {l r : Stream}

theorem Represents.empty : Represents B M a b c d h [] 0 := by
  refine ⟨fun _ => 0,fun m => ?_,by simp [form]⟩
  simpa [aggregate] using (Bound.const (B:=B) (M:=M) 0).weaken (Nat.zero_le d) (Nat.zero_le h)

theorem Represents.append (hx : Represents B M a b c d h l u)
    (hy : Represents B M a b c d j r w) :
    Represents B M a b c d (h+j) (l++r) (u+w) := by
  obtain ⟨v,hv,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := hy
  refine ⟨fun m => v m + y m,fun m => ?_,?_⟩
  · simpa only [aggregate,List.map_append,List.sum_append] using (hv m).add (hy m)
  unfold form
  generalize keys = ks
  induction ks with
  | nil => simp
  | cons m ks ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem Represents.one {i : ℕ} {z : ℤ} (hi : i/6+i%6 ≤ 5) (hz : Bound B M d h z u) :
    Represents B M a b c d h [(i,z)] (u * gap ⟨0,a,b,c⟩ i) := by
  refine ⟨fun m => if i = m then u else 0,fun m => ?_,?_⟩
  · simp only [aggregate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      binAt,beq_iff_eq]
    split
    · exact hz
    · simpa using (Bound.const (B:=B) (M:=M) 0).weaken (Nat.zero_le d) (Nat.zero_le h)
  have hk : i ∈ keys := by simp only [keys,List.mem_cons,List.not_mem_nil]; omega
  have hn : keys.Nodup := by decide
  unfold form
  rw [← List.sum_toFinset _ hn]
  rw [Finset.sum_eq_single_of_mem i (List.mem_toFinset.mpr hk)]
  · simp
  · intro m _ hm; simp [Ne.symm hm]

def codeOf (p : Powers) := 6*p.s+p.v

def deductions (ds : List Donor) (i j : ℕ) := (ds.flatMap (move i j)).map Entry.neg

def encodeCharge (f : Format) (l : List Entry) : Stream :=
  l.map fun e => (codeOf e.powers,(e.coeff.run f).raw)

def chargeOK (f : Format) (d : ℕ) (l : List Entry) :=
  l.all fun e => e.powers.degree == 5 && (e.coeff.run f).d.x ≤ d && (e.coeff.run f).d.y == 0

private theorem restride {t : ℕ} {e : Exponents} {z : ℤ}
    (he : Sound t B ⟨M,0⟩ e h z u) (hy : e.y = 0) (s : ℕ) :
    Sound s B ⟨M,0⟩ e h z u := by
  induction he with
  | mono i z =>
    simpa [Exponents.key,hy] using (Sound.mono (stride:=s) (B:=B) (r:=⟨M,0⟩) i z)
  | add _ _ ip jp => exact .add (ip hy) (jp hy)
  | weaken _ hw hm ip => exact .weaken (ip (Nat.eq_zero_of_le_zero (hw.2.trans hy.le))) hw hm

theorem charge_bound {f : Format} {t : List Entry} (ht : chargeOK f d t = true) :
    Represents f.base M a b c d (mass f t) (encodeCharge f t) (value f M a b c t) := by
  induction t with
  | nil => exact Represents.empty
  | cons e t ih =>
    simp only [chargeOK,List.all_cons,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ht
    obtain ⟨⟨⟨hd,hx⟩,hy⟩,hh⟩ := ht
    have he : Bound f.base M d (e.coeff.run f).mass (e.coeff.run f).raw
        (e.coeff.val f ⟨M,0⟩) := by
      have h0 := Sound.weaken (e.coeff.run_sound f ⟨M,0⟩)
        (e:=⟨d,0⟩) ⟨hx,hy.le⟩ le_rfl
      intro s
      exact restride h0 rfl s
    unfold Powers.degree at hd
    have hu : codeOf e.powers/6 = e.powers.s := by unfold codeOf; omega
    have hv : codeOf e.powers%6 = e.powers.v := by unfold codeOf; omega
    have hc : codeOf e.powers/6+codeOf e.powers%6 ≤ 5 := by omega
    have hg : gap ⟨0,a,b,c⟩ (codeOf e.powers) = e.powers.eval a b c := by
      simp only [gap,Powers.eval,hu,hv,show 5-e.powers.s-e.powers.v = e.powers.w by omega]
    have h := Represents.append (a:=a) (b:=b) (c:=c) (Represents.one hc he) (ih hh)
    rw [hg] at h
    exact h

def exponent (e : Powers) (m : ℕ) :=
  if m/6+m%6 ≤ 5 then e.s*(m/6)+e.v*(m%6)+e.w*(5-m/6-m%6) else 0

def scaledRaw (B : ℕ) (e : Powers) (l : Stream) (m : ℕ) :=
  aggregate l m * (((B+51:ℕ)^exponent e m : ℕ) : ℤ)

theorem order_bound (B : ℕ) (M : ℝ) (k : ℕ) :
    Bound B M k (52^k) (((B+51:ℕ)^k:ℕ):ℤ) ((51+M)^k) := by
  induction k with
  | zero => simpa using (Bound.const (B:=B) (M:=M) 1)
  | succ k ih =>
    have ht : Bound B M 1 52 (↑(B+51:ℕ)) (51+M) := by
      simpa [add_comm] using (Bound.affine (B:=B) (M:=M) 1 51)
    rw [pow_succ,pow_succ,pow_succ,Nat.cast_mul]
    exact ih.mul ht

theorem Represents.nonneg {e : Powers} {p : Plan} {width : ℕ}
    (hx : Represents (2^(width+1)) M ((51+M)^e.s*a) ((51+M)^e.v*b) ((51+M)^e.w*c) d h l u)
    (he : e.s ≤ 1 ∧ e.v ≤ 1 ∧ e.w ≤ 1)
    (hb : 2*(h*52^5) < 2^(width+1))
    (hr : runPlan width (h*52^5) p (d+6) (scaledRaw (2^(width+1)) e l) = true)
    (hM : 0 ≤ M) (ha : 0 ≤ a) (hb' : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ u := by
  obtain ⟨v,hv,rfl⟩ := hx
  let v' := fun m => v m * (51+M)^exponent e m
  have eq : form v ((51+M)^e.s*a) ((51+M)^e.v*b) ((51+M)^e.w*c) = form v' a b c := by
    unfold form
    congr 1
    apply List.map_congr_left
    intro m hm
    have hi : m/6+m%6 ≤ 5 := by
      have hk : keys.all (fun t => decide (t/6+t%6 ≤ 5)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hk _ hm)
    simp only [gap,v',exponent,ite_eq_left hi,pow_add,pow_mul,mul_pow]
    ring
  rw [eq]
  refine plan_sound p hb (fun m => ?_) hr hM ha hb' hc
  have hk : exponent e m ≤ 5 := by
    unfold exponent
    split
    · have hs := Nat.mul_le_mul_right (m/6) he.1
      have hu := Nat.mul_le_mul_right (m%6) he.2.1
      have hw := Nat.mul_le_mul_right (5-m/6-m%6) he.2.2
      omega
    · decide
  exact Poly.of_bound (((hv m).mul (order_bound _ _ _)).weaken le_rfl
    (Nat.mul_le_mul_left h (Nat.pow_le_pow_right (by decide) hk))) (by omega)

end RefinedBMV.Phase7H.Newton.Sweep
