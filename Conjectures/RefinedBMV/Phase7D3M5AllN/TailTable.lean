import TailIdentity
import RateData

namespace RefinedBMV.Phase7H.Newton.Sweep
open Code
set_option maxHeartbeats 1600000

private theorem block_expansion {α : Type} {f : ℕ → ℝ} (k u : ℕ)
    (w : α → ℕ) (enc : α → ℤ) (v : ℕ × α → ℝ) (s : List (ℕ × α))
    (h : ∀ p ∈ s, Expansion radix f size (w p.2)
      (enc p.2 * (radix:ℤ)^(k*p.1+u)) (v p)) :
    Expansion radix f size (s.map fun p => w p.2).sum
      (block k enc s * (radix:ℤ)^u) (s.map v).sum := by
  induction s with
  | nil => simpa [block] using (Expansion.zero (B:=radix) (f:=f) (n:=size))
  | cons p s ih =>
    have ha := h p List.mem_cons_self
    have hb := ih (fun b h' => h b (List.mem_cons_of_mem _ h'))
    simp only [block, List.map_cons, List.sum_cons, add_mul] at hb ⊢
    rw [Nat.cast_pow,mul_assoc]
    rw [pow_add] at ha
    exact .add ha hb

noncomputable def evalPoly (n : ℝ) : List ℤ → ℝ
  | [] => 0
  | z :: zs => z + n * evalPoly n zs

noncomputable def coord (n : ℝ) (stride i : ℕ) :=
  (i/stride:ℕ)*n + 5*(i%stride:ℕ)

noncomputable def gap (r : Values) (m : ℕ) :=
  r.s^(m/6)*r.v^(m%6)*r.w^(5-m/6-m%6)

noncomputable def termVal (r : Values) (g : ℝ × ℝ → ℝ) (m y x : ℕ) :=
  gap r m * g (coord r.n 18 x, coord r.n 14 y)

private theorem horner_expansion (r : Values) (g : ℝ × ℝ → ℝ) {m y x : ℕ}
    (hm : m/6+m%6 ≤ 5) (hy : y < 140) (hx : x < 108)
    (l : List ℤ) (n : ℕ) (hn : n+l.length ≤ 10) :
    Expansion radix (probe r g) size (l.map Int.natAbs).sum
      (horner radix l * (radix:ℤ)^(n+(10*x+(1080*y+151200*m))))
      (r.n^n * evalPoly r.n l * termVal r g m y x) := by
  induction l generalizing n with
  | nil =>
    simpa [evalPoly,horner] using (Expansion.zero (B:=radix) (f:=probe r g) (n:=size))
  | cons z l ih =>
    rw [List.length_cons] at hn
    have hb := ih (n+1) (by omega)
    let i := n+(10*x+(1080*y+151200*m))
    have hi : i < size := by unfold i size; omega
    have hr : read i = ⟨x%18,x/18,y%14,y/14,n,m%6,m/6,5⟩ := by
      simp only [read, i, Index.mk.injEq]
      repeat' apply And.intro
      all_goals first | trivial | omega
    have ha := Expansion.mono (n:=size) (B:=radix) (f:=probe r g) z i hi
    have he : probe r g i = r.n^n * termVal r g m y x := by
      simp only [probe, hr, Index.weight, Index.point, termVal, gap, coord]
      ring
    rw [he] at ha
    have hstep := Expansion.add ha hb
    simp only [List.map_cons,List.sum_cons,horner,evalPoly]
    rw [show n+1+(10*x+(1080*y+151200*m)) = i+1 by unfold i; omega,
      pow_succ (radix:ℤ), pow_succ r.n] at hstep
    change Expansion _ _ _ _ (_ * (radix:ℤ)^i) _
    convert hstep using 1 <;> ring

noncomputable def tableVal (r : Values) (g : ℝ × ℝ → ℝ) (s : Table) :=
  (s.map fun m => (m.2.map fun y => (y.2.map fun x =>
    evalPoly r.n x.2 * termVal r g m.1 y.1 x.1).sum).sum).sum

private theorem table_expansion (r : Values) (g : ℝ × ℝ → ℝ)
    (s : Table) (hs : small s = true) :
    Expansion radix (probe r g) size (weight s) (encode s) (tableVal r g s) := by
  simp only [small,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hs
  unfold weight encode tableVal
  rw [← mul_one (block _ _ s), ← pow_zero (radix:ℤ)]
  apply block_expansion 151200 0 (fun t : Slice => (t.map fun y => (y.2.map fun x => (x.2.map Int.natAbs).sum).sum).sum)
  intro m hm
  rw [add_zero]
  apply block_expansion 1080 _ (fun t : Line => (t.map fun x => (x.2.map Int.natAbs).sum).sum)
  intro y hy
  apply block_expansion 10 _ (fun t : List ℤ => (t.map Int.natAbs).sum)
  intro x hx
  have h := hs m hm
  have e := (h.2 y hy).2 x hx
  simpa only [pow_zero, one_mul, zero_add] using
    horner_expansion r g h.1 (h.2 y hy).1 e.1 x.2 0 (by simpa using e.2)

private theorem negative {B n h : ℕ} {f : ℕ → ℝ} {z : ℤ} {v : ℝ}
    (p : Expansion B f n h z v) : Expansion B f n h (-z) (-v) := by
  induction p with
  | zero => simp only [neg_zero]; exact .zero
  | mono a i hi =>
    simpa only [Int.natAbs_neg, Int.cast_neg, neg_mul] using
      (Expansion.mono (B:=B) (f:=f) (-a) i hi)
  | add _ _ ih jh => simpa only [neg_add] using Expansion.add ih jh
  | bound _ h ih => exact .bound ih h

theorem table_eq {s : Table} {q : Chart} {k : BoundaryIndex}
    (h : matchesRow s q (number k) = true) (r : Values) (g : ℝ × ℝ → ℝ) :
    tableVal r g s = observe g (source q k r.n r.s r.v r.w) := by
  simp only [matchesRow,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have e := (valid radix r (Symbolic.row q (number k)) h.1.1.1.1).expand h.1.1.1.2 g
  rw [Symbolic.eval_row] at e
  have v := e.add (negative (table_expansion r g s h.1.1.2))
  exact (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact v.unique h.1.2 (by rw [h.2,add_neg_cancel]))).symm

end RefinedBMV.Phase7H.Newton.Sweep
