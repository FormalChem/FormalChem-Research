import BoxExactInputs
import BoxFlatBounds
import BoxLane

namespace RefinedBMV.AllNCubic.Interior
open Polynomial Finset
noncomputable section

structure PackedFactorRows (s : List BoxAtom) (b : ℤ) (stride kb lb d K : ℕ) where
  rows : Array ℤ
  mass : ℤ
  nonneg : 0 ≤ mass
  packed : ∀ i ≤ K, rows[i]?.getD 0 = boxEvalRaw s b stride kb lb i d
  bounded : ∀ i ≤ K, boxBoundRaw s kb lb i d ≤ mass

private theorem map_triple {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (a h : ℕ → R) (k : ℕ) :
    f (boxLineTriple a h k) = boxLineTriple (fun i => f (a i)) (fun i => f (h i)) k := by
  unfold boxLineTriple
  rw [box_line_map]
  simp only [box_line_map]

private theorem intLine (a b : ℕ → ℤ) (k : ℕ) : boxIntCauchy a b k = boxLine a b k := by
  have eqn (n : ℕ) (f : ℕ → ℤ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ,ih,sum_range_succ]
  exact eqn _ _

private def outerHom (b : ℤ) (stride : ℕ) : BoxOuter →+* ℤ :=
  (Polynomial.evalRingHom b).comp (Polynomial.evalRingHom (X^stride))

private theorem input_hom (s : List BoxAtom) (stride kb lb d i : ℕ) (b : ℤ) :
    outerHom b stride (boxOuterInput s kb lb d i) = boxEvalRaw s b stride kb lb i d := by
  change (boxFlatten stride (boxOuterInput s kb lb d i)).eval b = _
  rw [box_flat_input]; exact box_source_poly_eval ..

private theorem triple_mod {s t : List BoxAtom} {b modulus : ℤ} {stride kb lb d k : ℕ}
    (g : PackedFactorRows s b stride kb lb d k) (h : PackedFactorRows t b stride kb lb d k) :
    boxRowTriple modulus g.rows h.rows k ≡ outerHom b stride
      (boxLineTriple (boxOuterInput s kb lb d) (boxOuterInput t kb lb d) k) [ZMOD modulus] := by
  rw [map_triple]
  have H := box_row_triple_sound modulus g.rows h.rows
    (fun i => outerHom b stride (boxOuterInput s kb lb d i))
    (fun i => outerHom b stride (boxOuterInput t kb lb d i)) k
    (fun i hi => by rw [g.packed i hi,input_hom])
    (fun i hi => by rw [h.packed i hi,input_hom])
  have eqn (a b : ℕ → ℤ) : boxIntCauchy a b = boxLine a b := funext (intLine a b)
  simpa only [eqn,boxLineTriple] using H

private theorem triple_mass {s t : List BoxAtom} {b : ℤ} {stride kb lb d k : ℕ}
    (g : PackedFactorRows s b stride kb lb d k) (h : PackedFactorRows t b stride kb lb d k) :
    boxMassPoly (boxFlatten stride (boxLineTriple (boxOuterInput s kb lb d) (boxOuterInput t kb lb d) k)) ≤
      ((k+1:ℕ):ℤ)^2*g.mass^2*h.mass := by
  let f := Polynomial.evalRingHom (X^stride : Polynomial ℤ)
  have leaf (s) (a : PackedFactorRows s b stride kb lb d k) (i : ℕ) (hi : i ≤ k) :
      boxMassPoly (f (boxOuterInput s kb lb d i)) ≤ a.mass := by
    change boxMassPoly (boxFlatten stride _) ≤ _
    rw [box_flat_input]
    exact (box_source_poly_mass s stride kb lb i d _).trans (a.bounded i hi)
  change boxMassPoly (f _) ≤ _
  rw [map_triple]
  apply le_trans _ (le_of_eq (show ((k+1:ℕ):ℤ)*(((k+1:ℕ):ℤ)*g.mass*g.mass)*h.mass =
      ((k+1:ℕ):ℤ)^2*g.mass^2*h.mass by ring))
  apply box_mass_line (by positivity [g.nonneg]) _ (leaf _ h)
  intro i hi
  have hv := box_mass_line (k := i) g.nonneg (fun j hj => leaf _ g j (hj.trans hi))
    (fun j hj => leaf _ g j (hj.trans hi))
  exact hv.trans (by gcongr <;> exact g.nonneg)

private theorem triple_degree {s t : List BoxAtom} (kb lb d k e : ℕ)
    (hs : ∀ a ∈ s, a.epsDegree ≤ e) (ht : ∀ a ∈ t, a.epsDegree ≤ e) :
    boxDegreeBound (3*(2*d+e))
      (boxLineTriple (boxOuterInput s kb lb d) (boxOuterInput t kb lb d) k) := by
  rw [show 3*(2*d+e) = (2*d+e)+(2*d+e)+(2*d+e) by omega]
  apply box_degree_line _ (fun i _ => box_outer_degree t kb lb d i e ht)
  intro i _
  exact box_degree_line (fun j _ => box_outer_degree s kb lb d j e hs)
    (fun j _ => box_outer_degree s kb lb d j e hs)

theorem box_full_outer_degree (kb lb d k emax : ℕ)
    (hs : ∀ a ∈ boxInputG++boxInputH++boxInputP++boxInputQ, a.epsDegree ≤ emax) :
    boxDegreeBound (3*(2*d+emax)) (boxFullOuter kb lb d k) := by
  intro i
  rw [boxFullOuter,coeff_sub]
  apply (natDegree_sub_le ..).trans
  exact max_le (triple_degree kb lb d k emax (fun a ha => hs a (by simp [ha]))
    (fun a ha => hs a (by simp [ha])) i) (triple_degree kb lb d k emax
    (fun a ha => hs a (by simp [ha])) (fun a ha => hs a (by simp [ha])) i)

theorem box_exact_digit {kb lb d k emax w l j : ℕ} (hw : 0 < w)
    (stride : ℕ) (hr : 3*(2*d+emax) < stride) (hj : j < stride)
    (hs : ∀ a ∈ boxInputG++boxInputH++boxInputP++boxInputQ, a.epsDegree ≤ emax)
    (g : PackedFactorRows boxInputG ((1 <<< w : ℕ):ℤ) stride kb lb d k)
    (h : PackedFactorRows boxInputH ((1 <<< w : ℕ):ℤ) stride kb lb d k)
    (p : PackedFactorRows boxInputP ((1 <<< w : ℕ):ℤ) stride kb lb d k)
    (q : PackedFactorRows boxInputQ ((1 <<< w : ℕ):ℤ) stride kb lb d k)
    (hb : 2*((k+1:ℕ):ℤ)^2*(g.mass^2*h.mass+p.mass^2*q.mass) < ((1 <<< w : ℕ):ℤ)) :
    let slots := stride*(l+1)
    let modulus := (((1 <<< w : ℕ):ℤ))^slots
    boxLane w slots (stride*l+j)
      (boxRowTriple modulus g.rows h.rows k - boxRowTriple modulus p.rows q.rows k) =
        ((boxFullOuter kb lb d k).coeff l).coeff j := by
  dsimp only
  let b : ℤ := (1 <<< w : ℕ)
  let pos := boxLineTriple (boxOuterInput boxInputG kb lb d) (boxOuterInput boxInputH kb lb d) k
  let neg := boxLineTriple (boxOuterInput boxInputP kb lb d) (boxOuterInput boxInputQ kb lb d) k
  let u := boxFlatten stride (pos-neg)
  have bp : 0 < b := by
    change (0:ℤ) < ((1 <<< w : ℕ):ℤ)
    exact_mod_cast (show 0 < (1 <<< w : ℕ) by simp [Nat.shiftLeft_eq])
  have hx : stride*l+j < stride*(l+1) := by rw [Nat.mul_succ]; omega
  have nd (i : ℕ) : ((pos-neg).coeff i).natDegree ≤ 3*(2*d+emax) := by
    rw [coeff_sub]
    apply (natDegree_sub_le ..).trans
    exact max_le (triple_degree kb lb d k emax (fun a ha => hs a (by simp [ha]))
      (fun a ha => hs a (by simp [ha])) i) (triple_degree kb lb d k emax
      (fun a ha => hs a (by simp [ha])) (fun a ha => hs a (by simp [ha])) i)
  have mass : boxMassPoly u ≤ ((k+1:ℕ):ℤ)^2*(g.mass^2*h.mass+p.mass^2*q.mass) := by
    have hp := triple_mass g h
    have hn := triple_mass p q
    change boxMassPoly ((pos-neg).eval _) ≤ _
    rw [eval_sub]
    apply (box_mass_sub ..).trans
    exact (add_le_add hp hn).trans_eq (by ring)
  have digit (i : ℕ) : |u.coeff i| ≤ boxMassPoly u := by
    by_cases hi : i ≤ u.natDegree
    · exact single_le_sum (f := fun j => |u.coeff j|) (fun j _ => abs_nonneg _) (mem_range.mpr (by omega))
    · simp [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi),box_mass_nonneg]
  let m := b^(stride*(l+1))
  have congruence : boxRowTriple m g.rows h.rows k-boxRowTriple m p.rows q.rows k ≡ u.eval b [ZMOD m] := by
    have H := (triple_mod (modulus := m) g h).sub (triple_mod (modulus := m) p q)
    simpa only [u,pos,neg,boxFlatten,eval_sub,outerHom,RingHom.comp_apply,Polynomial.coe_evalRingHom] using H
  have dv : b^(stride*l+j+1) ∣ m := by
    use b^(stride*(l+1)-(stride*l+j+1))
    dsimp [m]; rw [←pow_add]; congr 1; omega
  rw [box_lane_eq_digit w _ _ hw hx,box_packed_digit_modEq b (b/2) bp _ _ _ (congruence.of_dvd dv)]
  refine (box_packed_digit u b (b/2) bp _ ?_).trans (box_flat_coeff (pos-neg) stride l j hj (fun i => (nd i).trans_lt hr))
  intro i _
  have hc := abs_le.mp ((digit i).trans mass)
  change 2 * _ * _ < b at hb
  have hb' : 2*(((k+1:ℕ):ℤ)^2*(g.mass^2*h.mass+p.mass^2*q.mass)) < b := by linarith only [hb]
  omega

end
end RefinedBMV.AllNCubic.Interior
