import Stage7CClosure.Sign80Electric

noncomputable section
namespace Stage7C.Sign80.Packed
open Phase PerdewSunSchurPSD6
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

variable {a U : Box} {t u : ℝ}

theorem extra_append (xs ys : List Extra) :
    specialSum U (xs ++ ys) = (specialSum U xs).add (specialSum U ys) := by
  induction xs with
  | nil => simp [specialSum,Signed.Range.add,point,Signed.point]
  | cons x xs ih =>
    change (extraBox U x).add (specialSum U (xs ++ ys)) =
      ((extraBox U x).add (specialSum U xs)).add _
    rw [ih]
    simp only [Signed.Range.add,add_assoc]

theorem extra_groups {n : ℕ} {f : Fin n → List Extra} {v : Fin n → ℝ}
    (h : ∀ i, Holds (specialSum U (f i)) (v i)) :
    Holds (specialSum U (List.ofFn f).flatten) (∑ i, v i) := by
  induction n with
  | zero => simpa only [specialSum,List.foldr_nil,List.ofFn_zero,List.flatten_nil,Finset.univ_eq_empty,Finset.sum_empty] using zero80
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,extra_append,Fin.sum_univ_succ]
    exact (h 0).add (ih (f := fun i => f i.succ) (v := fun i => v i.succ) (fun i => h i.succ))

theorem extra_sum (h : Time a t) (hu : Holds U u) (hu' : 0 ≤ u) :
    Holds (specialSum U (extras (rounded (frame a)))) (∑ i, ∑ j, exceptionalY a t u i j) := by
  unfold extras
  apply extra_groups
  intro i
  apply extra_groups
  intro j
  have hp := exp80_has ((narrow_has (screen_has i)).mul hu)
    (mul_nonneg (certificate.y_pos i).le hu')
  have hq := exp80_has ((narrow_has ((screen_has j).mul h.1)).mul hu)
    (mul_nonneg (mul_pos (certificate.y_pos j) h.pos).le hu')
  simp only [special,rounded,frame,bankY,cached_eq,tab_eq,exceptionalY]
  split
  · have he := ((narrow_has (yfactor_has h i j)).mul hu).mul (blend80 hp hq)
    simpa only [extraBox,first,second,specialSum,List.foldr_cons,List.foldr_nil,add_zero] using he.add zero80
  · exact zero80

theorem screen_sum (h : Time a t) (hu : Holds U u) (hu' : 0 ≤ u)
    (hd : U.hi.toNat ≤ 2^102) (hg : (screen (rounded (frame a))).all fits = true) :
    Holds ((unpack (applyAll (build (rounded (frame a))).y U.lo.toNat U.hi.toNat)).add
      (specialSum U (extras (rounded (frame a))))) (yukawa t u) := by
  let r := rounded (frame a)
  have hl (i : Fin 14) : Holds (r.yl i) (leftY a t i) := by
    simp only [r,rounded,frame,bankY,cached_eq,tab_eq]
    exact narrow_has ((single_ok (screen_has i) (amplitude_has blocksY h (i.val+1) 0)).add
      (Phase.sum_has (F := fun j => signedDiv (yPair (amplitude blocksY (waves blocksY a))
        a i j) (ySep a i j)) (quotient_ok h i)))
  have hr (j : Fin 14) : Holds (r.yr j) (rightY a t j) := by
    simp only [r,rounded,frame,bankY,cached_eq,tab_eq]
    exact narrow_has ((single_ok ((screen_has j).mul h.1) (amplitude_has blocksY h 0 (j.val+1))).sub
      (Phase.sum_has (F := fun i => signedDiv (yPair (amplitude blocksY (waves blocksY a))
        a i j) (ySep a i j)) (fun i => quotient_ok h i j)))
  rw [screen,List.all_append,Bool.and_eq_true] at hg
  have l := terms (f := fun i : Fin 14 => single (first i) (r.yl i))
    (v := fun i => leftY a t i * Real.exp (-(rateY i*u)))
    (fun i => constants (narrow_has (screen_has i)) (certificate.y_pos i).le (hl i) hu hu' hd
      (List.all_eq_true.mp hg.1 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  have q := terms (f := fun i : Fin 14 => single (second r i) (r.yr i))
    (v := fun i => rightY a t i * Real.exp (-(rateY i*t*u)))
    (fun i => constants (narrow_has ((screen_has i).mul h.1)) (mul_pos (certificate.y_pos i) h.pos).le
      (hr i) hu hu' hd (List.all_eq_true.mp hg.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  rw [← screened_eq h]
  simp only [build,screen,List.map_append,append_eq]
  exact (l.plus q).unpack.add (extra_sum h hu hu')

theorem smooth_has {w : Row} (h : Time a t) (hu : Holds U u) (hu' : 0 ≤ u)
    (hw : verified (rounded (frame a)) w = true) (hd : smallArg U = true) :
    Holds (smooth w U) (complexScaledSmoothResidual certificate spec.alpha t u) := by
  obtain ⟨rfl,hy,hg⟩ := verified_eq hw
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hd
  have v := (electric_sum h hu (Nat.ble_eq.mp hr) hg).add
    (screen_sum h hu hu' (Nat.ble_eq.mp hl) hy)
  have ht := narrow_has h.1
  have hb := ht.mul (one80.sub (((narrow_has alpha_has).mul (one80.add ht)).mul hu))
  have hh := (narrow_has (h.1.mul h.1)).mul (hb.add (v.scale 2))
  rw [Nat.cast_ofNat,← sq,mul_comm _ (2:ℝ)] at hh
  rw [residual_eq h.pos]
  exact hh

end Stage7C.Sign80.Packed
