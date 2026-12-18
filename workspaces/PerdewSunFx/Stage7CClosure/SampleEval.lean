import Stage7CClosure.PanelEval

noncomputable section
namespace Stage7C.Reflect
open PerdewSunSchurPSD6 Encl Summation

def node (i : Fin 17) : Encl (lobattoNode i) :=
  (((nat i.val).mul circle).div ((nat 16).eqv (by norm_num : ((16:ℕ):ℝ) = 16))).cosine

def physical (a b : ℚ) (i : Fin 17) : Encl (physNode a b i) :=
  let x := ofRat a
  let y := ofRat b
  ((x.add y).div two).add (((y.sub x).div two).mul (node i))

def basis (k i : Fin 17) : Encl (bernstein1D 16 k.val ((1+lobattoNode i)/2)) :=
  let a := (one.add (node i)).div two
  ((nat (Nat.choose 16 k.val)).mul (a.pow k.val)).mul ((one.sub a).pow (16-k.val))

def netEval (c : Controls) (i j : Fin 17) : Encl (grid c i j) := by
  unfold grid
  refine enclose fun k => enclose fun l => ?_
  exact ((ofRat (c k l)).mul (basis k i)).mul (basis l j)

def hatEval (w : Sample) {t u : ℝ} (a : Encl t) (r : Encl u) : Encl (w.hat t u) :=
  (((ofRat w.sd).mul r).add (ofRat w.yd)).add
    ((a.pow 6).mul (((ofRat w.ss).mul (a.mul r)).add (ofRat w.ys)))

def nodeCheck (z : S6Box) (w : Sample) (i j : Fin 17) : Bool :=
  if h : 0 < z.ta ∧ z.ta < z.tb ∧ z.tb ≤ 1 ∧ 0 ≤ z.uc ∧ z.uc < z.ud then
    let a := physical z.ta z.tb i
    let r := physical z.uc z.ud j
    have ht := physNode_mem_Icc (show (z.ta:ℝ) < z.tb by exact_mod_cast h.2.1) i
    have hu := physNode_mem_Icc (show (z.uc:ℝ) < z.ud by exact_mod_cast h.2.2.2.2) j
    let v := residual a r
      (lt_of_lt_of_le (by exact_mod_cast h.1) ht.1)
      (ht.2.trans (by exact_mod_cast h.2.2.1))
      (le_trans (by exact_mod_cast h.2.2.2.1) hu.1)
    ((((v.sub (hatEval w a r)).sub (netEval w.net i j)).absVal).sub errorUnit).check
  else false

theorem node_sound {z : S6Box} {w : Sample} {i j : Fin 17}
    (h : nodeCheck z w i j = true) : w.nodeOK z i j := by
  unfold nodeCheck at h
  split at h
  · exact sub_nonpos.mp (Encl.le_zero h)
  · contradiction

def atZero (ts : List S6Term) : ℚ := (ts.map fun m => m.c * 0^m.dt * 0^m.du).sum

theorem atZero_eq (ts : List S6Term) : (atZero ts : ℝ) = s6Eval ts 0 0 := by
  induction ts with
  | nil => simp [atZero,s6Eval]
  | cons m ms ih =>
    simp only [atZero,s6Eval,List.map_cons,List.sum_cons,Rat.cast_add] at ih ⊢
    rw [ih]
    simp [s6TermEval]

def allPairs (f : Fin 17 → Fin 17 → Bool) : Bool :=
  (List.finRange 17).all fun i => (List.finRange 17).all (f i)

theorem pairs {f : Fin 17 → Fin 17 → Bool} (h : allPairs f = true) (i j : Fin 17) :
    f i j = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange _)) j (List.mem_finRange _)

def sampleCheck (z : S6Box) (w : Sample) : Bool :=
  lineOK z.uc z.ud w.sd w.yd && lineOK (z.ta*z.uc) (z.tb*z.ud) w.ss w.ys &&
  allPairs (fun i j => decide (w.net i j ≤ atZero z.poly)) &&
  ((remainderEval z).sub (ofRat z.rem)).check && allPairs (nodeCheck z w)

theorem sample_sound {z : S6Box} {w : Sample} (h : sampleCheck z w = true) : SampleOK w z := by
  simp only [sampleCheck,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hd,hs⟩,hc⟩,he⟩,hn⟩ := h
  refine ⟨hd,hs,fun i j => node_sound (pairs hn i j),?_,sub_nonpos.mp (Encl.le_zero he)⟩
  intro i j
  rw [← atZero_eq]
  exact Rat.cast_le.mpr (of_decide_eq_true (pairs hc i j))

/-- A Boolean certificate, including all 289 node errors, suffices for the
original sample-based obligation. It is independent of the interval shortcut. -/
theorem interior_checks (w : S6Box → Sample)
    (h : ∀ b ∈ spec.bands, ∀ z ∈ b.boxes, sampleCheck z (w z) = true) :
    InteriorChecks :=
  ⟨w,fun b hb z hz => sample_sound (h b hb z hz)⟩

end Stage7C.Reflect
