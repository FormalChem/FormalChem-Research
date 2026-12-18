import Batteries.Data.String.Lemmas
import Mathlib.Tactic.Linarith

namespace ZZCatacondensedUnimod.Decode

open String

abbrev Text := List Char

/-- A structural version of the legacy string splitter. -/
def scan (sep : Text) : ℕ → Text → Text → List Text
  | 0, _, acc => [acc.reverse]
  | _+1, [], acc => [acc.reverse]
  | n+1, c::cs, acc =>
    if sep.isPrefixOf (c::cs) then acc.reverse :: scan sep n ((c::cs).drop sep.length) []
    else scan sep n cs (c::acc)

def split (s sep : Text) := scan sep s.length s []

private def pos (a : Text) : Pos.Raw := ⟨utf8Len a⟩

private theorem reached (p xs : Text) : (pos p).atEnd (ofList (p ++ xs)) = true ↔ xs = [] := by
  simp [pos,Pos.Raw.atEnd,utf8ByteSize_ofList]

private theorem advance (p : Text) (c : Char) (xs : Text) :
    (pos p).next (ofList (p ++ c::xs)) = pos (p ++ [c]) := by
  unfold pos Pos.Raw.next
  rw [get_of_valid]
  simp [Pos.Raw.ext_iff]

private theorem back (p a : Text) : (pos (p ++ a)).unoffsetBy (pos a) = pos p := by
  simp [pos,Pos.Raw.unoffsetBy]

private theorem finish (l m r : Text) :
    (pos l).extract (ofList (l ++ m ++ r)) (pos (l ++ m)) = ofList m := by
  unfold pos
  rw [utf8Len_append,extract_of_valid]

private def run (p acc s sep : Text) (rev : List String) :=
  (ofList (p ++ acc ++ s)).splitOnAux (ofList sep) (pos p) (pos (p ++ acc)) 0 rev

private def attempt (p acc a s sep : Text) (rev : List String) :=
  (ofList (p ++ acc ++ a ++ s)).splitOnAux (ofList (a ++ sep))
    (pos p) (pos (p ++ acc ++ a)) (pos a) rev

private theorem hit (p acc a sep xs : Text) (rev : List String) (ne : sep ≠ []) :
    attempt p acc a (sep ++ xs) sep rev =
      run (p ++ acc ++ (a ++ sep)) [] xs (a ++ sep) (ofList acc :: rev) := by
  induction sep generalizing a with
  | nil => contradiction
  | cons c cs ih =>
    unfold attempt
    rw [splitOnAux.eq_1, List.cons_append, ite_eq_right (mt (reached ..).mp (by simp))]
    rw [show (pos (p ++ acc ++ a)).get (ofList (p ++ acc ++ a ++ c :: (cs ++ xs))) = c
        from get_of_valid .., show (pos a).get (ofList (a ++ c::cs)) = c from get_of_valid ..]
    simp only [beq_self_eq_true, ↓reduceIte, advance]
    have endp : (pos (a ++ [c])).atEnd (ofList (a ++ c :: cs)) = true ↔ cs = [] := by
      simpa only [List.append_assoc,List.singleton_append] using reached (a ++ [c]) cs
    simp only [endp]
    by_cases h : cs = []
    · subst cs
      rw [ite_eq_left rfl, List.append_assoc (p ++ acc) a [c], back]
      have e : ofList (p ++ acc ++ a ++ c :: ([] ++ xs)) =
          ofList (p ++ acc ++ ((a ++ [c]) ++ xs)) := by simp
      rw [e,finish]
      simp [run]
    · rw [ite_eq_right h]
      simpa only [attempt, List.append_assoc,List.singleton_append] using ih (a ++ [c]) h

private theorem miss (p acc a s sep : Text) (rev : List String)
    (no : ¬ sep <+: s) :
    (s <+: sep ∧ attempt p acc a s sep rev = rev.reverse ++ [ofList (acc ++ (a ++ s))]) ∨
    ∃ c cs, a ++ s = c :: cs ∧ attempt p acc a s sep rev =
      run p (acc ++ [c]) cs (a ++ sep) rev := by
  induction sep generalizing a s with
  | nil => simp at no
  | cons c cs ih =>
    cases s with
    | nil =>
      left
      refine ⟨by simp,?_⟩
      unfold attempt
      rw [splitOnAux.eq_1,ite_eq_left ((reached ..).mpr rfl)]
      simp only [List.append_nil,List.reverse_cons]
      rw [List.append_assoc p acc a]
      have e := finish p (acc ++ a) []
      rw [List.append_nil] at e
      rw [e]
    | cons d ds =>
      unfold attempt
      rw [splitOnAux.eq_1,ite_eq_right (mt (reached ..).mp (by simp))]
      rw [show (pos (p ++ acc ++ a)).get (ofList (p ++ acc ++ a ++ d::ds)) = d
          from get_of_valid ..,show (pos a).get (ofList (a ++ c::cs)) = c from get_of_valid ..]
      by_cases he : d = c
      · subst d
        have n : ¬ cs <+: ds := by simpa using no
        have ne : cs ≠ [] := by rintro rfl; simp at n
        have more : ¬ (pos (a ++ [c])).atEnd (ofList (a ++ c :: cs)) = true := by
          simpa only [List.append_assoc,List.singleton_append] using mt (reached (a ++ [c]) cs).mp ne
        simp only [beq_self_eq_true,↓reduceIte,advance,more,Bool.false_eq_true]
        simpa only [attempt, List.append_assoc,List.singleton_append,List.cons_prefix_cons,true_and] using
          ih (a ++ [c]) ds n
      · simp only [beq_iff_eq,he,↓reduceIte,back]
        right
        obtain ⟨f,fs,ef⟩ : ∃ f fs, a ++ d::ds = f::fs := by
          cases a <;> simp
        refine ⟨f,fs,ef,?_⟩
        rw [List.append_assoc (p ++ acc) a (d::ds),ef,advance]
        simp only [run,List.append_assoc,List.singleton_append]

private theorem short (sep : Text) (n : ℕ) (s acc : Text) (hn : s.length ≤ n)
    (lt : s.length < sep.length) : scan sep n s acc = [acc.reverse ++ s] := by
  induction n generalizing s acc with
  | zero => simp [show s = [] from by simpa using hn,scan]
  | succ n ih =>
    cases s with
    | nil => simp [scan]
    | cons c cs =>
      have h : ¬ sep.isPrefixOf (c::cs) = true :=
        fun e => lt.not_ge (List.isPrefixOf_iff_prefix.mp e).length_le
      rw [scan,ite_eq_right h,ih cs (c::acc) (by simpa using hn) (by simp at lt; omega)]
      simp

private theorem scan_spec (sep : Text) (ne : sep ≠ []) (n : ℕ) (p acc s : Text)
    (rev : List String) (hn : s.length ≤ n) :
    run p acc s sep rev = rev.reverse ++ (scan sep n s acc.reverse).map ofList := by
  induction n generalizing p acc s rev with
  | zero =>
    obtain rfl : s = [] := by simpa using hn
    unfold run
    rw [splitOnAux.eq_1,ite_eq_left ((reached ..).mpr rfl),finish]
    simp [scan]
  | succ n ih =>
    cases s with
    | nil =>
      unfold run
      rw [splitOnAux.eq_1,ite_eq_left ((reached ..).mpr rfl),finish]
      simp [scan]
    | cons c cs =>
      rw [scan]
      by_cases h : sep.isPrefixOf (c::cs) = true
      · rw [ite_eq_left h]
        obtain ⟨xs,he⟩ := List.isPrefixOf_iff_prefix.mp h
        have le := congrArg List.length he
        have positive := List.length_pos_iff.mpr ne
        rw [List.length_append] at le
        rw [← he,List.drop_left]
        have step : run p acc (sep ++ xs) sep rev = run (p ++ acc ++ sep) [] xs sep (ofList acc :: rev) := by
          simpa only [attempt,run,List.append_nil,List.nil_append,show pos [] = 0 from rfl] using hit p acc [] sep xs rev ne
        rw [step,ih _ _ _ _ (by omega)]
        simp
      · rw [ite_eq_right h]
        have no := mt List.isPrefixOf_iff_prefix.mpr h
        have step := miss p acc [] (c::cs) sep rev no
        have e : attempt p acc [] (c::cs) sep rev = run p acc (c::cs) sep rev := by
          simp only [attempt,run,List.nil_append,List.append_nil]; rfl
        rw [e,List.nil_append,List.nil_append] at step
        rcases step with ⟨hp,eq⟩|⟨u,us,hc,eq⟩
        · have len := hp.length_le
          rw [eq,short sep n cs _ (by simpa using hn) (by simp at len; omega)]
          simp
        · cases hc
          rw [eq,ih _ _ _ _ (by simpa using hn)]
          simp

theorem split_spec (s sep : Text) (ne : sep ≠ []) :
    (ofList s).splitOn (ofList sep) = (split s sep).map ofList := by
  have h : ¬ (ofList sep == "") = true := by simpa using ne
  rw [splitOn,ite_eq_right h]
  simpa [run,pos,split] using scan_spec sep ne s.length [] [] s [] le_rfl

end ZZCatacondensedUnimod.Decode
