import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Split

namespace ZZCatacondensedUnimod.Decode
open String

private def isDecimal (cs : Text) : Bool := Id.run do
  let mut lastWasDigit := false
  for c in cs do
    if c = '_' then
      if !lastWasDigit then return false
      lastWasDigit := false
    else if c.isDigit then
      lastWasDigit := true
    else return false
  return lastWasDigit

def decimal (cs : Text) : Option ℕ :=
  if isDecimal cs then
    some (cs.foldl (fun n c => if c = '_' then n else n*10 + (c.toNat - '0'.toNat)) 0)
  else none

private theorem nat_spec (s : Slice) : s.toNat? = decimal s.copy.toList := by
  have h : s.isNat = isDecimal s.copy.toList := by
    unfold Slice.isNat
    simp only [Slice.forIn_eq_forIn_toList]
    rfl
  rw [Slice.toNat?,h,Slice.foldl_eq_foldl_toList]
  rfl

def integer : Text → Option ℤ
  | '-' :: rest => (decimal rest).map Int.negOfNat
  | cs => (decimal cs).map Int.ofNat

theorem int_spec (cs : Text) : (ofList cs).toInt? = integer cs := by
  rw [String.toInt?,Slice.toInt?]
  cases h : (ofList cs).toSlice.dropPrefix? '-' with
  | none =>
    rw [Slice.dropPrefix?_eq_none_iff,Slice.startsWith_char_eq_head?,copy_toSlice,toList_ofList] at h
    simp only [nat_spec,copy_toSlice,toList_ofList]
    cases cs with
    | nil => rfl
    | cons c cs =>
      have e : c ≠ '-' := by simpa using h
      simp [integer,e]
  | some rest =>
    have e := Slice.eq_append_of_dropPrefix?_char_eq_some h
    simp only [copy_toSlice,← toList_inj,toList_ofList,toList_append,toList_singleton,
      List.singleton_append] at e
    rw [e]
    simp only [nat_spec,integer]

end ZZCatacondensedUnimod.Decode
