import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Numbers
import Conjectures.ZZUnimodality.Catacondensed.Enclosure

namespace ZZCatacondensedUnimod.Decode

-- Explicit names for the private helpers. Their composition is checked against
-- the published entry point by definitional equality.
private def numbers (s : String) : Option (List ℤ) := (s.splitOn ",").mapM String.toInt?

private def decodeRow (s : String) : Option EnclosureRow := do
  let [m,i,k,b,pl,pu,cl,cu,f,h] ← numbers s | none
  return ⟨m,i,k,b,pl,pu,cl,cu,f,h⟩

private def decodeSlab (s : String) : Option Slab := do
  let [name,body] := s.splitOn ",\"params\":[" | none
  let tail ← match name with
    | "\"kind\":\"variance\"" => some false
    | "\"kind\":\"tail\"" => some true
    | _ => none
  let [params,raw] := body.splitOn "],\"cells\":[[" | none
  let [lo,hi,a,n,p,c] ← numbers params | none
  let [rows,""] := raw.splitOn "]]" | none
  let cells ← (rows.splitOn "],[").mapM decodeRow
  return ⟨tail,lo,hi,a,n,p,c,cells⟩

private def raw (data : String) : Option (List Slab) := do
  let raw : String := data
  let json := String.ofList (raw.toList.filter (!·.isWhitespace))
  let ["",rest] := json.splitOn "[{" | none
  let [body,""] := rest.splitOn "}]" | none
  (body.splitOn "},{").mapM decodeSlab

def nums (s : Text) := (split s [',']).mapM integer

def row (s : Text) : Option EnclosureRow := do
  let [m,i,k,b,pl,pu,cl,cu,f,h] ← nums s | none
  return ⟨m,i,k,b,pl,pu,cl,cu,f,h⟩

def slab (s : Text) : Option Slab := do
  let [name,body] := split s ",\"params\":[".toList | none
  let tail ← match String.ofList name with
    | "\"kind\":\"variance\"" => some false
    | "\"kind\":\"tail\"" => some true
    | _ => none
  let [params,body'] := split body "],\"cells\":[[".toList | none
  let [lo,hi,a,n,p,c] ← nums params | none
  let [rows,[]] := split body' [']',']'] | none
  let cells ← (split rows [']',',','[']).mapM row
  return ⟨tail,lo,hi,a,n,p,c,cells⟩

def parse (cs : Text) : Option (List Slab) := do
  let [[],rest] := split (cs.filter (!·.isWhitespace)) ['[','{'] | none
  let [body,[]] := split rest ['}',']'] | none
  (split body ['}',',','{']).mapM slab

private theorem numbers_spec (s : Text) : numbers (String.ofList s) = nums s := by
  unfold numbers nums
  rw [show "," = String.ofList [','] by rfl,split_spec _ _ (by decide),List.mapM_map]
  exact congrArg (fun f => (split s [',']).mapM f) (funext int_spec)

private theorem row_spec (s : Text) : decodeRow (String.ofList s) = row s := by
  unfold decodeRow row
  rw [numbers_spec]

private theorem cells_spec (cs : Text) : ((String.ofList cs).splitOn "],[").mapM decodeRow =
    (split cs [']',',','[']).mapM row := by
  rw [show "],[" = String.ofList [']',',','['] by rfl,split_spec _ _ (by decide),List.mapM_map]
  exact congrArg (fun f => (split cs [']',',','[']).mapM f) (funext row_spec)

private theorem split_eq (s : Text) (sep : String) (ne : sep ≠ "") :
    (String.ofList s).splitOn sep = (split s sep.toList).map String.ofList := by
  simpa using split_spec s sep.toList (by simpa using ne)

private theorem slab_spec (s : Text) : decodeSlab (String.ofList s) = slab s := by
  unfold decodeSlab slab
  rw [split_eq _ _ (by decide)]
  generalize split s _ = xs
  match xs with
  | [] | [_] | _::_::_::_ => rfl
  | [name,body] =>
    simp only [List.map_cons,List.map_nil]
    rw [split_eq _ _ (by decide)]
    generalize split body _ = ys
    match ys with
    | [] | [_] | _::_::_::_ => rfl
    | [params,b] =>
      simp only [List.map_cons,List.map_nil,numbers_spec]
      rw [show "]]" = String.ofList [']',']'] by rfl,split_spec _ _ (by decide)]
      generalize split b _ = zs
      match zs with
      | [] | [_] | _::_::_::_ => simp
      | [rows,[]] => simp [cells_spec]
      | [rows,c::cs] =>
        simp


private theorem table_spec (body : Text) : ((String.ofList body).splitOn "},{").mapM decodeSlab =
    (split body ['}',',','{']).mapM slab := by
  rw [show "},{" = String.ofList ['}',',','{'] by rfl,split_spec _ _ (by decide),List.mapM_map]
  exact congrArg (fun f => (split body ['}',',','{']).mapM f) (funext slab_spec)

private theorem spec (data : String) : raw data = parse data.toList := by
  unfold raw parse
  dsimp only
  rw [show "[{" = String.ofList ['[','{'] by rfl,split_spec _ _ (by decide)]
  generalize split _ ['[','{'] = xs
  match xs with
  | [] | [_] | _::_::_::_ => simp
  | [c::cs,_] => simp
  | [[],rest] =>
    simp only [List.map_cons,List.map_nil,String.ofList_nil]
    rw [show "}]" = String.ofList ['}',']'] by rfl,split_spec _ _ (by decide)]
    generalize split rest _ = ys
    match ys with
    | [] | [_] | _::_::_::_ => simp
    | [body,c::cs] => simp
    | [body,[]] => simp [table_spec]

theorem parse_spec : publishedSlabs = parse enclosureData.toList := spec enclosureData

end ZZCatacondensedUnimod.Decode
