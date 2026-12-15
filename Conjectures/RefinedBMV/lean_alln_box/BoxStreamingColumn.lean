import BoxListColumns
import BoxSeedSound

namespace RefinedBMV.AllNCubic.Interior

def boxStreamDigits (sourceBase targetBase : Int) : Nat → Int → Int → Int → Int
  | 0,_,_,_ => 0
  | n+1,x,num,den =>
    (x%sourceBase-sourceBase/2)*num/den +
      targetBase*boxStreamDigits sourceBase targetBase n (x/sourceBase) num (den*22)

private theorem horner_succ (b : Int) (n : Nat) (f : Nat → Int) :
    boxHorner b (n+1) f=f 0+b*boxHorner b n (fun j => f (j+1)) := by
  simp only [boxHorner,List.range_succ_eq_map,List.foldr_cons,List.foldr_map]

private theorem stream_eq (a b : Int) (ha : 0≤a) (n : Nat) (x num den : Int) :
    boxStreamDigits a b n x num den =
      boxHorner b n (fun j => ((x/a^j)%a-a/2)*num/(den*(22:Int)^j)) := by
  induction n generalizing x den with
  | zero => simp [boxStreamDigits,boxHorner]
  | succ n ih =>
    rw [boxStreamDigits,horner_succ,ih]
    simp only [pow_zero,Int.ediv_one,mul_one]
    apply congrArg (fun t : Int => (x%a-a/2)*num/den+b*t)
    apply box_horner_congr
    intro j hj
    rw [pow_succ' a,←Int.ediv_ediv_of_nonneg ha,pow_succ' (22:Int),mul_assoc]

def BoxSeedLayout.streamColumn (c : BoxSeedLayout) (col : Int) (k l : Nat) : Int :=
  boxStreamDigits c.sourceBase ((1 <<< c.jetWidth:Nat):Int) (c.degree+1) col
    ((2^c.precision*c.betaCap^k*c.qCap^l:Nat):Int)
    ((c.betaCap.factorial*c.qCap.factorial*63^k*12^l:Nat):Int)

private theorem stream_column (c : BoxSeedLayout) (col : Int) (k l : Nat) :
    c.streamColumn col k l=c.materialRound col k false l := by
  unfold BoxSeedLayout.streamColumn BoxSeedLayout.materialRound
  rw [stream_eq _ _ (show 0≤c.sourceBase by unfold BoxSeedLayout.sourceBase; positivity)]
  apply box_horner_congr
  intro j hj
  simp only [Bool.false_eq_true,ite_false,BoxSeedLayout.round,boxSeedDen,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,box_shift_as_power,BoxSeedLayout.sourceBase]

def BoxSeedLayout.streamRound (c : BoxSeedLayout) (k : Nat) (xs : List Int) : Int :=
  xs.zipIdx.foldr (fun p acc =>
    c.streamColumn (p.1 % ((2:Int)^(c.sourceWidth*(c.degree+1)))) k p.2 +
      (((1 <<< c.jetWidth:Nat):Int)^c.jetStride)*acc) 0

theorem box_list_stream_round (c : BoxSeedLayout) (k : Nat) (xs : List Int) :
    c.listRound k false xs=c.streamRound k xs := by
  simp only [BoxSeedLayout.listRound,BoxSeedLayout.streamRound,stream_column]

end RefinedBMV.AllNCubic.Interior
