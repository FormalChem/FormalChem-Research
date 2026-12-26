module

public import FormalChemResearch.PerdewSunFx.Blocks.K00
public import FormalChemResearch.PerdewSunFx.Blocks.K01
public import FormalChemResearch.PerdewSunFx.Blocks.K02
public import FormalChemResearch.PerdewSunFx.Blocks.K03
public import FormalChemResearch.PerdewSunFx.Blocks.K04
public import FormalChemResearch.PerdewSunFx.Blocks.K05
public import FormalChemResearch.PerdewSunFx.Blocks.K06
public import FormalChemResearch.PerdewSunFx.Blocks.K07
public import FormalChemResearch.PerdewSunFx.Blocks.K08
public import FormalChemResearch.PerdewSunFx.Blocks.K09
public import FormalChemResearch.PerdewSunFx.Blocks.K10
public import FormalChemResearch.PerdewSunFx.Blocks.K11
public import FormalChemResearch.PerdewSunFx.Blocks.K12
public import FormalChemResearch.PerdewSunFx.Blocks.K13
public import FormalChemResearch.PerdewSunFx.Blocks.K14
public import FormalChemResearch.PerdewSunFx.Blocks.K15
public import FormalChemResearch.PerdewSunFx.Blocks.K16
public import FormalChemResearch.PerdewSunFx.Blocks.K17
public import FormalChemResearch.PerdewSunFx.Blocks.K18
public import FormalChemResearch.PerdewSunFx.Blocks.K19
public import FormalChemResearch.PerdewSunFx.Blocks.K20
public import FormalChemResearch.PerdewSunFx.Blocks.K21
public import FormalChemResearch.PerdewSunFx.Blocks.K22
public import FormalChemResearch.PerdewSunFx.Blocks.K23
public import FormalChemResearch.PerdewSunFx.Blocks.K24
public import FormalChemResearch.PerdewSunFx.Blocks.K25
public import FormalChemResearch.PerdewSunFx.Blocks.K26
public import FormalChemResearch.PerdewSunFx.Blocks.K27
public import FormalChemResearch.PerdewSunFx.Blocks.K28
public import FormalChemResearch.PerdewSunFx.Blocks.K29
public import FormalChemResearch.PerdewSunFx.Blocks.K30

public import FormalChemResearch.PerdewSunFx.Varied
public import FormalChemResearch.PerdewSunFx.RootCensus

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def finished : List ℕ :=
  (((((varied ++ keys00) ++ (keys01 ++ keys02)) ++
    ((keys03 ++ keys04) ++ (keys05 ++ keys06))) ++
    (((keys07 ++ keys08) ++ (keys09 ++ keys10)) ++
    ((keys11 ++ keys12) ++ (keys13 ++ keys14)))) ++
    ((((keys15 ++ keys16) ++ (keys17 ++ keys18)) ++
    ((keys19 ++ keys20) ++ (keys21 ++ keys22))) ++
    (((keys23 ++ keys24) ++ (keys25 ++ keys26)) ++
    ((keys27 ++ keys28) ++ (keys29 ++ keys30)))))

theorem finished_ok : Covered finished :=
  (concatenate (concatenate (concatenate (concatenate (concatenate varied_ok known00) (concatenate known01 known02))
    (concatenate (concatenate known03 known04) (concatenate known05 known06)))
    (concatenate (concatenate (concatenate known07 known08) (concatenate known09 known10))
    (concatenate (concatenate known11 known12) (concatenate known13 known14))))
    (concatenate (concatenate (concatenate (concatenate known15 known16) (concatenate known17 known18))
    (concatenate (concatenate known19 known20) (concatenate known21 known22)))
    (concatenate (concatenate (concatenate known23 known24) (concatenate known25 known26))
    (concatenate (concatenate known27 known28) (concatenate known29 known30)))))

@[expose] def bitset : List ℕ → ℕ
  | [] => 0
  | n::ns => 2^n ||| bitset ns

theorem bitset_mem (n : ℕ) (ns : List ℕ) : (bitset ns).testBit n = true ↔ n ∈ ns := by
  induction ns with
  | nil => simp [bitset]
  | cons k ks ih => simp only [bitset,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons,eq_comm (a:=k)]

theorem exact_keys : bitset finished = bitset simpleIds := by decide +kernel

theorem simple_covered : Covered simpleIds := by
  intro n hn
  rw [← bitset_mem,← exact_keys,bitset_mem] at hn
  exact finished_ok n hn

theorem reduce (h : outstanding) : residuals := combine simple_covered h

end FormalChemResearch.PerdewSunFx.D128.Blocks
