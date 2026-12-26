module

public import FormalChemResearch.RefinedBMV.Certificates.Batch6
public import FormalChemResearch.RefinedBMV.Certificates.Batch11
public import FormalChemResearch.RefinedBMV.Certificates.Batch16
public import FormalChemResearch.RefinedBMV.Certificates.Batch21
public import FormalChemResearch.RefinedBMV.Certificates.Narrow27
public import FormalChemResearch.RefinedBMV.Certificates.Narrow33
public import FormalChemResearch.RefinedBMV.Certificates.Narrow43
public import FormalChemResearch.RefinedBMV.Certificates.Narrow44

public section
namespace FormalChemResearch.RefinedBMV.Radix
open Clearing

theorem batch1 : batch 1 = true := by decide +kernel

theorem fixed_units {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 50)
    {q : Fin 7} (hq : 4 ≤ q) (i : Fin 6) : ClearedBound n q i := by
  interval_cases n
  · exact batch_sound batch1 hq i
  · exact batch_sound batch2 hq i
  · exact batch_sound batch3 hq i
  · exact batch_sound batch4 hq i
  · exact batch_sound batch5 hq i
  · exact batch_sound batch6 hq i
  · exact batch_sound batch7 hq i
  · exact batch_sound batch8 hq i
  · exact batch_sound batch9 hq i
  · exact batch_sound batch10 hq i
  · exact batch_sound batch11 hq i
  · exact batch_sound batch12 hq i
  · exact batch_sound batch13 hq i
  · exact batch_sound batch14 hq i
  · exact batch_sound batch15 hq i
  · exact batch_sound batch16 hq i
  · exact batch_sound batch17 hq i
  · exact batch_sound batch18 hq i
  · exact batch_sound batch19 hq i
  · exact batch_sound batch20 hq i
  · exact batch_sound batch21 hq i
  · exact batch_sound batch22 hq i
  · exact batch_sound batch23 hq i
  · exact batch_sound batch24 hq i
  · exact intervalBatch_sound (by decide : 25 ≤ 25) intervalBatch25 hq i
  · exact batch_sound batch26 hq i
  · exact batch_sound batch27 hq i
  · exact batch_sound batch28 hq i
  · exact batch_sound batch29 hq i
  · exact intervalBatch_sound (by decide : 25 ≤ 30) intervalBatch30 hq i
  · exact batch_sound batch31 hq i
  · exact batch_sound batch32 hq i
  · exact batch_sound batch33 hq i
  · exact batch_sound batch34 hq i
  · exact intervalBatch_sound (by decide : 25 ≤ 35) intervalBatch35 hq i
  · exact batch_sound batch36 hq i
  · exact batch_sound batch37 hq i
  · exact batch_sound batch38 hq i
  · exact batch_sound batch39 hq i
  · exact intervalBatch_sound (by decide : 25 ≤ 40) intervalBatch40 hq i
  · exact batch_sound batch41 hq i
  · exact batch_sound batch42 hq i
  · exact batch_sound batch43 hq i
  · exact batch_sound batch44 hq i
  · exact intervalBatch_sound (by decide : 25 ≤ 45) intervalBatch45 hq i
  · exact batch_sound batch46 hq i
  · exact batch_sound batch47 hq i
  · exact batch_sound batch48 hq i
  · exact batch_sound batch49 hq i
  · exact intervalBatch_sound (by decide : 25 ≤ 50) intervalBatch50 hq i

end FormalChemResearch.RefinedBMV.Radix
