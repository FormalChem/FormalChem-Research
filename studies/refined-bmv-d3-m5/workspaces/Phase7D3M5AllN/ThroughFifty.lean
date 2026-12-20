import EnvelopeCharts
import CertifiedData
import Bound26_113_0
import Bound26_113_021
import Bound26_113_1
import Bound26_113_102
import Bound26_113_120
import Bound26_113_201
import Bound26_113_210
import Bound26_122_0
import Bound26_122_021
import Bound26_122_1
import Bound26_122_102
import Bound26_122_120
import Bound26_122_201
import Bound26_122_210
import Bound26_131_0
import Bound26_131_021
import Bound26_131_1
import Bound26_131_102
import Bound26_131_120
import Bound26_131_201
import Bound26_131_210
import Bound26_212_0
import Bound26_212_021
import Bound26_212_1
import Bound26_212_102
import Bound26_212_120
import Bound26_212_201
import Bound26_212_210
import Bound26_221_0
import Bound26_221_021
import Bound26_221_1
import Bound26_221_102
import Bound26_221_120
import Bound26_221_201
import Bound26_221_210
import Bound26_311_0
import Bound26_311_021
import Bound26_311_1
import Bound26_311_102
import Bound26_311_120
import Bound26_311_201
import Bound26_311_210
import Bound36_113_0
import Bound36_113_021
import Bound36_113_1
import Bound36_113_102
import Bound36_113_120
import Bound36_113_201
import Bound36_113_210
import Bound36_122_0
import Bound36_122_021
import Bound36_122_1
import Bound36_122_102
import Bound36_122_120
import Bound36_122_201
import Bound36_122_210
import Bound36_131_0
import Bound36_131_021
import Bound36_131_1
import Bound36_131_102
import Bound36_131_120
import Bound36_131_201
import Bound36_131_210
import Bound36_212_0
import Bound36_212_021
import Bound36_212_1
import Bound36_212_102
import Bound36_212_120
import Bound36_212_201
import Bound36_212_210
import Bound36_221_0
import Bound36_221_021
import Bound36_221_1
import Bound36_221_102
import Bound36_221_120
import Bound36_221_201
import Bound36_221_210
import Bound36_311_0
import Bound36_311_021
import Bound36_311_1
import Bound36_311_102
import Bound36_311_120
import Bound36_311_201
import Bound36_311_210
import Bound41_113_102
import Bound41_122_102
import Bound41_131_102
import Bound41_212_102
import Bound41_221_102
import Bound41_311_102
import Bound49_113_0
import Bound49_113_021
import Bound49_113_1
import Bound49_113_102
import Bound49_113_120
import Bound49_113_201
import Bound49_113_210
import Bound49_122_0
import Bound49_122_021
import Bound49_122_1
import Bound49_122_102
import Bound49_122_120
import Bound49_122_201
import Bound49_122_210
import Bound49_131_0
import Bound49_131_021
import Bound49_131_1
import Bound49_131_102
import Bound49_131_120
import Bound49_131_201
import Bound49_131_210
import Bound49_212_0
import Bound49_212_021
import Bound49_212_1
import Bound49_212_102
import Bound49_212_120
import Bound49_212_201
import Bound49_212_210
import Bound49_221_0
import Bound49_221_021
import Bound49_221_1
import Bound49_221_102
import Bound49_221_120
import Bound49_221_201
import Bound49_221_210
import Bound49_311_0
import Bound49_311_021
import Bound49_311_1
import Bound49_311_102
import Bound49_311_120
import Bound49_311_201
import Bound49_311_210

namespace RefinedBMV.Phase7H
namespace Envelope

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def Certificates (n h : ℕ) : Prop :=
  Accept n h 113 .first grid113_0 ∧
  Accept n h 122 .first grid122_0 ∧
  Accept n h 131 .first grid131_0 ∧
  Accept n h 212 .first grid212_0 ∧
  Accept n h 221 .first grid221_0 ∧
  Accept n h 311 .first grid311_0 ∧
  Accept n h 113 .second grid113_1 ∧
  Accept n h 122 .second grid122_1 ∧
  Accept n h 131 .second grid131_1 ∧
  Accept n h 212 .second grid212_1 ∧
  Accept n h 221 .second grid221_1 ∧
  Accept n h 311 .second grid311_1 ∧
  Accept n h 113 .c102 grid113_102 ∧
  Accept n h 122 .c102 grid122_102 ∧
  Accept n h 131 .c102 grid131_102 ∧
  Accept n h 212 .c102 grid212_102 ∧
  Accept n h 221 .c102 grid221_102 ∧
  Accept n h 311 .c102 grid311_102 ∧
  Accept n h 113 .c120 grid113_120 ∧
  Accept n h 122 .c120 grid122_120 ∧
  Accept n h 131 .c120 grid131_120 ∧
  Accept n h 212 .c120 grid212_120 ∧
  Accept n h 221 .c120 grid221_120 ∧
  Accept n h 311 .c120 grid311_120 ∧
  Accept n h 113 .c201 grid113_201 ∧
  Accept n h 122 .c201 grid122_201 ∧
  Accept n h 131 .c201 grid131_201 ∧
  Accept n h 212 .c201 grid212_201 ∧
  Accept n h 221 .c201 grid221_201 ∧
  Accept n h 311 .c201 grid311_201 ∧
  Accept n h 113 .c210 grid113_210 ∧
  Accept n h 122 .c210 grid122_210 ∧
  Accept n h 131 .c210 grid131_210 ∧
  Accept n h 212 .c210 grid212_210 ∧
  Accept n h 221 .c210 grid221_210 ∧
  Accept n h 311 .c210 grid311_210 ∧
  Accept n h 113 .c021 grid113_021 ∧
  Accept n h 122 .c021 grid122_021 ∧
  Accept n h 131 .c021 grid131_021 ∧
  Accept n h 212 .c021 grid212_021 ∧
  Accept n h 221 .c021 grid221_021 ∧
  Accept n h 311 .c021 grid311_021

theorem of_certificates {n h : ℕ} (hn : 25 ≤ n) (hc : Certificates n h) : StrictRows n := by
  apply strictRows hn (h:=h)
  obtain ⟨c113_0, c122_0, c131_0, c212_0, c221_0, c311_0, c113_1, c122_1, c131_1, c212_1, c221_1, c311_1, c113_102, c122_102, c131_102, c212_102, c221_102, c311_102, c113_120, c122_120, c131_120, c212_120, c221_120, c311_120, c113_201, c122_201, c131_201, c212_201, c221_201, c311_201, c113_210, c122_210, c131_210, c212_210, c221_210, c311_210, c113_021, c122_021, c131_021, c212_021, c221_021, c311_021⟩ := hc
  intro q
  cases q
  · exact ⟨sound hn eval113_0 Related.row113_le c113_0,
      sound hn eval122_0 Related.row122_le c122_0,
      sound hn eval131_0 Related.row131_le c131_0,
      sound hn eval212_0 Related.row212_le c212_0,
      sound hn eval221_0 Related.row221_le c221_0,
      sound hn eval311_0 Related.row311_le c311_0⟩
  · exact ⟨sound hn eval113_1 Related.row113_le c113_1,
      sound hn eval122_1 Related.row122_le c122_1,
      sound hn eval131_1 Related.row131_le c131_1,
      sound hn eval212_1 Related.row212_le c212_1,
      sound hn eval221_1 Related.row221_le c221_1,
      sound hn eval311_1 Related.row311_le c311_1⟩
  · exact ⟨sound hn eval113_102 Related.row113_le c113_102,
      sound hn eval122_102 Related.row122_le c122_102,
      sound hn eval131_102 Related.row131_le c131_102,
      sound hn eval212_102 Related.row212_le c212_102,
      sound hn eval221_102 Related.row221_le c221_102,
      sound hn eval311_102 Related.row311_le c311_102⟩
  · exact ⟨sound hn eval113_120 Related.row113_le c113_120,
      sound hn eval122_120 Related.row122_le c122_120,
      sound hn eval131_120 Related.row131_le c131_120,
      sound hn eval212_120 Related.row212_le c212_120,
      sound hn eval221_120 Related.row221_le c221_120,
      sound hn eval311_120 Related.row311_le c311_120⟩
  · exact ⟨sound hn eval113_201 Related.row113_le c113_201,
      sound hn eval122_201 Related.row122_le c122_201,
      sound hn eval131_201 Related.row131_le c131_201,
      sound hn eval212_201 Related.row212_le c212_201,
      sound hn eval221_201 Related.row221_le c221_201,
      sound hn eval311_201 Related.row311_le c311_201⟩
  · exact ⟨sound hn eval113_210 Related.row113_le c113_210,
      sound hn eval122_210 Related.row122_le c122_210,
      sound hn eval131_210 Related.row131_le c131_210,
      sound hn eval212_210 Related.row212_le c212_210,
      sound hn eval221_210 Related.row221_le c221_210,
      sound hn eval311_210 Related.row311_le c311_210⟩
  · exact ⟨sound hn eval113_021 Related.row113_le c113_021,
      sound hn eval122_021 Related.row122_le c122_021,
      sound hn eval131_021 Related.row131_le c131_021,
      sound hn eval212_021 Related.row212_le c212_021,
      sound hn eval221_021 Related.row221_le c221_021,
      sound hn eval311_021 Related.row311_le c311_021⟩

theorem certificates (n : ℕ) (lo : 26 ≤ n) (hi : n ≤ 49) (nd : ¬ 5 ∣ n) :
    Certificates n ((n+4)/5) := by
  have : n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 46 ∨ n = 47 ∨ n = 48 ∨ n = 49 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨check26_113_0, check26_122_0, check26_131_0, check26_212_0, check26_221_0, check26_311_0,
      check26_113_1, check26_122_1, check26_131_1, check26_212_1, check26_221_1, check26_311_1,
      check26_113_102, check26_122_102, check26_131_102, check26_212_102, check26_221_102, check26_311_102,
      check26_113_120, check26_122_120, check26_131_120, check26_212_120, check26_221_120, check26_311_120,
      check26_113_201, check26_122_201, check26_131_201, check26_212_201, check26_221_201, check26_311_201,
      check26_113_210, check26_122_210, check26_131_210, check26_212_210, check26_221_210, check26_311_210,
      check26_113_021, check26_122_021, check26_131_021, check26_212_021, check26_221_021, check26_311_021⟩
  · exact ⟨check27_113_0, check27_122_0, check27_131_0, check27_212_0, check27_221_0, check27_311_0,
      check27_113_1, check27_122_1, check27_131_1, check27_212_1, check27_221_1, check27_311_1,
      check27_113_102, check27_122_102, check27_131_102, check27_212_102, check27_221_102, check27_311_102,
      check27_113_120, check27_122_120, check27_131_120, check27_212_120, check27_221_120, check27_311_120,
      check27_113_201, check27_122_201, check27_131_201, check27_212_201, check27_221_201, check27_311_201,
      check27_113_210, check27_122_210, check27_131_210, check27_212_210, check27_221_210, check27_311_210,
      check27_113_021, check27_122_021, check27_131_021, check27_212_021, check27_221_021, check27_311_021⟩
  · exact ⟨check28_113_0, check28_122_0, check28_131_0, check28_212_0, check28_221_0, check28_311_0,
      check28_113_1, check28_122_1, check28_131_1, check28_212_1, check28_221_1, check28_311_1,
      check28_113_102, check28_122_102, check28_131_102, check28_212_102, check28_221_102, check28_311_102,
      check28_113_120, check28_122_120, check28_131_120, check28_212_120, check28_221_120, check28_311_120,
      check28_113_201, check28_122_201, check28_131_201, check28_212_201, check28_221_201, check28_311_201,
      check28_113_210, check28_122_210, check28_131_210, check28_212_210, check28_221_210, check28_311_210,
      check28_113_021, check28_122_021, check28_131_021, check28_212_021, check28_221_021, check28_311_021⟩
  · exact ⟨check29_113_0, check29_122_0, check29_131_0, check29_212_0, check29_221_0, check29_311_0,
      check29_113_1, check29_122_1, check29_131_1, check29_212_1, check29_221_1, check29_311_1,
      check29_113_102, check29_122_102, check29_131_102, check29_212_102, check29_221_102, check29_311_102,
      check29_113_120, check29_122_120, check29_131_120, check29_212_120, check29_221_120, check29_311_120,
      check29_113_201, check29_122_201, check29_131_201, check29_212_201, check29_221_201, check29_311_201,
      check29_113_210, check29_122_210, check29_131_210, check29_212_210, check29_221_210, check29_311_210,
      check29_113_021, check29_122_021, check29_131_021, check29_212_021, check29_221_021, check29_311_021⟩
  · exact ⟨check31_113_0, check31_122_0, check31_131_0, check31_212_0, check31_221_0, check31_311_0,
      check31_113_1, check31_122_1, check31_131_1, check31_212_1, check31_221_1, check31_311_1,
      check31_113_102, check31_122_102, check31_131_102, check31_212_102, check31_221_102, check31_311_102,
      check31_113_120, check31_122_120, check31_131_120, check31_212_120, check31_221_120, check31_311_120,
      check31_113_201, check31_122_201, check31_131_201, check31_212_201, check31_221_201, check31_311_201,
      check31_113_210, check31_122_210, check31_131_210, check31_212_210, check31_221_210, check31_311_210,
      check31_113_021, check31_122_021, check31_131_021, check31_212_021, check31_221_021, check31_311_021⟩
  · exact ⟨check32_113_0, check32_122_0, check32_131_0, check32_212_0, check32_221_0, check32_311_0,
      check32_113_1, check32_122_1, check32_131_1, check32_212_1, check32_221_1, check32_311_1,
      check32_113_102, check32_122_102, check32_131_102, check32_212_102, check32_221_102, check32_311_102,
      check32_113_120, check32_122_120, check32_131_120, check32_212_120, check32_221_120, check32_311_120,
      check32_113_201, check32_122_201, check32_131_201, check32_212_201, check32_221_201, check32_311_201,
      check32_113_210, check32_122_210, check32_131_210, check32_212_210, check32_221_210, check32_311_210,
      check32_113_021, check32_122_021, check32_131_021, check32_212_021, check32_221_021, check32_311_021⟩
  · exact ⟨check33_113_0, check33_122_0, check33_131_0, check33_212_0, check33_221_0, check33_311_0,
      check33_113_1, check33_122_1, check33_131_1, check33_212_1, check33_221_1, check33_311_1,
      check33_113_102, check33_122_102, check33_131_102, check33_212_102, check33_221_102, check33_311_102,
      check33_113_120, check33_122_120, check33_131_120, check33_212_120, check33_221_120, check33_311_120,
      check33_113_201, check33_122_201, check33_131_201, check33_212_201, check33_221_201, check33_311_201,
      check33_113_210, check33_122_210, check33_131_210, check33_212_210, check33_221_210, check33_311_210,
      check33_113_021, check33_122_021, check33_131_021, check33_212_021, check33_221_021, check33_311_021⟩
  · exact ⟨check34_113_0, check34_122_0, check34_131_0, check34_212_0, check34_221_0, check34_311_0,
      check34_113_1, check34_122_1, check34_131_1, check34_212_1, check34_221_1, check34_311_1,
      check34_113_102, check34_122_102, check34_131_102, check34_212_102, check34_221_102, check34_311_102,
      check34_113_120, check34_122_120, check34_131_120, check34_212_120, check34_221_120, check34_311_120,
      check34_113_201, check34_122_201, check34_131_201, check34_212_201, check34_221_201, check34_311_201,
      check34_113_210, check34_122_210, check34_131_210, check34_212_210, check34_221_210, check34_311_210,
      check34_113_021, check34_122_021, check34_131_021, check34_212_021, check34_221_021, check34_311_021⟩
  · exact ⟨check36_113_0, check36_122_0, check36_131_0, check36_212_0, check36_221_0, check36_311_0,
      check36_113_1, check36_122_1, check36_131_1, check36_212_1, check36_221_1, check36_311_1,
      check36_113_102, check36_122_102, check36_131_102, check36_212_102, check36_221_102, check36_311_102,
      check36_113_120, check36_122_120, check36_131_120, check36_212_120, check36_221_120, check36_311_120,
      check36_113_201, check36_122_201, check36_131_201, check36_212_201, check36_221_201, check36_311_201,
      check36_113_210, check36_122_210, check36_131_210, check36_212_210, check36_221_210, check36_311_210,
      check36_113_021, check36_122_021, check36_131_021, check36_212_021, check36_221_021, check36_311_021⟩
  · exact ⟨check37_113_0, check37_122_0, check37_131_0, check37_212_0, check37_221_0, check37_311_0,
      check37_113_1, check37_122_1, check37_131_1, check37_212_1, check37_221_1, check37_311_1,
      check37_113_102, check37_122_102, check37_131_102, check37_212_102, check37_221_102, check37_311_102,
      check37_113_120, check37_122_120, check37_131_120, check37_212_120, check37_221_120, check37_311_120,
      check37_113_201, check37_122_201, check37_131_201, check37_212_201, check37_221_201, check37_311_201,
      check37_113_210, check37_122_210, check37_131_210, check37_212_210, check37_221_210, check37_311_210,
      check37_113_021, check37_122_021, check37_131_021, check37_212_021, check37_221_021, check37_311_021⟩
  · exact ⟨check38_113_0, check38_122_0, check38_131_0, check38_212_0, check38_221_0, check38_311_0,
      check38_113_1, check38_122_1, check38_131_1, check38_212_1, check38_221_1, check38_311_1,
      check38_113_102, check38_122_102, check38_131_102, check38_212_102, check38_221_102, check38_311_102,
      check38_113_120, check38_122_120, check38_131_120, check38_212_120, check38_221_120, check38_311_120,
      check38_113_201, check38_122_201, check38_131_201, check38_212_201, check38_221_201, check38_311_201,
      check38_113_210, check38_122_210, check38_131_210, check38_212_210, check38_221_210, check38_311_210,
      check38_113_021, check38_122_021, check38_131_021, check38_212_021, check38_221_021, check38_311_021⟩
  · exact ⟨check39_113_0, check39_122_0, check39_131_0, check39_212_0, check39_221_0, check39_311_0,
      check39_113_1, check39_122_1, check39_131_1, check39_212_1, check39_221_1, check39_311_1,
      check39_113_102, check39_122_102, check39_131_102, check39_212_102, check39_221_102, check39_311_102,
      check39_113_120, check39_122_120, check39_131_120, check39_212_120, check39_221_120, check39_311_120,
      check39_113_201, check39_122_201, check39_131_201, check39_212_201, check39_221_201, check39_311_201,
      check39_113_210, check39_122_210, check39_131_210, check39_212_210, check39_221_210, check39_311_210,
      check39_113_021, check39_122_021, check39_131_021, check39_212_021, check39_221_021, check39_311_021⟩
  · exact ⟨check41_113_0, check41_122_0, check41_131_0, check41_212_0, check41_221_0, check41_311_0,
      check41_113_1, check41_122_1, check41_131_1, check41_212_1, check41_221_1, check41_311_1,
      check41_113_102, check41_122_102, check41_131_102, check41_212_102, check41_221_102, check41_311_102,
      check41_113_120, check41_122_120, check41_131_120, check41_212_120, check41_221_120, check41_311_120,
      check41_113_201, check41_122_201, check41_131_201, check41_212_201, check41_221_201, check41_311_201,
      check41_113_210, check41_122_210, check41_131_210, check41_212_210, check41_221_210, check41_311_210,
      check41_113_021, check41_122_021, check41_131_021, check41_212_021, check41_221_021, check41_311_021⟩
  · exact ⟨check42_113_0, check42_122_0, check42_131_0, check42_212_0, check42_221_0, check42_311_0,
      check42_113_1, check42_122_1, check42_131_1, check42_212_1, check42_221_1, check42_311_1,
      check42_113_102, check42_122_102, check42_131_102, check42_212_102, check42_221_102, check42_311_102,
      check42_113_120, check42_122_120, check42_131_120, check42_212_120, check42_221_120, check42_311_120,
      check42_113_201, check42_122_201, check42_131_201, check42_212_201, check42_221_201, check42_311_201,
      check42_113_210, check42_122_210, check42_131_210, check42_212_210, check42_221_210, check42_311_210,
      check42_113_021, check42_122_021, check42_131_021, check42_212_021, check42_221_021, check42_311_021⟩
  · exact ⟨check43_113_0, check43_122_0, check43_131_0, check43_212_0, check43_221_0, check43_311_0,
      check43_113_1, check43_122_1, check43_131_1, check43_212_1, check43_221_1, check43_311_1,
      check43_113_102, check43_122_102, check43_131_102, check43_212_102, check43_221_102, check43_311_102,
      check43_113_120, check43_122_120, check43_131_120, check43_212_120, check43_221_120, check43_311_120,
      check43_113_201, check43_122_201, check43_131_201, check43_212_201, check43_221_201, check43_311_201,
      check43_113_210, check43_122_210, check43_131_210, check43_212_210, check43_221_210, check43_311_210,
      check43_113_021, check43_122_021, check43_131_021, check43_212_021, check43_221_021, check43_311_021⟩
  · exact ⟨check44_113_0, check44_122_0, check44_131_0, check44_212_0, check44_221_0, check44_311_0,
      check44_113_1, check44_122_1, check44_131_1, check44_212_1, check44_221_1, check44_311_1,
      check44_113_102, check44_122_102, check44_131_102, check44_212_102, check44_221_102, check44_311_102,
      check44_113_120, check44_122_120, check44_131_120, check44_212_120, check44_221_120, check44_311_120,
      check44_113_201, check44_122_201, check44_131_201, check44_212_201, check44_221_201, check44_311_201,
      check44_113_210, check44_122_210, check44_131_210, check44_212_210, check44_221_210, check44_311_210,
      check44_113_021, check44_122_021, check44_131_021, check44_212_021, check44_221_021, check44_311_021⟩
  · exact ⟨check46_113_0, check46_122_0, check46_131_0, check46_212_0, check46_221_0, check46_311_0,
      check46_113_1, check46_122_1, check46_131_1, check46_212_1, check46_221_1, check46_311_1,
      check46_113_102, check46_122_102, check46_131_102, check46_212_102, check46_221_102, check46_311_102,
      check46_113_120, check46_122_120, check46_131_120, check46_212_120, check46_221_120, check46_311_120,
      check46_113_201, check46_122_201, check46_131_201, check46_212_201, check46_221_201, check46_311_201,
      check46_113_210, check46_122_210, check46_131_210, check46_212_210, check46_221_210, check46_311_210,
      check46_113_021, check46_122_021, check46_131_021, check46_212_021, check46_221_021, check46_311_021⟩
  · exact ⟨check47_113_0, check47_122_0, check47_131_0, check47_212_0, check47_221_0, check47_311_0,
      check47_113_1, check47_122_1, check47_131_1, check47_212_1, check47_221_1, check47_311_1,
      check47_113_102, check47_122_102, check47_131_102, check47_212_102, check47_221_102, check47_311_102,
      check47_113_120, check47_122_120, check47_131_120, check47_212_120, check47_221_120, check47_311_120,
      check47_113_201, check47_122_201, check47_131_201, check47_212_201, check47_221_201, check47_311_201,
      check47_113_210, check47_122_210, check47_131_210, check47_212_210, check47_221_210, check47_311_210,
      check47_113_021, check47_122_021, check47_131_021, check47_212_021, check47_221_021, check47_311_021⟩
  · exact ⟨check48_113_0, check48_122_0, check48_131_0, check48_212_0, check48_221_0, check48_311_0,
      check48_113_1, check48_122_1, check48_131_1, check48_212_1, check48_221_1, check48_311_1,
      check48_113_102, check48_122_102, check48_131_102, check48_212_102, check48_221_102, check48_311_102,
      check48_113_120, check48_122_120, check48_131_120, check48_212_120, check48_221_120, check48_311_120,
      check48_113_201, check48_122_201, check48_131_201, check48_212_201, check48_221_201, check48_311_201,
      check48_113_210, check48_122_210, check48_131_210, check48_212_210, check48_221_210, check48_311_210,
      check48_113_021, check48_122_021, check48_131_021, check48_212_021, check48_221_021, check48_311_021⟩
  · exact ⟨check49_113_0, check49_122_0, check49_131_0, check49_212_0, check49_221_0, check49_311_0,
      check49_113_1, check49_122_1, check49_131_1, check49_212_1, check49_221_1, check49_311_1,
      check49_113_102, check49_122_102, check49_131_102, check49_212_102, check49_221_102, check49_311_102,
      check49_113_120, check49_122_120, check49_131_120, check49_212_120, check49_221_120, check49_311_120,
      check49_113_201, check49_122_201, check49_131_201, check49_212_201, check49_221_201, check49_311_201,
      check49_113_210, check49_122_210, check49_131_210, check49_212_210, check49_221_210, check49_311_210,
      check49_113_021, check49_122_021, check49_131_021, check49_212_021, check49_221_021, check49_311_021⟩

theorem strictRows_finite (n : ℕ) (lo : 26 ≤ n) (hi : n ≤ 49) (nd : ¬ 5 ∣ n) :
    StrictRows n := of_certificates (by omega) (certificates n lo hi nd)

end Envelope

theorem strictRows_through_fifty (n : ℕ) (hn : 1 ≤ n) (hi : n ≤ 50) : StrictRows n := by
  by_cases h : n ≤ 25
  · exact strictRows_prefix n hn h
  by_cases hd : 5 ∣ n
  · obtain ⟨m,rfl⟩ := hd
    exact strictRows_five (by omega) (fiveRows_large (by omega) (by omega))
  exact Envelope.strictRows_finite n (by omega) (by omega) hd

theorem conjectureE_d3_through_fifty (n : ℕ) (hn : 1 ≤ n) (hi : n ≤ 50) :
    RefinedBMV.ConjectureE 3 n 5 :=
  conjectureE_of_strictRows (strictRows_through_fifty n hn hi)

theorem conjectureL_d3_through_fifty (n : ℕ) (hn : 1 ≤ n) (hi : n ≤ 50) :
    RefinedBMV.ConjectureL 3 n 5 :=
  conjectureE_implies_conjectureL (by decide) (conjectureE_d3_through_fifty n hn hi)

theorem conjectureL_d3_through_fifty_symm (n : ℕ) (hn : 1 ≤ n) (hi : n ≤ 50) :
    RefinedBMV.ConjectureL 3 5 n :=
  conjectureL_symm (conjectureL_d3_through_fifty n hn hi)

#print axioms conjectureE_d3_through_fifty
#print axioms conjectureL_d3_through_fifty
#print axioms conjectureL_d3_through_fifty_symm

end RefinedBMV.Phase7H
