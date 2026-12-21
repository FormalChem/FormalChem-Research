import Stage8Universal.D512.Core.PackedCheck0
import Stage8Universal.D512.Core.PackedCheck1
import Stage8Universal.D512.Core.PackedCheck2
import Stage8Universal.D512.Core.PackedCheck3
import Stage8Universal.D512.Core.PackedCheck4
import Stage8Universal.D512.Core.PackedCheck5
import Stage8Universal.D512.Core.PackedCheck6
import Stage8Universal.D512.Core.PackedCheck7
import Stage8Universal.D512.Core.PackedCheck8
import Stage8Universal.D512.Core.PackedCheck9
import Stage8Universal.D512.Core.PackedCheck10
import Stage8Universal.D512.Core.PackedCheck11
import Stage8Universal.D512.Core.PackedCheck12
import Stage8Universal.D512.Core.PackedCheck13
import Stage8Universal.D512.Core.PackedCheck14
import Stage8Universal.D512.Core.PackedCheck15
import Stage8Universal.D512.Core.PackedCheck16
import Stage8Universal.D512.Core.PackedCheck17
import Stage8Universal.D512.Core.PackedCheck18
import Stage8Universal.D512.Core.PackedCheck19
import Stage8Universal.D512.Core.PackedCheck20
import Stage8Universal.D512.Core.PackedCheck21
import Stage8Universal.D512.Core.PackedCheck22
import Stage8Universal.D512.Core.PackedCheck23
import Stage8Universal.D512.Core.PackedCheck24
import Stage8Universal.D512.Core.PackedCheck25
import Stage8Universal.D512.Core.PackedCheck26
import Stage8Universal.D512.Core.PackedCheck27
import Stage8Universal.D512.Core.PackedCheck28
import Stage8Universal.D512.Core.PackedCheck29
import Stage8Universal.D512.Core.PackedCheck30
import Stage8Universal.D512.Core.PackedCheck31
import Stage8Universal.D512.Core.PackedCheck32
import Stage8Universal.D512.Core.PackedCheck33
import Stage8Universal.D512.Core.PackedCheck34
import Stage8Universal.D512.Core.PackedCheck35
import Stage8Universal.D512.Core.PackedCheck36
import Stage8Universal.D512.Core.PackedCheck37
import Stage8Universal.D512.Core.PackedCheck38
import Stage8Universal.D512.Core.PackedCheck39
import Stage8Universal.D512.Core.PackedCheck40
import Stage8Universal.D512.Core.PackedCheck41
import Stage8Universal.D512.Core.PackedCheck42
import Stage8Universal.D512.Core.PackedCheck43
import Stage8Universal.D512.Core.PackedCheck44
import Stage8Universal.D512.Core.PackedCheck45
import Stage8Universal.D512.Core.PackedCheck46
import Stage8Universal.Core.Gram
import Mathlib.Tactic.Ring

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0

private theorem horner_append (x : Int) (l1 l2 : List Int) :
    horner x (l1 ++ l2) = horner x l1 + x^(l1.length) * horner x l2 := by
  induction l1 with
  | nil => simp [horner]
  | cons c cs ih =>
    simp only [List.cons_append, horner, List.length_cons]
    rw [ih]
    rw [pow_succ]
    ring

theorem packedFast_eq (bits : Nat) (cs : List Int) :
    packedFast bits cs = (1 + 2^bits)^3 * horner (1 + 2^bits) cs := by
  unfold packedFast
  set x : Int := 1 + 2^bits
  have hstep : ∀ (a c : Int), c + (a + (a <<< bits)) = c + x * a := by
    intro a c; rw [Int.shiftLeft_eq]; ring
  have hfold : ∀ (l : List Int) (init : Int),
      List.foldl (fun (a : Int) (c : Int) => c + (a + (a <<< bits))) init l =
        horner x l.reverse + x^(l.length) * init := by
    intro l
    induction l with
    | nil => intro init; simp [horner]
    | cons c cs ih =>
      intro init
      rw [List.foldl_cons]
      rw [hstep init c]
      rw [ih (c + x * init)]
      rw [List.reverse_cons]
      rw [horner_append]
      simp only [List.length_reverse, List.length_cons]
      simp [horner]
      rw [pow_succ]
      ring
  have hv : List.foldl (fun (a : Int) (c : Int) => c + (a + (a <<< bits))) 0 cs.reverse =
      horner x cs := by
    rw [hfold cs.reverse 0]
    rw [List.reverse_reverse]
    simp
  dsimp only
  rw [hv]
  have ht2 : (2:Int)^(2*bits) = ((2:Int)^bits)^2 := by
    rw [show 2*bits = bits + bits by omega, pow_add]
    ring
  have ht3 : (2:Int)^(3*bits) = ((2:Int)^bits)^3 := by
    rw [show 3*bits = bits + bits + bits by omega, pow_add, pow_add]
    ring
  simp only [Int.shiftLeft_eq]
  rw [ht2, ht3]
  unfold x
  ring

theorem wPackedFactors_eq (bits : Nat) (fs : List Factor) :
    wPackedFactors bits fs = packedFactors bits fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [wPackedFactors, packedFactors, ih, packedFast_eq]

private theorem wPackedFactors_append (bits : Nat) (a b : List Factor) :
    wPackedFactors bits (a ++ b) = wPackedFactors bits a ++ wPackedFactors bits b := by
  induction a with
  | nil => rfl
  | cons f fs ih => simp [wPackedFactors, ih]

private theorem packedB0_eq : packedB0 = wPackedFactors 1344 chunk0 := by
  simp only [packedB0, chunk0, wPackedFactors]
  simp only [pf0, pf1, pf2, pf3, pf4, pf5, pf6, pf7, pf8, pf9, pf10, pf11, pf12, pf13, pf14, pf15, pf16, pf17, pf18, pf19, pf20, pf21, pf22, pf23, pf24, pf25, pf26, pf27, pf28, pf29, pf30]

private theorem packedB1_eq : packedB1 = wPackedFactors 1344 chunk1 := by
  simp only [packedB1, chunk1, wPackedFactors]
  simp only [pf31, pf32, pf33, pf34, pf35, pf36, pf37, pf38, pf39, pf40, pf41, pf42, pf43, pf44, pf45, pf46, pf47, pf48, pf49, pf50, pf51, pf52, pf53, pf54, pf55, pf56, pf57, pf58, pf59, pf60, pf61]

private theorem packedB2_eq : packedB2 = wPackedFactors 1344 chunk2 := by
  simp only [packedB2, chunk2, wPackedFactors]
  simp only [pf62, pf63, pf64, pf65, pf66, pf67, pf68, pf69, pf70, pf71, pf72, pf73, pf74, pf75, pf76, pf77, pf78, pf79, pf80, pf81, pf82, pf83, pf84, pf85, pf86, pf87, pf88, pf89, pf90, pf91, pf92]

private theorem packedB3_eq : packedB3 = wPackedFactors 1344 chunk3 := by
  simp only [packedB3, chunk3, wPackedFactors]
  simp only [pf93, pf94, pf95, pf96, pf97, pf98, pf99, pf100, pf101, pf102, pf103, pf104, pf105, pf106, pf107, pf108, pf109, pf110, pf111, pf112, pf113, pf114, pf115, pf116, pf117, pf118, pf119, pf120, pf121, pf122, pf123]

private theorem packedB4_eq : packedB4 = wPackedFactors 1344 chunk4 := by
  simp only [packedB4, chunk4, wPackedFactors]
  simp only [pf124, pf125, pf126, pf127, pf128, pf129, pf130, pf131, pf132, pf133, pf134, pf135, pf136, pf137, pf138, pf139, pf140, pf141, pf142, pf143, pf144, pf145, pf146, pf147, pf148, pf149, pf150, pf151, pf152, pf153, pf154]

private theorem packedB5_eq : packedB5 = wPackedFactors 1344 chunk5 := by
  simp only [packedB5, chunk5, wPackedFactors]
  simp only [pf155, pf156, pf157, pf158, pf159, pf160, pf161, pf162, pf163, pf164, pf165, pf166, pf167, pf168, pf169, pf170, pf171, pf172, pf173, pf174, pf175, pf176, pf177, pf178, pf179, pf180, pf181, pf182, pf183, pf184, pf185]

theorem packedB_eq : packedB = packedFactors 1344 factors := by
  rw [← wPackedFactors_eq]
  dsimp only [packedB, factors]
  rw [packedB0_eq, packedB1_eq, packedB2_eq, packedB3_eq, packedB4_eq, packedB5_eq]
  rw [wPackedFactors_append, wPackedFactors_append, wPackedFactors_append,
      wPackedFactors_append, wPackedFactors_append]

end Stage8Universal.D512
