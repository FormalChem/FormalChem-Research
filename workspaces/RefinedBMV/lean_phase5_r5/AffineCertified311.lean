import ColumnCover
import AffineCheck311_0
import AffineCheck311_2
import AffineCheck311_4
import AffineCheck311_6
import AffineCheck311_8
import AffineCheck311_10
import AffineCheck311_12
import AffineCheck311_14
import AffineCheck311_16
import AffineCheck311_18
import AffineCheck311_20
import AffineCheck311_22
import AffineCheck311_24
import AffineCheck311_26
import AffineCheck311_28
import AffineCheck311_30
import AffineCheck311_32
import AffineCheck311_34
import AffineCheck311_36
import AffineCheck311_38
import AffineCheck311_40
import AffineCheck311_42
import AffineCheck311_44
import AffineCheck311_46
import AffineCheck311_48
import AffineCheck311_50
import AffineCheck311_52
import AffineCheck311_54
import AffineCheck311_56
import AffineCheck311_58
import AffineCheck311_60
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
namespace RefinedBMV.Phase5R5

theorem certified311 : Certified row311 := by
  apply certified_of_cover (n := 61) (by decide +kernel)
  exact
    (Covers.cons check311_0
    (Covers.cons check311_1
    (Covers.cons check311_2
    (Covers.cons check311_3
    (Covers.cons check311_4
    (Covers.cons check311_5
    (Covers.cons check311_6
    (Covers.cons check311_7
    (Covers.cons check311_8
    (Covers.cons check311_9
    (Covers.cons check311_10
    (Covers.cons check311_11
    (Covers.cons check311_12
    (Covers.cons check311_13
    (Covers.cons check311_14
    (Covers.cons check311_15
    (Covers.cons check311_16
    (Covers.cons check311_17
    (Covers.cons check311_18
    (Covers.cons check311_19
    (Covers.cons check311_20
    (Covers.cons check311_21
    (Covers.cons check311_22
    (Covers.cons check311_23
    (Covers.cons check311_24
    (Covers.cons check311_25
    (Covers.cons check311_26
    (Covers.cons check311_27
    (Covers.cons check311_28
    (Covers.cons check311_29
    (Covers.cons check311_30
    (Covers.cons check311_31
    (Covers.cons check311_32
    (Covers.cons check311_33
    (Covers.cons check311_34
    (Covers.cons check311_35
    (Covers.cons check311_36
    (Covers.cons check311_37
    (Covers.cons check311_38
    (Covers.cons check311_39
    (Covers.cons check311_40
    (Covers.cons check311_41
    (Covers.cons check311_42
    (Covers.cons check311_43
    (Covers.cons check311_44
    (Covers.cons check311_45
    (Covers.cons check311_46
    (Covers.cons check311_47
    (Covers.cons check311_48
    (Covers.cons check311_49
    (Covers.cons check311_50
    (Covers.cons check311_51
    (Covers.cons check311_52
    (Covers.cons check311_53
    (Covers.cons check311_54
    (Covers.cons check311_55
    (Covers.cons check311_56
    (Covers.cons check311_57
    (Covers.cons check311_58
    (Covers.cons check311_59
    (Covers.cons check311_60
    (Covers.empty _ _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem nonneg311 {M t u : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 ≤ row311.value M t u := surface_sound certified311 hM ht hu

end RefinedBMV.Phase5R5
