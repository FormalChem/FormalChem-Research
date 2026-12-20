import Stage8N2Sharp.TrialRatio
import Stage8N2Sharp.VariationalC1

namespace Stage8N2Sharp

theorem C1_gt_1091817185 : (1091817185 : ℝ) / 1000000000 < C1 :=
  Radial.trial_lower.trans_le (le_csSup one_bounded
    (show hartreeEnergy (normalize Radial.sample) / densityMoment (normalize Radial.sample) ∈ oneSet
      from ⟨_,Radial.sample_unit,rfl⟩))

end Stage8N2Sharp
