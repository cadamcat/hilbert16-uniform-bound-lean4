import Hilbert16.Blueprint.Pending.BackgroundRealPoint
import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
import Hilbert16.Blueprint.Pending.CompleteInterpolationAllScales
import Hilbert16.FlagContours.Slice
import Hilbert16.Blueprint.FlagCalculus.InterpolantRealBounds
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.Blueprint.FlagCalculus.AngularSampleHeights
import Hilbert16.Blueprint.FlagCalculus.TrialInterpolationThresholds
/-! # Original affine sources on the actual retargeted packet tests -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- Actual source representatives with one retained lift have the same
local germ on the intersection of their original open domains. -/
theorem RepresentativeAt.same_germ {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d}
    {lift : Tag} {x : ComplexSpace d} (r s : RepresentativeAt g lift x) :
    g.value r.representative =ᶠ[𝓝 x] g.value s.representative := by
  filter_upwards [(g.domain_open r.representative).mem_nhds r.contains,
    (g.domain_open s.representative).mem_nhds s.contains] with y hr hs
  exact g.overlap r.representative s.representative
    (r.same_lift.trans s.same_lift.symm) ⟨hr, hs⟩

end Hilbert16.Blueprint
