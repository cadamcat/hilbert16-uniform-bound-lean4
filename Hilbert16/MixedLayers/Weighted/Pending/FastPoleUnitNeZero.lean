import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The ordinary unit never vanishes on its fixed complex chart. Source: `08-mixed.tex:120–126,1170–1175`. -/
theorem fastPreChart_pole_unit_ne_zero {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν),
      ∀ w ∈ (fastChartData A).ordinaryDomain, (fastPoleRatio g (fastExtension D)).unit w ≠ 0 := by
  intro ν hν w hw
  change g.ratioUnit (fastExtension D) w ≠ 0
  unfold MixedUnbalancedGeometry.ratioUnit
  apply mul_ne_zero
  · exact_mod_cast
      (div_ne_zero (ne_of_gt (g.leading_pos 1)) (ne_of_gt (g.leading_pos 0)))
  · exact Complex.exp_ne_zero _

end Hilbert16.MixedLayers
