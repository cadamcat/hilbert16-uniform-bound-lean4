import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinChildBall
import Hilbert16.MixedLayers.Weighted.Pending.BinTransitionRegular
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagTransition
/-! # Joint value and child-domain certificates for bin transitions -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The stored child-domain certificate in the chart's presentation notation.
Source: `08-mixed.tex:1132–1155,1166–1183`. -/
theorem MixedWeightedChart.bin_child_ball_certificate (X : MixedWeightedChart word A) :
    X.BinChildBall := by
  exact X.bin_child_ball

/-- Joint value and child-domain witnesses, chosen before the bin and centre.
Source: `08-mixed.tex:646–675,1132–1155`. -/
noncomputable abbrev MixedWeightedChart.bin_transition_regular (X : MixedWeightedChart word A) :=
  X.bin_transition_regular_of_child_ball X.bin_child_ball_certificate

end Hilbert16.MixedLayers
