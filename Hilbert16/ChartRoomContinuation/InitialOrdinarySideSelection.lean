import Hilbert16.Blueprint.Controls
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FarStart
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.ChartRoomContinuation.InitialOrdinaryAffineFields
import Hilbert16.ChartRoomContinuation.InitialOrdinarySelection
import Hilbert16.ChartRoomContinuation.InitialGoodCollarBandUnique
import Hilbert16.ChartRoomContinuation.UniformNearHeightInterpolation
import Hilbert16.ChartRoomContinuation.InitialOuterThreshold
import Hilbert16.ChartRoomContinuation.InitialOldRoomHeight
import Hilbert16.ChartRoomContinuation.InitialSideSelectionThreshold
/-! # Family interpolation with original side targets -/

noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.Separation
  Hilbert16.ImplicitRoots Hilbert16.InversePackets.DatumEstimates
open scoped BigOperators Topology

/-- The window estimate when the interpolation can also match an original side.
Source `04-calculus.tex:695–745,775–817`. -/
def InitialSideTrialVerticalApproximation
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (Q : OrdinaryInterpolationRequest n b)
    (T : PacketTest F n b R) (point : ℂ) (trial : ℂ → ComplexSpace n) (L : ℝ) : Prop :=
  ∀ sign j {w : ℂ} {ρ : ℝ}, w.re = point.re → w ∈ (T.geometry.room sign j).domain →
    (4 / 3 : ℝ) * |point.im| ≤ ρ → |w.im| ≤ ρ → ρ ≤ 1 → ρ < Q.width →
    ‖T.ordinary.value w - trial w‖ ≤ L * ρ ^ (Q.errorOrder - 7)

end Hilbert16.FramePolynomial.ChartRoomAssembly
