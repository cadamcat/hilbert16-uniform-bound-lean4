import Hilbert16.CleanRoom.Calculus.ScheduledAdditivePlans
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredReplayBounds
import Hilbert16.TerminalAtlas.RootAdapter.Pending.OriginalSweptBounds
import Hilbert16.CleanRoom.Calculus.ScheduledLayerStablePlans
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredWeightedOwnPlans
import Hilbert16.CleanRoom.Calculus.ScheduledChargePlans
/-! # The finite source classes of the actual original calls -/

noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.MixedLayers
open Hilbert16.RawPackets Hilbert16.AdditiveA Hilbert16.CleanRoom.JointGrowth

variable {a m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {K : ScalarKernel a} {model : PrimitiveCertificate K} {A : PrimitiveFlagMap model D}
  {word : List (Fin a)} {array : PairedArray m n b} {E : FlagChartExtension D}
  {X : ChartDispersal A word array E}

/-- The selected original primitive, also after identification by an
equal real jet, has its actual sweeps and the source floor at the finite
labels and word lengths on each smaller chart of its plan trace.
Source: `04-calculus.tex:34–77,95–127,223–241`; `08-mixed.tex:1428–1437`. -/
theorem _root_.Hilbert16.RawPackets.ConcreteChartDispersalOrigin.measuredReplayBounds
    (origin : ConcreteChartDispersalOrigin X) : MeasuredReplayBounds X := by
  induction origin with
  | @layer K S R N B Φ X C fit A word =>
    exact MeasuredReplayBounds.of_ready (layerDispersal_leaf X C fit A word _) (layer_measuredReadyPlans X C fit A word)
  | @stable K S N B Φ X C fit A word =>
    exact MeasuredReplayBounds.of_ready (stable_dispersalLeaf X C fit A word) (stable_measuredReadyPlans X C fit A word)
  | weighted X compatible sweeps =>
    intro E' V Q trace C chart Z same
    exact ⟨_, Q.growthBound_sameShape, measuredWeightedOwnPlans chart Z same trace sweeps⟩
  | @charge K S C G c₀ word A X fit =>
    exact MeasuredReplayBounds.of_ready (charge_dispersalLeaf X X.array rfl) (charge_measuredReadyPlans X X.array rfl)
  | additive additive X A word =>
    exact MeasuredReplayBounds.of_ready (canonicalAdditive_dispersalLeaf additive X A word)
      (additive_measuredReadyPlans additive X A word)
  | primitiveIdentification X origin A' word' agreement ih =>
    exact ih.reidentify origin.sweptBounds.1 A' word' agreement

end Hilbert16.CleanRoom.Refinement
