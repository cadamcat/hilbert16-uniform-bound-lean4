import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.CentralJetIdentity
import Hilbert16.MixedLayers.Weighted.Pending.FinalJetIdentity
import Hilbert16.MixedLayers.Weighted.Pending.JetProductBound
import Hilbert16.MixedLayers.Weighted.Pending.Motion
import Hilbert16.MixedLayers.Weighted.Pending.WeightJetBound
import Hilbert16.MixedLayers.Weighted.Pending.WeightPartition
import Hilbert16.MixedLayers.Weighted.Pending.WeightedJetIdentity
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueLocal
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.LogAbsorb
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

variable (X : MixedWeightedChart word A) (array : PairedArray m n b)

/-- Source: `08-mixed.tex:607–644`.

Combine the three supplied eventual estimates at a common constant and concatenated comparison
threshold using hAnd, then hMap. Construct RawWindowBoundsOn from the growth, fringe and selected
window fields; keep the nonnegative constant supplied by hBand. The source safe-window uniformity
is supplied separately by weightedSafeWindows_uniform; it is not inferred from band growth.
Constants: the SAME family, chosen K/H, simultaneous requested labels and entering windows. -/
theorem MixedWeightedChart.weightedRoomGrowth (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (hAnd : ∀ P Q : ℝ → RateThreshold m → Prop, EventuallyInThreshold T P →
      EventuallyInThreshold T Q → EventuallyInThreshold T (fun K H => P K H ∧ Q K H))
    (hMap : ∀ P Q : ℝ → RateThreshold m → Prop, EventuallyInThreshold T P →
      (∀ K H, P K H → Q K H) → EventuallyInThreshold T Q)
    (hBand : EventuallyInThreshold T (fun K H => 0 ≤ K ∧ RawBandBoundOn T E' (X.LabelWeighted array) K H))
    (hFringe : EventuallyInThreshold T (fun K H => RawFringeBoundOn T E' (X.LabelWeighted array) K H))
    (hWindows : EventuallyInThreshold T (fun K H => RawSafeWindowsOn T E' (X.LabelWeighted array) K H)) : RawWindowGrowthOn T E' (X.LabelWeighted array) := by
  have hBandFringe := hAnd _ _ hBand hFringe
  have hAll := hAnd _ _ hBandFringe hWindows
  apply hMap _ _ hAll
  intro K H h
  rcases h with ⟨⟨⟨hNonneg, hGrowth⟩, hFringe⟩, hWindows⟩
  exact ⟨hNonneg, ⟨hGrowth, hFringe, hWindows⟩⟩

end Hilbert16.MixedLayers
