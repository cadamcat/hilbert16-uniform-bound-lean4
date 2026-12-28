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
import Hilbert16.MixedLayers.Weighted.Pending.PoleRealShift
import Hilbert16.MixedLayers.Weighted.Pending.WeightJetBound
import Hilbert16.MixedLayers.Weighted.Pending.WeightPartition
import Hilbert16.MixedLayers.Weighted.Pending.WeightedJetIdentity
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueLocal
import Hilbert16.MixedLayers.Weighted.Pending.WindowAssembly
import Hilbert16.MixedLayers.Weighted.Pending.WindowPeriodCounting
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.PoleDefs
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

/-- The requested weighted labels have a simultaneous safe column in each real window,
with the full entering-collar persistence and a family-uniform constant and threshold.
Source: `08-mixed.tex:607–644,1285–1297,1510–1534`; `02-flags.tex:842–917`;
`03-separation.tex:149–172`; `04-calculus.tex:59–71`.

The family uniformity is proved directly, in this order. First fix the finite list of positive
real lattice sweeps of the requested labels with their spacings `h`, and choose the forbidden
half-width `δ` for that list. Then choose common lower thresholds for the sweep values and
speeds: beyond them `x'/x ≥ Λ/2` and `|x''/(x')²| ≤ C/x`, so on each complete lattice period
the forbidden part takes at most `(4δ/h) e^{Ch/X}` of the traversal time, the two incomplete end
periods cost at most `2h / inf x'`, and the forbidden parts do not fill the window. At the
remaining column real detuning persists at small imaginary parts and the imaginary separation
suffices at larger ones, so the requested raw jets have no entering-exceptional loss there. On
an active exceptional entering collar each sweep changes by at most `C e^{-D+o(D)} log (2 + D)`,
with a common modulus, which is below the detuning margin. No return time of a member is used. -/
theorem MixedWeightedChart.weightedSafeWindows_uniform (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i)) :
    EventuallyInThreshold T (fun K H => RawSafeWindowsOn T E' (X.LabelWeighted array) K H) := by
  exact X.weightedSafeWindows_assembly array R' T seed E' hE hrooms

end Hilbert16.MixedLayers
