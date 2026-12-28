import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Growth
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound
import Hilbert16.MixedLayers.Weighted.Pending.Sources
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.Transitions
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.RawBoundsPlanned
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.OneRateLayers.RawPlanning
/-!
# Planned raw bounds for weighted charts

The raw-planning assembly uses growth, transitions and supported sources,
independently of a dispersal or a column certificate.
Source: `08-mixed.tex:1138–1225`; `03-separation.tex:91–112,174–205`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart

variable (X : MixedWeightedChart word A) (array : PairedArray m n b)

/-- At one threshold keep both the planned cuts and the coverage
comparisons for the chosen representatives.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–158. -/
theorem plannedRawBounds_lower (harray : array = X.array) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (hT : T.Covers (X.plan array R').comparisons)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (window : PacketFamilyCoverage T seed) :
    ∃ B : RawPacketBounds T E', (∀ t ht,
      (B.transition t ht).truncation = (X.plan array R').truncation t ht) ∧
        ∀ i (z : ℂ), (T.test i).InWindow B.threshold z.re →
          (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z :=
  (exists_rawPacketBounds_planned T E' (fun i sign r _ => chartNormalization (E' i) sign r)
    (X.plan array R').truncation (eventually_scale_large T)
    (X.eventualGrowth array R' T seed E' hE hrooms)
    (X.eventualTransitions_of_cases array R' T seed E' harray hT hrooms hE window)
    (X.eventualSources_of_defect array harray R' T hT hrooms seed E' hE window
      (X.defectBound array R' T hT hrooms seed E' hE))
    _ window.event)

end MixedWeightedChart

end Hilbert16.MixedLayers
