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
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.AbsentGrowth
import Hilbert16.MixedLayers.Weighted.Pending.CentralGrowth
import Hilbert16.MixedLayers.Weighted.Pending.FinalGrowth
import Hilbert16.MixedLayers.Weighted.Pending.WeightedBandGrowth
import Hilbert16.MixedLayers.Weighted.Pending.WeightedFringeGrowth
import Hilbert16.MixedLayers.Weighted.Pending.WeightedGrowth
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.WindowSafety
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.EventualGrowthOfRoom
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.EventuallyMap
import Hilbert16.OneRateLayers.Pending.RoomGrowthCover
import Hilbert16.OneRateLayers.Pending.RoomGrowthOnWindows
import Hilbert16.OneRateLayers.Pending.WindowGrowthCover
import Hilbert16.OneRateLayers.RawPlanning
/-!
# Raw growth of a weighted charge chart

Source: `08-mixed.tex:209–770,1138–1225`; `07-regular.tex:528–557`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart

variable (X : MixedWeightedChart word A) (array : PairedArray m n b)

/-- Permitted raw growth, fringe growth and safe columns in each fixed real window, on families with
the chart rooms.
Source: `08-mixed.tex:607–644`. -/
theorem eventualGrowth (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i)) :
    EventuallyInThreshold T (RawGrowthAt T E') := by
  have hWeighted := X.weightedRoomGrowth array R' T seed E' hE
    (fun P Q hP hQ => eventuallyInThreshold_and T hP hQ)
    (fun P Q hP hPQ => eventuallyInThreshold_mono hP hPQ)
    (X.weightedBandGrowth array R' T seed E' hE hrooms)
    (X.weightedFringeGrowth array R' T seed E' hE hrooms)
    (X.weightedSafeWindows_uniform array R' T seed E' hE hrooms)
  exact eventualGrowth_of_windowCover T E'
    (eventualWindowGrowth_of_roomGrowthOn T E')
    (fun P Q hP hQ => eventuallyInThreshold_and T hP hQ)
    (X.LabelWeighted array) (X.LabelCentral array) (X.LabelFinal array) (X.LabelAbsent array)
    hWeighted (X.centralRoomGrowth array R' T seed E' hE)
    (X.finalRoomGrowth array R' T seed E' hE) (X.absentRoomGrowth array R' T seed E' hE)
    (fun sign j α => by
      rcases X.label_cover array sign j α with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h)))

end MixedWeightedChart

end Hilbert16.MixedLayers
