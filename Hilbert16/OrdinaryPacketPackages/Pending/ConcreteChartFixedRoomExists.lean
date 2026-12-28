import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Dispersal
import Hilbert16.MixedLayers.Charge.InnerBox
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.ColumnSweeps
import Hilbert16.MixedLayers.Weighted.Dispersal
import Hilbert16.MixedLayers.Weighted.InnerBox
import Hilbert16.MixedLayers.WeightedCompatible
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerBoxRoomGerm
import Hilbert16.OneRateLayers.Pending.LayerBoxRoomOpen
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableBoxRoomGerm
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableBoxRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.RawPackets.CanonicalAdditiveDispersal
import Hilbert16.RawPackets.ChartDispersalPrimitiveIdentification
import Hilbert16.RawPackets.ConcreteChartDispersalFixedRooms
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
/-! # Open fixed rooms of concrete dispersals -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

/- Proof sketch. Induct on the given concrete origin. The layer and stable
cases use isOpen_layerBoxRoom/germ_mem_layerBoxRoom and their stable
counterparts. The mixed cases intersect boxRoom_open with
innerOrdinaryRoom.smaller_open, using its contains_germ. The canonical
additive case intersects isOpen_additiveBoxRoom with Metric.isOpen_ball;
additiveOrdRadius_pos gives germ membership. Primitive identification
inherits the same room using the corresponding fixed-room constructor.
Source: 07-regular.tex:433–509; 08-mixed.tex:1239–1246;
06-additive.tex:1209–1748. Constants: the original fixed rooms only. -/
/-- Every concrete original dispersal has its literal fixed plan room,
open and containing the ordinary germ before any finite request is chosen. -/
theorem ConcreteChartDispersalOrigin.exists_fixedRoom
    {a m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} {A : PrimitiveFlagMap model D}
    {word : List (Fin a)} {array : PairedArray m n b} {E : FlagChartExtension D}
    {X : ChartDispersal A word array E} (origin : ConcreteChartDispersalOrigin X) :
    ∃ O : Set (ComplexSpace n), ConcreteChartDispersalFixedRoom X O ∧
      IsOpen O ∧ complexify b ∈ O := by
  induction origin with
  | @layer K S Rct N B Φ Xd Cc hC Ad word =>
    refine ⟨layerBoxRoom B (layerChartData Ad) ∩ (layerChartExtension Ad).innerRoom,
      .layer Xd Cc hC Ad word,
      (isOpen_layerBoxRoom B (layerChartData Ad)).inter (layerChartExtension Ad).innerRoom_open,
      ⟨germ_mem_layerBoxRoom B hC (layerChartData Ad), (layerChartExtension Ad).germ_mem_innerRoom⟩⟩
  | @stable K S N B Φ Xd Cc hC Ad word =>
    refine ⟨stableBoxRoom B (stableChartData Ad) ∩ (stableChartExtension Ad).innerRoom,
      .stable Xd Cc hC Ad word,
      (isOpen_stableBoxRoom B (stableChartData Ad)).inter (stableChartExtension Ad).innerRoom_open,
      ⟨germ_mem_stableBoxRoom B hC (stableChartData Ad), (stableChartExtension Ad).germ_mem_innerRoom⟩⟩
  | @weighted K S Cc word Ad Xd _ _ =>
    refine ⟨Xd.boxRoom ∩ Xd.innerBox, .weighted Xd,
      Xd.boxRoom_open.inter Xd.innerOrdinaryRoom.smaller_open,
      ⟨Xd.germ_mem_boxRoom, Xd.innerOrdinaryRoom.contains_germ⟩⟩
  | @charge K S Cc G c₀ word Ad Xd _ =>
    refine ⟨Xd.boxRoom ∩ Xd.innerBox, .charge Xd,
      Xd.boxRoom_open.inter Xd.innerOrdinaryRoom.smaller_open,
      ⟨Xd.germ_mem_boxRoom, Xd.innerOrdinaryRoom.contains_germ⟩⟩
  | @additive K model hmodel Xd A word =>
    refine ⟨AdditiveA.additiveBoxRoom Xd (AdditiveA.additiveChartData A) ∩
        Metric.ball (complexify b) (AdditiveA.additiveOrdRadius Xd A),
      .additive hmodel Xd A word,
      (AdditiveA.isOpen_additiveBoxRoom Xd (AdditiveA.additiveChartData A)).inter Metric.isOpen_ball,
      ⟨AdditiveA.germ_mem_additiveBoxRoom Xd (AdditiveA.additiveChartData A),
        Metric.mem_ball_self (AdditiveA.additiveOrdRadius_pos Xd A)⟩⟩
  | @primitiveIdentification K0 K1 model0 model1 A0 word0 array E X0 source A1 word1 agreement ih =>
    obtain ⟨O, hfixed, hopen, hgerm⟩ := ih
    exact ⟨O, .primitiveIdentification X0 hfixed A1 word1 agreement, hopen, hgerm⟩

end Hilbert16.RawPackets
