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
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartPacketSources
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ConcreteRawRetagging
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedFrameRetainedReplies
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedPrimitiveRetainedTrace
/-! # The retained continuation of a primitive on the selected room

Choose the primitive with its retained reply recipe on the prescribed
common room. Its actual atlas supplies the representatives used by
the continuation of that same core.
Source: `03-separation.tex:91–112`, `04-calculus.tex:95–122,663–817,1107–1125`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.CleanRoom
  Hilbert16.InversePackets.DatumEstimates

variable {a m n k : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
  {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {input : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C} {V : Set (Space k)}
  {X : ChartDispersal input word array E} {Q : ChartFramePacket input word E' V}

/-- Choose the primitive packet and its continuation before constructing
the common carrier from the selected members. -/
theorem ChartFrameCohortPlanTrace.exists_path_on_same_room
    (trace : ChartFrameCohortPlanTrace X Q) (origin : ConcreteChartDispersalOrigin X) :
    ∃ (R : ChartFramePacket input word E' V) (retainedTrace : ChartFrameCohortPlanTrace X R),
      R.core.tree.array = array ∧
      RetainedChartFrameCohortResponses R.regular R.core R.data.plan R.data.familyRooms R.growthBound ∧
      Nonempty (RoomComplexPathSupply R.core R.data) := by
  obtain ⟨R,retainedTrace,arrayEq,admission,growth,retained⟩ := trace.exists_retained_on_same_room origin
  exact ⟨R,retainedTrace,arrayEq,retained,selected_frame_path_of_retained_replies R admission (growth.symm ▸ retained)
    (retainedTrace.raw_representative_copies origin)⟩

#print axioms ChartFrameCohortPlanTrace.exists_path_on_same_room

end Hilbert16.RawPackets
