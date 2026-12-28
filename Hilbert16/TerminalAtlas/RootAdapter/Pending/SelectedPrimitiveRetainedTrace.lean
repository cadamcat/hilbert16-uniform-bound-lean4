import Hilbert16.Blueprint.Controls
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
import Hilbert16.EliminationCenterPackages.Pending.NativeRetainedResponseStates
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartPacketPlanTrace
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartPacketSources
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartSourceResponses
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreePacketData
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.JointFrameAdmission
/-! # Retained replies on the selected primitive room

After choosing the primitive's common free room and ordinary extension,
choose one frame packet with its entire retained response receipt on
that restriction. The plan and admission are those of that packet.
Source: `03-separation.tex:91–112`, `04-calculus.tex:95–122,1107–1125`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

open private chartRoomEquivalence_transport from Hilbert16.RawPackets.JointFrameAdmission

variable {a m n k : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
  {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {input : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C} {V : Set (Space k)}
  {X : ChartDispersal input word array E} {Q : ChartFramePacket input word E' V}

/-- Choose the packet with the stronger response law on the very room
of a selected primitive trace. The new trace and all response receipts
belong to this one choice of packet. -/
theorem ChartFrameCohortPlanTrace.exists_retained_on_same_room
    (trace : ChartFrameCohortPlanTrace X Q) (origin : ConcreteChartDispersalOrigin X) :
    ∃ (R : ChartFramePacket input word E' V) (retainedTrace : ChartFrameCohortPlanTrace X R),
      R.core.tree.array = array ∧
      (∀ W (ι : Type) (A : ControlledPacketTests F b (R.data.plan W).working ι),
        R.data.familyRooms W ι A ↔ ∀ i, ChartTestRooms E' (A.test i)) ∧
      R.data.uniform_forward_anchors.growthBound = R.growthBound ∧
      RetainedChartFrameCohortResponses R.regular R.core R.data.plan R.data.familyRooms R.growthBound := by
  rw [← trace.free]
  obtain ⟨R,retainedTrace,_,Y,_,_,_,_,_,_,_,_,core,plan,rooms,coefficients,_,_,_,growth,_,_,_,_,
    datumGrowth,_,responses,_⟩ := origin.retainedPacketTraceProduction trace.shrink
  exact ⟨R,retainedTrace,coefficients,
    chartRoomEquivalence_transport core plan rooms (fun _ _ _ => Iff.rfl),
    datumGrowth.trans growth.symm,responses⟩

#print axioms ChartFrameCohortPlanTrace.exists_retained_on_same_room

end Hilbert16.RawPackets
