import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.JointFrameAdmission
/-! # Testwise rooms of a selected atomic chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.RawPackets Hilbert16.RawPacketCovers

/-- The installed datum on the common atomic chart admits precisely the
controlled families whose tests have the chart rooms. The base source and
the joint plan give the criterion on the actual working request.
Source: 04-calculus.tex:48–77,95–122; 11-counting.tex:864–871. -/
def atomicFrameCohort_testwiseRooms
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    {H : AtomicFrameChart A} {X : AtomicFrameContext H} (P : AtomicFrameCohort X) :
    TestwiseRooms X.packet.core X.packet.data := by
  letI := P.finite
  exact chartTestwiseRooms X.packet.data X.extension
    (jointFrame_familyRooms_iff_chartRooms P.base P.baseSource P.original X.packet
      P.joint_core P.plan_provenance)

#print axioms atomicFrameCohort_testwiseRooms

end Hilbert16.InversePackets.DatumEstimates
